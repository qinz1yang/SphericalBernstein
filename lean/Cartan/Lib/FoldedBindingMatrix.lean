import Cartan.Lib.PolarOrthogonalActions

noncomputable section

open Matrix
open scoped Matrix.Norms.Frobenius InnerProductSpace ContDiff

namespace Cartan.FoldedBindingMatrix

abbrev Rotation := specialOrthogonalGroup (Fin 3) ℝ

def action (rotation : Rotation) : Vec 5 →ₗᵢ[ℝ] Vec 5 where
  toFun vec := frame.symm (conjugate rotation (frame vec))
  map_add' first second := by
    rw [map_add frame, ← map_add frame.symm]; congr 1
    apply Subtype.ext
    change _ * (_ + _) * _ = _
    rw [mul_add, add_mul]; rfl
  map_smul' scalar vec := by
    rw [map_smul frame, ← map_smul frame.symm]; congr 1
    apply Subtype.ext
    change _ * (scalar • _) * _ = _
    rw [mul_smul_comm, smul_mul_assoc]; rfl
  norm_map' vec := ((frame.symm.norm_map _).trans (Polar.norm_polar_conjugate ..)).trans (frame.norm_map vec)

def diagonal (first second : ℝ) : Vec 5 := !₂[first,second,0,0,0]

def plane (rotation : Rotation) : (ℝ × ℝ) →ₗ[ℝ] Vec 5 where
  toFun pos := action rotation (diagonal pos.1 pos.2)
  map_add' first second := by
    rw [← map_add]; congr 1; ext index; fin_cases index <;> simp [diagonal]
  map_smul' scalar pos := by
    rw [RingHom.id_apply, ← map_smul]; congr 1; ext index; fin_cases index <;> simp [diagonal]

private def squarePart (matrix : traceFree) : traceFree :=
  ⟨Real.sqrt 6 • (matrix.val * matrix.val - ((matrix.val * matrix.val).trace / 3) • 1), by
    constructor
    · apply Matrix.IsSymm.smul
      apply Matrix.IsSymm.sub
      · change (matrix.val * matrix.val)ᵀ = _
        rw [transpose_mul, matrix.property.1.eq]
      · exact Matrix.isSymm_one.smul _
    · simp [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one]⟩

def quadratic (vec : Vec 5) : Vec 5 := frame.symm (squarePart (frame vec))
def cubic (vec : Vec 5) : ℝ := ⟪vec, quadratic vec⟫_ℝ
def invariants (vec : Vec 5) : ℝ × ℝ := (‖vec‖ ^ 2, cubic vec)

theorem quadratic_zero : quadratic 0 = 0 := by
  rw [quadratic, map_zero, EmbeddingLike.map_eq_zero_iff]
  apply Subtype.ext
  change Real.sqrt 6 • ((0 : Mat) * 0 - _ • 1) = 0
  simp

theorem invariants_zero : invariants 0 = (0,0) := by simp [invariants, cubic]

theorem quadratic_smooth : ContDiff ℝ ∞ quadratic := by
  apply (contDiff_piLp 2).mpr
  intro index
  change ContDiff ℝ ∞ (fun vec => frameCoords (√6 • (frameMatrix vec * frameMatrix vec -
    ((frameMatrix vec * frameMatrix vec).trace / 3) • 1)) index)
  fin_cases index <;> simp [frameCoords, frameMatrix, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three] <;> fun_prop

theorem invariants_smooth : ContDiff ℝ ∞ invariants :=
  (contDiff_norm_sq ℝ).prodMk (contDiff_id.inner ℝ quadratic_smooth)

theorem invariants_derivative : HasFDerivAt invariants (0 : Vec 5 →L[ℝ] ℝ × ℝ) 0 := by
  have self := (hasFDerivAt_id (0 : Vec 5)).inner ℝ (hasFDerivAt_id (0 : Vec 5))
  have cross := (hasFDerivAt_id (0 : Vec 5)).inner ℝ (quadratic_smooth.differentiable (by simp) 0).hasFDerivAt
  convert self.prodMk cross using 1
  · ext vec <;> simp [invariants, cubic, real_inner_self_eq_norm_sq]
  · ext vec <;> simp [quadratic_zero]

private theorem square_conj (rotation : Rotation) (matrix : traceFree) :
    squarePart (conjugate rotation matrix) = conjugate rotation (squarePart matrix) := by
  apply Subtype.ext
  let rot := rotation.val
  have member := (mem_specialOrthogonalGroup_iff.mp rotation.property).1
  have left : rotᵀ * rot = 1 := (mem_orthogonalGroup_iff' _ _).mp member
  have right : rot * rotᵀ = 1 := (mem_orthogonalGroup_iff _ _).mp member
  have square : (rot * matrix.val * rotᵀ) * (rot * matrix.val * rotᵀ) =
      rot * (matrix.val * matrix.val) * rotᵀ := by
    calc _ = rot * matrix.val * (rotᵀ * rot) * matrix.val * rotᵀ := by noncomm_ring
         _ = _ := by rw [left, mul_one]; noncomm_ring
  have sameTrace (block : Mat) : (rot * block * rotᵀ).trace = block.trace := by
    rw [Matrix.trace_mul_cycle, left, one_mul]
  change √6 • (_ - _ • (1 : Mat)) = rot * (√6 • (_ - _ • (1 : Mat))) * rotᵀ
  change √6 • ((rot * matrix.val * rotᵀ) * (rot * matrix.val * rotᵀ) -
    (((rot * matrix.val * rotᵀ) * (rot * matrix.val * rotᵀ)).trace / 3) • (1 : Mat)) = _
  rw [square]
  rw [sameTrace, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_smul_comm, mul_one, smul_mul_assoc, right]

theorem quadratic_action (rotation : Rotation) (vec : Vec 5) :
    quadratic (action rotation vec) = action rotation (quadratic vec) := by
  change frame.symm (squarePart (frame (frame.symm _))) = frame.symm (conjugate rotation (frame (frame.symm _)))
  simp only [LinearIsometryEquiv.apply_symm_apply, square_conj]

set_option maxHeartbeats 1200000 in
private theorem quadratic_diagonal (first second : ℝ) :
    quadratic (diagonal first second) = diagonal (2*first*second) (first^2-second^2) := by
  ext index
  change frameCoords (√6 • (frameMatrix (diagonal first second) * frameMatrix (diagonal first second) -
    _ • 1)) index = _
  fin_cases index <;> norm_num [frameCoords, frameMatrix, diagonal, squarePart, Matrix.mul_apply,
    Matrix.trace, Fin.sum_univ_three] <;> ring_nf <;> norm_num <;>
    norm_num [show (√6 : ℝ)^4 = 36 by calc _ = ((√6 : ℝ)^2)^2 := by ring
                                            _ = _ := by norm_num] <;> ring

theorem quadratic_plane (rotation : Rotation) (first second : ℝ) :
    quadratic (plane rotation (first,second)) = plane rotation (2*first*second,first^2-second^2) := by
  exact (quadratic_action ..).trans (congrArg (action rotation) (quadratic_diagonal ..))

theorem invariants_plane (rotation : Rotation) (radius label : ℝ) :
    invariants (plane rotation (radius*Real.cos label,radius*Real.sin label)) =
      (radius^2,radius^3*Real.sin (3*label)) := by
  let first := radius * Real.cos label
  let second := radius * Real.sin label
  change (‖action rotation (diagonal first second)‖^2, ⟪plane rotation (first,second), quadratic (plane rotation (first,second))⟫_ℝ) = _
  rw [quadratic_plane, (action rotation).norm_map]
  change (_, ⟪action rotation _,action rotation _⟫_ℝ) = _
  rw [(action rotation).inner_map_map]
  apply Prod.ext
  · simp [EuclideanSpace.real_norm_sq_eq, diagonal, Fin.sum_univ_succ, first, second]
    linear_combination radius^2 * Real.sin_sq_add_cos_sq label
  · simp [EuclideanSpace.inner_eq_star_dotProduct, diagonal, dotProduct, Fin.sum_univ_succ, first, second, Real.sin_three_mul]
    linear_combination 3 * radius^3 * Real.sin label * Real.sin_sq_add_cos_sq label

end Cartan.FoldedBindingMatrix
