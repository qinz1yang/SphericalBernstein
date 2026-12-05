import Cartan.Lib.FoldedEndpointSideExchange
import Cartan.Proof.cartan_normal_sign_forces_scalar_equator

noncomputable section

open Set Filter Topology
open scoped InnerProductSpace Matrix.Norms.Frobenius ContDiff

namespace Cartan.BindingSolutionNormalSecants

open Folded SharpContinuation Round RoundPatchNormalLine

def pole {dim : ℕ} (axis : Vec dim) := meridianPoint axis FoldedReflectionBinding.axialSample

theorem pole_blocks {dim : ℕ} (axis : Vec dim) :
    coordinates dim (pole axis) = WithLp.toLp 2 (axis, 0) := by
  have zero : (!₂[0,0,0,0,0] : Vec 5) = 0 := by ext index; fin_cases index <;> rfl
  simp only [pole, meridianPoint, FoldedReflectionBinding.axialSample,
    LinearIsometryEquiv.apply_symm_apply, Matrix.cons_val, one_smul, zero, map_zero]
  rfl

theorem pole_rotate {dim : ℕ} (axis : Vec dim) (rotation : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    act rotation 1 (pole axis) = pole axis := by
  apply (coordinates dim).injective
  rw [Polar.coordinates_act, pole_blocks]
  change WithLp.toLp 2 (WithLp.toLp 2 ((1 : Matrix _ _ ℝ).mulVec axis.ofLp),
    WithLp.toLp 2 (conjugate rotation 0, (0 : ℝ))) = _
  rw [Matrix.one_mulVec]
  have vanish : conjugate rotation 0 = 0 := by apply Subtype.ext; change _ * (0 : Mat) * _ = 0; simp
  rw [vanish]; rfl

private theorem normal_rotation {dim : ℕ} {surface : Set (Sphere (dim + 5))}
    (invariance : invariant surface) {axis : Vec dim} {patch : Patch (dim+4) (dim+6)}
    (chartAtPole : patch.At (inSpace surface) (pole axis)) {normal : Vec (dim+6)}
    (unit : NormalAt patch normal) (rotation : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    act rotation 1 normal = normal ∨ act rotation 1 normal = -normal := by
  let forward := Polar.actLinearIsometry (dim := dim) rotation⁻¹ 1
  let back := Polar.actLinearIsometry (dim := dim) rotation 1
  have cancel (vec : Vec (dim+6)) : forward (back vec) = vec := by
    change act rotation⁻¹ 1 (act rotation 1 vec) = _
    rw [Polar.act_act, inv_mul_cancel, one_mul, FoldedOrbitSymmetries.act_identity]
  apply unit_unique (fun _ member => RoundVar.norm_of_mem_inSpace member) chartAtPole unit
  refine ⟨(back.norm_map _).trans unit.1, ?_, ?_⟩
  · change ⟪patch.chart patch.base,back normal⟫_ℝ = 0
    rw [← forward.inner_map_map, cancel, chartAtPole.1]
    change ⟪act rotation⁻¹ 1 (pole axis),normal⟫_ℝ = 0
    rw [pole_rotate, ← chartAtPole.1]; exact unit.2.1
  · intro index
    let sample := forward ∘ patch.chart
    have diff := forward.toContinuousLinearMap.hasFDerivAt.comp patch.base
      (chartAtPole.smoothAt.differentiableAt (by simp)).hasFDerivAt
    have base : sample patch.base = pole axis := by
      change act rotation⁻¹ 1 (patch.chart patch.base) = _
      rw [chartAtPole.1, pole_rotate]
    have inside : ∀ᶠ arg in 𝓝 patch.base, sample arg ∈ inSpace surface := by
      filter_upwards [chartAtPole.locally_mem] with arg member
      change act rotation⁻¹ 1 (patch.chart arg) ∈ Subtype.val '' surface
      rw [← invariance rotation⁻¹ 1]; exact mem_image_of_mem _ member
    have perp := orthogonal_derivative chartAtPole unit diff.differentiableAt base inside (Round.axis index)
    change ⟪first patch.chart patch.base index,back normal⟫_ℝ = 0
    rw [← forward.inner_map_map, cancel]
    rw [diff.fderiv] at perp
    exact perp

theorem linear_flat {dim amb : ℕ} {surface : Set (Vec amb)} {point : Vec amb}
    {patch : Patch dim amb} (chartAtPoint : patch.At surface point) (read : Vec amb →L[ℝ] ℝ)
    (zeroAt : read point = 0) (tangent : ∀ vec, read (fderiv ℝ patch.chart patch.base vec) = 0)
    {eps : ℝ} (positive : 0 < eps) :
    ∀ᶠ other in 𝓝 point, other ∈ surface → |read other| ≤ eps * dist other point := by
  obtain ⟨coords, base, smooth, agrees⟩ := PatchCoordinates.smooth_local_coordinates chartAtPoint
  have chartD := (chartAtPoint.smoothAt.differentiableAt (by simp)).hasFDerivAt
  have diff := read.hasFDerivAt.comp patch.base chartD
  have vanish : read.comp (fderiv ℝ patch.chart patch.base) = 0 := by ext vec; exact tangent vec
  rw [vanish, ← base] at diff
  have projected := diff.comp point (smooth.differentiableAt (by simp)).hasFDerivAt
  filter_upwards [projected.isLittleO.bound positive, agrees] with other estimate hit member
  simpa only [Function.comp_apply, hit member, base, chartAtPoint.1, zeroAt, sub_zero,
    ContinuousLinearMap.zero_comp, zero_apply, Real.norm_eq_abs, dist_eq_norm] using estimate

def scalar (dim : ℕ) : Vec (dim+6) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (Fin.last (dim+5)))

theorem scalar_blocks {dim : ℕ} (vec : Vec (dim+6)) : scalar dim vec = (coordinates dim vec).snd.snd := rfl

theorem solution_flat {dim : ℕ} (large : 8 ≤ dim) {data : MovingData} {rows : BandRows}
    {force time map height} (solution : Solution dim (roundSection data rows) force time map height)
    {axis : Vec dim} (unitAxis : ‖axis‖ = 1) {eps : ℝ} (positive : 0 < eps) :
    ∀ᶠ other in 𝓝 (pole axis), other ∈ inSpace (range map) → |scalar dim other| ≤ eps * dist other (pole axis) := by
  let point : Sphere (dim+5) := ⟨pole axis, mem_sphere_zero_iff_norm.mpr (by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← (coordinates dim).norm_map, pole_blocks, WithLp.prod_norm_sq_eq_of_L2]
    change ‖axis‖ ^ 2 + ‖(0 : WithLp 2 (traceFree × ℝ))‖ ^ 2 = 1 ^ 2
    simp [unitAxis])⟩
  have fixed : sigma point = point := by
    apply Subtype.ext; apply (coordinates dim).injective
    change coordinates dim (reflection dim (pole axis)) = coordinates dim (pole axis)
    rw [Polar.coordinates_reflection, pole_blocks]; simp
  have paramPos : 0 < parameter dim := div_pos (by norm_num) (sub_pos.mpr (by exact_mod_cast (show 1 < dim by omega)))
  have contains (sample : Sphere (dim+5)) (eqn : sigma sample = sample) : sample ∈ range map :=
    solution.image ▸ FoldedEndpointBindingLimit.fixed_in_graph data rows paramPos solution.odd sample eqn
  let : SimplyConnectedSpace (Sphere (dim+4)) := RoundTopology.simplyConnectedSpace_sphere_of_two_le (by omega)
  have closed := RoundVar.closedSurface_of_embedding _ _ map solution.embedding
  obtain ⟨patch, chartAtPole⟩ := closed.2.2 _ (show point.val ∈ inSpace (range map) from ⟨point,contains point fixed,rfl⟩)
  obtain ⟨normal, cont, unit⟩ := RoundSphereNormalCover.sphere_embedding_normal (dim := dim+4) (by omega) map solution.embedding
  have normalAt := unit.2 _ _ chartAtPole
  have preserves : sigma '' range map = range map := by
    rw [solution.image]; exact FoldedEndpointOrbitClosure.reflection_closure dim _
      (FoldedEndpointSignedGraph.graph_reflect data rows _ solution.odd)
  have reverses := RoundReflectionNormalSign.normal_reverses closed (isConnected_range solution.embedding.isEmbedding.continuous)
    preserves cont unit contains ⟨point,fixed⟩ point (contains point fixed)
  rw [fixed, ← Polar.reflection_eq_reflectVector] at reverses
  let vec := normal point.val
  have front : (coordinates dim vec).fst = 0 := by
    have neg := congrArg (fun other => (coordinates dim other).fst) reverses
    rw [map_neg, Polar.coordinates_reflection] at neg
    change (coordinates dim vec).fst = -(coordinates dim vec).fst at neg
    ext index
    have eqn := congrArg (fun v : Vec dim => v index) neg
    change _ = -((coordinates dim vec).fst index) at eqn
    change (coordinates dim vec).fst index = 0
    linarith
  have middle : (coordinates dim vec).snd.fst = 0 := by
    apply Proof.NormalEquator.matrix_eq_zero
    intro rotation
    have sign := normal_rotation (FoldedEndpointOrbitClosure.solution_invariant solution) chartAtPole normalAt rotation
    let block := fun other : Vec (dim+6) => (coordinates dim other).snd.fst.val
    change act rotation 1 vec = vec ∨ act rotation 1 vec = -vec at sign
    have blocks := sign.imp (congrArg block) (congrArg block)
    simp only [block, Polar.coordinates_act, map_neg] at blocks
    exact blocks
  have nonzero : (coordinates dim vec).snd.snd ≠ 0 := by
    intro vanish
    have eqn := Proof.NormalEquator.inner_scalar vec vec front middle
    rw [real_inner_self_eq_norm_sq, normalAt.1, vanish] at eqn
    norm_num at eqn
  apply linear_flat chartAtPole (scalar dim) (by rw [scalar_blocks, pole_blocks]; rfl) _ positive
  intro vel
  have perp := tangent_orthogonal_to_normal normalAt vel
  rw [real_inner_comm, Proof.NormalEquator.inner_scalar vec _ front middle] at perp
  exact (mul_eq_zero.mp perp).resolve_right nonzero

end Cartan.BindingSolutionNormalSecants
