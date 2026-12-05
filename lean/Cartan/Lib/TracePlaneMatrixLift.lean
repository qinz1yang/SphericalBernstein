import Cartan.Lib.TracePlaneWeylCoordinates
import Cartan.Lib.ShiftedNormMatrixExtrema
import Cartan.Lib.PolarOrthogonalActions
import Cartan.Lib.PolarOrderedDiagonalization
import Cartan.Lib.PolarSectionCoordinateBlocks
import Cartan.Lib.PolarSectionReordering
import Cartan.Lib.PolarDiagonalRecovery

noncomputable section

open scoped Matrix Matrix.Norms.L2Operator ContDiff Topology
open Cartan.Round Matrix Unitary Asymptotics

namespace Cartan.Polar.TracePlane

open scoped Matrix.Norms.Frobenius in
private def matrixBlockLinear (dim : ℕ) : Vec (dim + 6) →ₗ[ℝ] Mat := {
    toFun := fun point => (coordinates dim point).snd.fst.val
    map_add' := by intro first second; rw [map_add]; rfl
    map_smul' := by intro scalar first; rw [map_smul]; rfl }

def matrixBlock (dim : ℕ) : Vec (dim + 6) →L[ℝ] Mat := (matrixBlockLinear dim).toContinuousLinearMap

open scoped Matrix.Norms.Frobenius in
def axialBlock (dim : ℕ) : Vec (dim + 6) →L[ℝ] Vec dim :=
  LinearMap.toContinuousLinearMap {
    toFun := fun point => (coordinates dim point).fst
    map_add' := by intro first second; rw [map_add]; rfl
    map_smul' := by intro scalar first; rw [map_smul]; rfl }

open scoped Matrix.Norms.Frobenius in
def heightBlock (dim : ℕ) : Vec (dim + 6) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun point => (coordinates dim point).snd.snd
    map_add' := by intro first second; rw [map_add]; rfl
    map_smul' := by intro scalar first; rw [map_smul]; rfl }

def representative (dim : ℕ) (point : Vec (dim + 6)) : Plane :=
  ![upperEigenvalue (matrixBlock dim point), -upperEigenvalue (-matrixBlock dim point),
    ‖axialBlock dim point‖, heightBlock dim point]

theorem exists_lipschitz_representative (dim : ℕ) : ∃ bound, LipschitzWith bound (representative dim) := by
  let bound := max (3 * ‖matrixBlock dim‖₊) (max ‖axialBlock dim‖₊ ‖heightBlock dim‖₊)
  refine ⟨bound, ?_⟩
  have hupper := lipschitzWith_upperEigenvalue.comp (matrixBlock dim).lipschitzWith
  have hlower := (lipschitzWith_upperEigenvalue.comp ((matrixBlock dim).lipschitzWith.neg)).neg
  have haxial := lipschitzWith_one_norm.comp (axialBlock dim).lipschitzWith
  apply LipschitzWith.of_dist_le_mul
  intro first second
  rw [dist_pi_le_iff (by positivity)]
  intro index
  fin_cases index
  · exact (hupper.weaken (le_max_left ..)).dist_le_mul first second
  · exact (hlower.weaken (le_max_left ..)).dist_le_mul first second
  · exact (haxial.weaken (by rw [one_mul]; exact (le_max_left ..).trans (le_max_right ..))).dist_le_mul first second
  · exact ((heightBlock dim).lipschitzWith.weaken ((le_max_right ..).trans (le_max_right ..))).dist_le_mul first second

private def rotationUnitary (rotation : specialOrthogonalGroup (Fin 3) ℝ) : unitaryGroup (Fin 3) ℝ :=
  ⟨rotation.val, (mem_specialOrthogonalGroup_iff.mp rotation.property).1⟩

private theorem conjugate_eq (rotation : specialOrthogonalGroup (Fin 3) ℝ) (matrix : traceFree) :
    (conjugate rotation matrix).val = conjStarAlgAut ℝ _ (rotationUnitary rotation) matrix.val := by
  change _ = rotation.val * matrix.val * rotation.valᴴ
  simp [conjugate]

open scoped Matrix.Norms.Frobenius in
private theorem blocks_act {dim : ℕ} (rotation : specialOrthogonalGroup (Fin 3) ℝ)
    (orthogonal : orthogonalGroup (Fin dim) ℝ) (point : Vec (dim + 6)) :
    coordinates dim (act rotation orthogonal point) = WithLp.toLp 2
      (WithLp.toLp 2 (orthogonal.val.mulVec (coordinates dim point).fst.ofLp),
        WithLp.toLp 2 (conjugate rotation (coordinates dim point).snd.fst, (coordinates dim point).snd.snd)) :=
  (coordinates dim).apply_symm_apply _

set_option maxHeartbeats 1500000 in
theorem representative_act {dim : ℕ} (rotation : specialOrthogonalGroup (Fin 3) ℝ)
    (orthogonal : orthogonalGroup (Fin dim) ℝ) (point : Vec (dim + 6)) :
    representative dim (act rotation orthogonal point) = representative dim point := by
  have hup (matrix : traceFree) : upperEigenvalue (conjugate rotation matrix).val = upperEigenvalue matrix.val ∧
      upperEigenvalue (-(conjugate rotation matrix).val) = upperEigenvalue (-matrix.val) := by
    rw [conjugate_eq, ← map_neg, upperEigenvalue_conj, upperEigenvalue_conj]; exact ⟨rfl,rfl⟩
  have hm : matrixBlock dim (act rotation orthogonal point) = (conjugate rotation (coordinates dim point).snd.fst).val :=
    congrArg (fun blocks : Blocks dim => blocks.snd.fst.val) (blocks_act rotation orthogonal point)
  have ha : axialBlock dim (act rotation orthogonal point) = WithLp.toLp 2 (orthogonal.val.mulVec (axialBlock dim point).ofLp) :=
    congrArg (fun blocks : Blocks dim => blocks.fst) (blocks_act rotation orthogonal point)
  have hheight := congrArg (fun blocks : Blocks dim => blocks.snd.snd) (blocks_act rotation orthogonal point)
  have hh : heightBlock dim (act rotation orthogonal point) = heightBlock dim point := hheight
  unfold representative
  rw [hm, ha, hh, (hup _).1, (hup _).2, norm_axial_orthogonal]
  rfl

private theorem lower_diagonal (values : Fin 3 → ℝ) (least : Fin 3) (hle : ∀ entry, values least ≤ values entry) :
    -upperEigenvalue (-diagonal values) = values least := by
  rw [diagonal_neg, upperEigenvalue_diagonal least (fun entry => neg_le_neg (hle entry))]
  simp

private theorem diagonal_extrema (values : Fin 3 → ℝ) : ∃ perm : Equiv.Perm (Fin 3),
    upperEigenvalue (diagonal values) = values (perm 0) ∧ -upperEigenvalue (-diagonal values) = values (perm 1) := by
  let ordered := Tuple.sort values
  have htop : ∀ entry, values entry ≤ values (ordered 2) := by
    intro entry
    simpa [ordered] using (Tuple.monotone_sort values (show ordered.symm entry ≤ 2 by omega))
  have hlow : ∀ entry, values (ordered 0) ≤ values entry := by
    intro entry
    simpa [ordered] using (Tuple.monotone_sort values (show 0 ≤ ordered.symm entry from Fin.zero_le _))
  refine ⟨ordered * Equiv.swap 0 2 * Equiv.swap 1 2, ?_, ?_⟩
  · simpa [Equiv.Perm.mul_apply, Equiv.swap_apply_def] using upperEigenvalue_diagonal (ordered 2) htop
  · simpa [Equiv.Perm.mul_apply, Equiv.swap_apply_def] using lower_diagonal values (ordered 0) hlow

private theorem trace_square_conjugate (rotation : specialOrthogonalGroup (Fin 3) ℝ) (matrix : traceFree) :
    ((conjugate rotation matrix).val ^ 2).trace = (matrix.val ^ 2).trace := by
  rw [conjugate_eq, ← map_pow, conjStarAlgAut_apply, Matrix.trace_mul_cycle]
  rw [Unitary.coe_star_mul_self, Matrix.one_mul]

theorem representative_generators (dim : ℕ) (point : Vec (dim + 6)) :
    generator 0 (representative dim point) = ((matrixBlock dim point) ^ 2).trace / 2 ∧
    generator 1 (representative dim point) = -(matrixBlock dim point).det := by
  let matrix := (coordinates dim point).snd.fst
  obtain ⟨values, rotation, hord, hzero, hdiag⟩ := exists_ordered_rotation matrix
  have hu : upperEigenvalue matrix.val = values 0 := by
    rw [← upperEigenvalue_conj (rotationUnitary rotation), ← conjugate_eq, hdiag]
    exact upperEigenvalue_diagonal 0 fun entry => hord (Fin.zero_le entry)
  have hl : -upperEigenvalue (-matrix.val) = values 2 := by
    rw [← upperEigenvalue_conj (rotationUnitary rotation), map_neg, ← conjugate_eq, hdiag]
    exact lower_diagonal values 2 fun entry => hord (show entry ≤ 2 by omega)
  have ht := trace_square_conjugate rotation matrix
  rw [hdiag, diagonal_pow, Matrix.trace_diagonal] at ht
  have hd := congrArg Matrix.det hdiag
  have hdet := (mem_specialOrthogonalGroup_iff.mp rotation.property).2
  simp [conjugate, Matrix.det_mul, hdet] at hd
  rw [Fin.sum_univ_three] at hzero ht
  change upperEigenvalue matrix.val ^ 2 + upperEigenvalue matrix.val * -upperEigenvalue (-matrix.val) +
      (-upperEigenvalue (-matrix.val)) ^ 2 = (matrix.val ^ 2).trace / 2 ∧
      upperEigenvalue matrix.val * -upperEigenvalue (-matrix.val) *
        (upperEigenvalue matrix.val + -upperEigenvalue (-matrix.val)) = -matrix.val.det
  rw [hu, hl, ← ht, hd, Fin.prod_univ_three]
  simp only [Pi.pow_apply]
  rw [show values 1 = -values 0 - values 2 by linarith]
  constructor <;> ring

theorem contDiff_lifted_generator (dim : ℕ) (index : Fin 4) : ContDiff ℝ ∞ (generator index ∘ representative dim) := by
  fin_cases index
  · change ContDiff ℝ ∞ (generator 0 ∘ representative dim)
    rw [show generator 0 ∘ representative dim = _ from funext fun point => (representative_generators dim point).1]
    have htrace := (Matrix.traceLinearMap (Fin 3) ℝ ℝ).toContinuousLinearMap.contDiff (n := (∞ : ℕ∞ω))
    exact (htrace.comp ((matrixBlock dim).contDiff.pow 2)).div_const 2
  · change ContDiff ℝ ∞ (generator 1 ∘ representative dim)
    rw [show generator 1 ∘ representative dim = _ from funext fun point => (representative_generators dim point).2]
    have hentry (row col : Fin 3) : ContDiff ℝ ∞ (fun point => matrixBlock dim point row col) :=
      ((Matrix.entryLinearMap ℝ ℝ row col : Mat →ₗ[ℝ] ℝ).toContinuousLinearMap.contDiff).comp (matrixBlock dim).contDiff
    simp only [Matrix.det_fin_three]; fun_prop
  · exact (axialBlock dim).contDiff.norm_sq (𝕜 := ℝ)
  · exact (heightBlock dim).contDiff

def fromPlane (point : Plane) : Space 4 := coordOfValues (roots point) (point 2) (point 3)

def project (coord : Space 4) : Plane := ![eigenvalues coord 0, eigenvalues coord 1, coord 2, coord 3]

theorem roots_project (coord : Space 4) : roots (project coord) = eigenvalues coord := by
  ext entry; fin_cases entry <;> simp [project, roots, eigenvalues] <;> ring

theorem fromPlane_project (coord : Space 4) : fromPlane (project coord) = coord := by
  rw [fromPlane, roots_project]; exact coordOfValues_eigenvalues coord

theorem contDiff_fromPlane : ContDiff ℝ ∞ fromPlane := by
  apply contDiff_euclidean.mpr
  intro entry; fin_cases entry <;> simp [fromPlane, coordOfValues, roots] <;> fun_prop

theorem fromPlane_move (symmetry : Weyl) (point : Plane) : fromPlane (move symmetry point) =
    reorder (fromPlane point) symmetry.1 ((symmetry.2 : ℤ) : ℝ) := by
  let reordered := reorder (fromPlane point) symmetry.1 ((symmetry.2 : ℤ) : ℝ)
  have hr : roots (move symmetry point) = eigenvalues reordered := by
    rw [show eigenvalues reordered = eigenvalues (fromPlane point) ∘ symmetry.1 from eigenvalues_reorder ..,
      fromPlane, eigenvalues_coordOfValues (sum_roots point)]
    funext entry; exact roots_move ..
  change fromPlane (move symmetry point) = reordered
  rw [fromPlane, hr]
  exact coordOfValues_eigenvalues reordered

theorem symmetric_fromPlane {restricted : Space 4 → ℝ} (hw : WallSymmetries restricted) :
    Symmetric (restricted ∘ fromPlane) := by
  intro symmetry point
  rw [Function.comp_apply, fromPlane_move]
  apply hw
  exact_mod_cast Int.isUnit_eq_one_or symmetry.2.isUnit

theorem representative_section {dim : ℕ} (hdim : 1 ≤ dim) (coord : Space 4) :
    ∃ symmetry : Weyl, representative dim (sectionPoint dim coord) = move symmetry (project coord) := by
  obtain ⟨perm, hu, hl⟩ := diagonal_extrema (eigenvalues coord)
  obtain ⟨sign, hs⟩ : ∃ sign : ℤˣ, ((sign : ℤ) : ℝ) * coord 2 = |coord 2| := by
    by_cases h : 0 ≤ coord 2
    · exact ⟨1, by simp [abs_of_nonneg h]⟩
    · exact ⟨-1, by simp [abs_of_neg (lt_of_not_ge h)]⟩
  refine ⟨(perm, sign), ?_⟩
  have hm : matrixBlock dim (sectionPoint dim coord) = diagonal (eigenvalues coord) := sectionPoint_diagonal_block ..
  have ha : axialBlock dim (sectionPoint dim coord) = axialRay dim (coord 2) := sectionPoint_axial_block ..
  have hh : heightBlock dim (sectionPoint dim coord) = coord 3 := sectionPoint_height_block ..
  unfold representative move
  rw [hm, ha, hh, hu, hl, norm_axialRay hdim, roots_project]
  change ![_, _, |coord 2|, coord 3] = ![_, _, ((sign : ℤ) : ℝ) * coord 2, coord 3]
  rw [hs]

end Cartan.Polar.TracePlane
