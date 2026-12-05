import Cartan.Lib.EquatorChamberEnergy
import Cartan.Lib.EquatorStereographicPatches
import Cartan.Lib.EquatorLatitudeSymmetry
import Cartan.Lib.CartanOrbitBlocks
import Cartan.Lib.PolarSectionReordering

noncomputable section

open Function Metric Filter Topology
open scoped ContDiff Matrix Matrix.Norms.Frobenius

namespace Cartan.EquatorMeridianRestriction

open EquatorChamber Polar Polar.Latitude Round

theorem meridian_smooth (dim : ℕ) : ContDiff ℝ ∞ (uncurry (meridianPoint dim)) := by
  have sourceSmooth : ContDiff ℝ ∞ (uncurry sourceSection) := by
    apply contDiff_euclidean.mpr
    intro index
    fin_cases index <;> simp [uncurry, sourceSection] <;> fun_prop
  exact (contDiff_sectionPoint dim).comp (lift_smooth.comp sourceSmooth)

theorem meridian_mem {dim : ℕ} (hdim : 1 ≤ dim) (beta angle : ℝ) :
    meridianPoint dim beta angle ∈ inSpace (equator dim) := by
  apply mem_base.mpr
  constructor
  · change ‖sectionPoint dim (lift (sourceSection beta angle))‖ = 1
    rw [norm_sectionPoint hdim, norm_lift]
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [EuclideanSpace.real_norm_sq_eq]
    norm_num [sourceSection, Fin.sum_univ_succ, Real.norm_eq_abs, sq_abs, mul_pow]
    nlinarith [congrArg (fun value : ℝ => Real.sin beta ^ 2 * value)
      (Real.sin_sq_add_cos_sq angle), Real.sin_sq_add_cos_sq beta]
  · rw [← scalar_block]
    exact (sectionPoint_height_block dim _).trans (scalar_lift (sourceSection beta angle))

theorem smoothAlong_comp {dim : ℕ} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {field : Vec (dim + 6) → F} {param : E → Vec (dim + 6)}
    (fieldSmooth : SmoothAlong (dim + 4) (inSpace (equator dim)) field)
    (paramSmooth : ContDiff ℝ ∞ param) (paramMem : ∀ pos, param pos ∈ inSpace (equator dim)) :
    ContDiff ℝ ∞ (field ∘ param) := by
  apply contDiff_iff_contDiffAt.mpr
  intro center
  let coord := front ∘ param
  have coordSmooth : ContDiff ℝ ∞ coord := front_smooth.comp paramSmooth
  have coordNorm (pos : E) : ‖coord pos‖ = 1 := norm_front (paramMem pos)
  obtain ⟨patch, encode, hpatch, hbase, hencode, hchart⟩ := stereographic_patch
    (dim := dim) ⟨coord center, mem_sphere_zero_iff_norm.mpr (coordNorm center)⟩
  have patchSmooth := fieldSmooth _ patch hpatch
  rw [← hbase] at patchSmooth
  apply (patchSmooth.comp (f := encode ∘ coord) center
    (hencode.comp (f := coord) center coordSmooth.contDiffAt)).congr_of_eventuallyEq
  filter_upwards [coordSmooth.continuous.continuousAt.tendsto hchart] with pos hpos
  exact congrArg field ((hpos (coordNorm pos)).trans (lift_front (paramMem pos))).symm

theorem seam_reflection_orbit (dim : ℕ) (beta : ℝ) :
    SameOrbit dim (meridianPoint dim beta 0) (reflection dim (meridianPoint dim beta 0)) := by
  let coord := appendReal (sourceSection beta 0) 0
  have second_zero : coord 1 = 0 := by
    change Real.sin beta * Real.sin 0 = 0
    simp
  have scalar_zero : coord 3 = 0 := rfl
  have permutes : eigenvalues coord ∘ Equiv.swap (0 : Fin 3) 1 =
      fun index => -eigenvalues coord index := by
    funext index
    fin_cases index <;> norm_num [Function.comp, Equiv.swap_apply_def, eigenvalues, second_zero]
  obtain ⟨rotation, rotates⟩ := exists_rotation_permuting_diagonal (Equiv.swap (0 : Fin 3) 1)
  change SameOrbit dim (sectionPoint dim coord) (reflection dim (sectionPoint dim coord))
  refine ⟨rotation, 1, (coordinates dim).injective ?_⟩
  rw [coordinates_act, coordinates_reflection]
  apply WithLp.ofLp_injective
  apply Prod.ext
  · change WithLp.toLp 2 ((1 : Matrix (Fin dim) (Fin dim) ℝ).mulVec _) = _
    rw [Matrix.one_mulVec]
  · apply WithLp.ofLp_injective
    apply Prod.ext
    · apply Subtype.ext
      change rotation.val * (coordinates dim (sectionPoint dim coord)).snd.fst.val * rotation.valᵀ =
        -(coordinates dim (sectionPoint dim coord)).snd.fst.val
      rw [sectionPoint_diagonal_block, rotates, permutes, Matrix.diagonal_neg]
    · change (coordinates dim (sectionPoint dim coord)).snd.snd =
        -(coordinates dim (sectionPoint dim coord)).snd.snd
      rw [sectionPoint_height_block, scalar_zero, neg_zero]

end Cartan.EquatorMeridianRestriction
