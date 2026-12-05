import Cartan.Defs

noncomputable section

open Set MeasureTheory Metric ContinuousLinearMap
open scoped ContDiff Convolution Topology

namespace Cartan.InvariantAmbientCutoff

variable {size : ℕ}

def kernel (radius : ℝ) (point : Vec size) : ℝ := Real.smoothTransition (1 - ‖point‖ ^ 2 / radius ^ 2)

theorem kernel_smooth (radius : ℝ) : ContDiff ℝ ∞ (kernel (size := size) radius) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub ((contDiff_norm_sq ℝ).div_const _))

theorem kernel_nonneg (radius : ℝ) (point : Vec size) : 0 ≤ kernel radius point := Real.smoothTransition.nonneg _

theorem kernel_zero {radius : ℝ} (pos : 0 < radius) {point : Vec size} (far : radius ≤ ‖point‖) : kernel radius point = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  apply sub_nonpos.mpr
  rw [le_div_iff₀ (sq_pos_of_pos pos), one_mul]
  gcongr

theorem kernel_compact {radius : ℝ} (pos : 0 < radius) : HasCompactSupport (kernel (size := size) radius) := by
  apply (isCompact_closedBall (0 : Vec size) radius).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ isClosed_closedBall
  intro point member
  rw [mem_closedBall, dist_zero_right]
  exact le_of_not_gt (fun far => member (kernel_zero pos far.le))

def cutoff (region : Set (Vec size)) (radius : ℝ) : Vec size → ℝ :=
  ((thickening radius region).indicator (fun _ => (1 : ℝ))) ⋆[lsmul ℝ ℝ, volume] kernel radius

theorem cutoff_smooth (region : Set (Vec size)) {radius : ℝ} (pos : 0 < radius) : ContDiff ℝ ∞ (cutoff region radius) :=
  (kernel_compact pos).contDiff_convolution_right (lsmul ℝ ℝ)
    ((locallyIntegrable_const (1 : ℝ)).indicator isOpen_thickening.measurableSet) (kernel_smooth radius)

theorem cutoff_formula (region : Set (Vec size)) (radius : ℝ) (point : Vec size) :
    cutoff region radius point = ∫ loc in thickening radius region, kernel radius (point - loc) := by
  rw [cutoff, convolution_def, ← integral_indicator isOpen_thickening.measurableSet]
  apply integral_congr_ae
  filter_upwards with loc
  by_cases inside : loc ∈ thickening radius region <;> simp [inside]

theorem cutoff_nonneg (region : Set (Vec size)) (radius : ℝ) (point : Vec size) : 0 ≤ cutoff region radius point := by
  rw [cutoff_formula]
  exact integral_nonneg fun _ => kernel_nonneg ..

theorem cutoff_pos {region : Set (Vec size)} {radius : ℝ} (pos : 0 < radius) {point : Vec size} (member : point ∈ region) :
    0 < cutoff region radius point := by
  rw [cutoff_formula, setIntegral_eq_integral_of_forall_compl_eq_zero (fun loc outside => kernel_zero pos <| by
    rw [← dist_eq_norm, dist_comm]
    exact le_of_not_gt (fun near => outside (mem_thickening_iff.mpr ⟨point, member, near⟩)))]
  have translate : Continuous (fun loc : Vec size => kernel radius (point - loc)) :=
    (kernel_smooth radius).continuous.comp (continuous_const.sub continuous_id)
  have compact : HasCompactSupport (fun loc : Vec size => kernel radius (point - loc)) :=
    (kernel_compact pos).comp_homeomorph (Homeomorph.subLeft point)
  apply integral_pos_of_integrable_nonneg_nonzero (x := point) translate (translate.integrable_of_hasCompactSupport compact)
    (fun _ => kernel_nonneg ..)
  simp [kernel]

theorem cutoff_zero {region : Set (Vec size)} {radius : ℝ} (pos : 0 < radius) {point : Vec size}
    (far : point ∉ thickening (2 * radius) region) : cutoff region radius point = 0 := by
  rw [cutoff_formula]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro loc member
  obtain ⟨base, atBase, close⟩ := mem_thickening_iff.mp member
  apply kernel_zero pos
  rw [← dist_eq_norm]
  apply le_of_not_gt
  intro near
  apply far (mem_thickening_iff.mpr ⟨base, atBase, ?_⟩)
  linarith [dist_triangle point loc base]

theorem cutoff_map (equiv : Vec size ≃ₗᵢ[ℝ] Vec size) (region : Set (Vec size)) (radius : ℝ) (point : Vec size) :
    cutoff (equiv '' region) radius (equiv point) = cutoff region radius point := by
  have eqSet : thickening radius (equiv '' region) = equiv '' thickening radius region := by
    ext loc
    constructor
    · intro member
      obtain ⟨_, ⟨base, inside, rfl⟩, near⟩ := mem_thickening_iff.mp member
      refine ⟨equiv.symm loc, mem_thickening_iff.mpr ⟨base, inside, ?_⟩, equiv.apply_symm_apply loc⟩
      rw [← equiv.isometry.dist_eq (equiv.symm loc) base, equiv.apply_symm_apply]
      exact near
    · rintro ⟨source, inside, rfl⟩
      obtain ⟨base, member, near⟩ := mem_thickening_iff.mp inside
      exact mem_thickening_iff.mpr ⟨equiv base, mem_image_of_mem _ member, (equiv.dist_map _ _).trans_lt near⟩
  rw [cutoff_formula, cutoff_formula, eqSet, equiv.measurePreserving.setIntegral_image_emb equiv.toHomeomorph.measurableEmbedding]
  simp only [kernel, ← equiv.map_sub, equiv.norm_map]

end Cartan.InvariantAmbientCutoff
