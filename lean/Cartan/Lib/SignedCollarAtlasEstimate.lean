import Cartan.Lib.SignedNormalHolderChart
import Cartan.Lib.PhysicalHolderLocalization
import Cartan.Proof.schauder_atlas_second_jet_extension

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Cartan.SignedCollarAtlasEstimate

open SignedNormalHolderChart PhysicalHolderJetBounds PhysicalHolderAmbient

variable {dim order : ℕ} {surface : Set (Sphere (dim + 5))} (collar : Collar dim surface)

private def extension : (Vec (dim + 6) → ℝ) →ₗ[ℝ] (Vec (dim + 6) → ℝ) where
  toFun field point := collar.cutoff point * field (collar.foot point)
  map_add' _ _ := funext fun _ => mul_add ..
  map_smul' _ _ := funext fun _ => mul_left_comm ..

private theorem extension_mem (degree : order ≤ 2) (field : Ambient dim order) :
    ∃ other : Ambient dim order, valueMap other = extension collar (valueMap field) := by
  obtain ⟨bound, jet⟩ := PhysicalHolderLocalization.cutoff_comp_jetBound degree (jetBound_norm field)
    (collar.footSmooth.of_le (by simp)) collar.cutoffSmooth collar.compactCutoff
  obtain ⟨other, equal, _⟩ := ambient_of_jetBound jet
  exact ⟨other, equal⟩

private def projection (degree : order ≤ 2) : Ambient dim order →ₗ[ℝ] Ambient dim order where
  toFun field := (extension_mem collar degree field).choose
  map_add' left right := by
    apply contDiffHolderSpace_ext
    intro point
    apply congrFun ((extension_mem collar degree (left + right)).choose_spec.trans _) point
    rw [map_add, map_add]
    exact congrArg₂ (· + ·) (extension_mem collar degree left).choose_spec.symm
      (extension_mem collar degree right).choose_spec.symm
  map_smul' scalar field := by
    apply contDiffHolderSpace_ext
    intro point
    apply congrFun ((extension_mem collar degree (scalar • field)).choose_spec.trans _) point
    rw [map_smul, map_smul]
    exact congrArg (scalar • ·) (extension_mem collar degree field).choose_spec.symm

def collarProjection (degree : order ≤ 2) : Ambient dim order →L[ℝ] Ambient dim order :=
  ContinuousLinearMap.ofSeqClosedGraph (g := projection collar degree) (by
    intro seq field other converges images
    apply contDiffHolderSpace_ext
    intro point
    have evalLimit := (evaluation point).continuous.continuousAt.tendsto.comp images
    have footLimit := ((evaluation (collar.foot point)).continuous.continuousAt.tendsto.comp converges).const_mul
      (collar.cutoff point)
    apply tendsto_nhds_unique evalLimit
    convert footLimit using 1
    · ext index
      exact congrFun (extension_mem collar degree (seq index)).choose_spec point
    · exact congrArg nhds (congrFun (extension_mem collar degree field).choose_spec point))

theorem projection_of_eqOn (degree : order ≤ 2) (height : collar.sections order) (field : Ambient dim order)
    (agrees : EqOn (valueMap field) (collar.rep height) (Round.inSpace surface)) :
    collarProjection collar degree field = height.val := by
  apply contDiffHolderSpace_ext
  intro point
  refine (congrFun (extension_mem collar degree field).choose_spec point).trans ?_
  change collar.cutoff point * valueMap field (collar.foot point) = collar.rep height point
  refine Eq.trans ?_ (height.property.2 point).symm
  by_cases zero : collar.cutoff point = 0
  · rw [zero, zero_mul, zero_mul]
  · rw [agrees (collar.maps (collar.inside (subset_tsupport _ zero)))]

set_option maxHeartbeats 1500000 in
theorem norm_bound_of_atlas (atlas : PhysicalSchauderAtlas.Atlas (dim + 4) (dim + 6) (Round.inSpace surface))
    {bound : ℝ} (nonneg : 0 ≤ bound) : ∃ cap : ℝ, 0 ≤ cap ∧ ∀ height : collar.sections 2,
      (∀ index, EllipticRegularity.HolderJetBound (Metric.ball 0 1) 2 (1 / 8) bound
        (collar.rep height ∘ (atlas.patch index).chart)) → ‖height‖ ≤ cap := by
  obtain ⟨size, positive, extendJet⟩ := Proof.schauder_atlas_second_jet_extension (dim + 4) (dim + 6)
    (Round.inSpace surface) atlas
    (1 / 8) bound (by norm_num) (by norm_num) nonneg
  let project := collarProjection collar (order := 2) le_rfl
  refine ⟨‖project‖ * ((2 + 2 : ℝ) * size), mul_nonneg (norm_nonneg _) (mul_nonneg (by norm_num) positive), ?_⟩
  intro height jets
  obtain ⟨agrees, ambient⟩ := extendJet (collar.rep height) jets
  obtain ⟨field, repr, bounded⟩ := ambient_of_jetBound (dim := dim) (order := 2)
    (field := atlas.extend (collar.rep height)) (bound := size) ambient
  have fixed : project field = height.val := projection_of_eqOn collar le_rfl height field (by rw [repr]; exact agrees)
  change ‖height.val‖ ≤ _
  rw [← fixed]
  exact (project.le_opNorm field).trans (mul_le_mul_of_nonneg_left bounded (norm_nonneg _))

theorem estimate_of_unit_bound {operator : collar.sections 2 →L[ℝ] collar.sections 0}
    (nonempty : (Round.inSpace surface).Nonempty) {cap : ℝ}
    (unitBound : ∀ height : collar.sections 2, ContDiff ℝ Round.smoothOrder (collar.rep height) →
      ‖operator height‖ ≤ 1 → (∀ point ∈ Round.inSpace surface, |collar.rep height point| ≤ 1) →
      ‖height‖ ≤ cap) :
    ∃ constant : ℝ, 0 < constant ∧ ∀ (height : collar.sections 2) (bound : ℝ),
      ContDiff ℝ Round.smoothOrder (collar.rep height) →
      (∀ point ∈ Round.inSpace surface, |collar.rep height point| ≤ bound) →
      ‖height‖ ≤ constant * (‖operator height‖ + bound) := by
  refine ⟨max 1 cap, lt_of_lt_of_le zero_lt_one (le_max_left ..), ?_⟩
  intro height bound smooth bounded
  obtain ⟨point, onSurface⟩ := nonempty
  have boundNonneg := (abs_nonneg _).trans (bounded point onSurface)
  let size := ‖operator height‖ + bound
  have sizeNonneg : 0 ≤ size := add_nonneg (norm_nonneg _) boundNonneg
  by_cases positive : 0 < size
  · let scaled := size⁻¹ • height
    have repr (site) : collar.rep scaled site = size⁻¹ * collar.rep height site := rfl
    have small := unitBound scaled (contDiff_const.mul smooth) (by
      change ‖operator (size⁻¹ • height)‖ ≤ 1
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr positive), inv_mul_le_iff₀ positive]
      dsimp [size]; linarith) (by
      intro site inside
      rw [repr, abs_mul, abs_of_pos (inv_pos.mpr positive), inv_mul_le_iff₀ positive]
      rw [mul_one]; exact (bounded site inside).trans (le_add_of_nonneg_left (norm_nonneg _)))
    change ‖size⁻¹ • height‖ ≤ cap at small
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr positive), inv_mul_le_iff₀ positive] at small
    exact small.trans (by rw [mul_comm size]; exact mul_le_mul_of_nonneg_right (le_max_right ..) sizeNonneg)
  · have sizeZero : size = 0 := le_antisymm (le_of_not_gt positive) sizeNonneg
    have boundZero : bound = 0 := by dsimp [size] at sizeZero; linarith [norm_nonneg (operator height)]
    have same := projection_of_eqOn collar (order := 2) le_rfl height 0 (fun site inside => by
      simpa [boundZero] using (abs_nonpos_iff.mp (boundZero ▸ bounded site inside)).symm)
    have vanish : height = 0 := Subtype.ext ((map_zero _).symm.trans same).symm
    change ‖height‖ ≤ _ * size
    rw [vanish, norm_zero, sizeZero, mul_zero]

end Cartan.SignedCollarAtlasEstimate
