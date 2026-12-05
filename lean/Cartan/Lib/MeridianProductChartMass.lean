import Cartan.Lib.EmbeddedPatchWeightedHausdorff
import Cartan.Lib.PhysicalAreaChamberMeasure

noncomputable section

open Set MeasureTheory Function Filter Topology Metric
open scoped ContDiff ENNReal

namespace Cartan.MeridianProductChartMass

open Round PatchHausdorffArea EmbeddedPatchWeightedHausdorff PhysicalChamberForms

def siteCoordinates : Vec 2 ≃L[ℝ] ℝ × ℝ :=
  (PiLp.continuousLinearEquiv 2 ℝ _).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)

def productCoordinates (dim : ℕ) : Vec (dim + 2) ≃L[ℝ] Vec dim × (ℝ × ℝ) :=
  (split dim 2).toContinuousLinearEquiv.trans <| (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).trans <|
    (ContinuousLinearEquiv.refl ℝ _).prodCongr siteCoordinates

theorem product_preserves_volume (dim : ℕ) : MeasurePreserving (productCoordinates dim) := by
  have hs : MeasurePreserving siteCoordinates :=
    (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  exact ((MeasurePreserving.id (volume : Measure (Vec dim))).prod hs).comp
    ((WithLp.volume_preserving_ofLp (Vec dim) (Vec 2)).comp (split dim 2).measurePreserving)

def chartOf {dim model amb : ℕ} (sweep : (ℝ × ℝ) × Vec model → Vec amb) (chart : Vec dim → Vec model)
    (input : Vec (dim + 2)) :=
  let parts := productCoordinates dim input
  sweep (parts.2, chart parts.1)

theorem normalized_chart_mass {dim amb : ℕ} {chart : Vec dim → Vec amb} {piece : Set (Vec dim)}
    (meas : MeasurableSet piece) (diff : ∀ base ∈ piece, DifferentiableAt ℝ chart base)
    (rank : ∀ base ∈ piece, Injective (fderiv ℝ chart base)) (inj : InjOn chart piece) :
    μH[(dim : ℝ)] (chart '' piece) = (normalization dim : ℝ≥0∞) *
      ∫⁻ base in piece, ENNReal.ofReal (fderiv ℝ chart base).normDet := by
  rw [chart_mass meas diff rank inj,
    show (μH[(dim : ℝ)] : Measure (Vec dim)) = normalization dim • volume from Measure.isAddLeftInvariant_eq_smul _ _,
    Measure.restrict_smul, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]

theorem local_product_mass {dim model amb : ℕ} {surface : Set (Vec model)}
    {sweep : (ℝ × ℝ) × Vec model → Vec amb} {density : (ℝ × ℝ) → ℝ}
    (hinj : InjOn sweep (chamber ×ˢ surface)) (hint : IntegrableOn density chamber)
    {chart : Vec dim → Vec model} {domain piece : Set (Vec dim)} (param : ParametrizesOn surface chart domain)
    (hp : MeasurableSet piece) (sub : piece ⊆ domain)
    (diff : ∀ pos, (productCoordinates dim pos).1 ∈ piece → (productCoordinates dim pos).2 ∈ chamber →
      DifferentiableAt ℝ (chartOf sweep chart) pos)
    (law : ∀ pos, (productCoordinates dim pos).1 ∈ piece → (productCoordinates dim pos).2 ∈ chamber →
      (fderiv ℝ (chartOf sweep chart) pos).normDet =
        (fderiv ℝ chart (productCoordinates dim pos).1).normDet * density (productCoordinates dim pos).2)
    (positive : ∀ site ∈ chamber, 0 < density site) :
    μH[((dim + 2 : ℕ) : ℝ)] (sweep '' (chamber ×ˢ (chart '' piece))) =
      ((normalization (dim + 2) : ℝ≥0∞) / normalization dim *
        (∫⁻ site in chamber, ENNReal.ofReal (density site))) * μH[(dim : ℝ)] (chart '' piece) := by
  let coords := productCoordinates dim
  let productSet := coords ⁻¹' (piece ×ˢ chamber)
  have pieceMeas : MeasurableSet productSet := (hp.prod PhysicalAreaChamberMeasure.chamber_measurable).preimage coords.continuous.measurable
  have inside : chart '' piece ⊆ surface := by
    obtain ⟨hood, _, eqn⟩ := param.2.2.2.2
    exact (image_mono sub).trans (eqn ▸ inter_subset_left)
  have im : chartOf sweep chart '' productSet = sweep '' (chamber ×ˢ (chart '' piece)) := by
    ext value
    constructor
    · rintro ⟨pos, member, rfl⟩
      exact ⟨_, ⟨member.2, _, member.1, rfl⟩, rfl⟩
    · rintro ⟨⟨site, _⟩, ⟨hs, base, hb, rfl⟩, rfl⟩
      refine ⟨coords.symm (base, site), ?_, ?_⟩
      · change coords (coords.symm (base, site)) ∈ piece ×ˢ chamber
        rw [coords.apply_symm_apply]; exact ⟨hb, hs⟩
      · change sweep ((coords (coords.symm _)).2, chart (coords (coords.symm _)).1) = _
        rw [coords.apply_symm_apply]
  have chartInj := injOn_iff_injective.mpr param.2.2.2.1.injective
  have inj : InjOn (chartOf sweep chart) productSet := by
    intro first hf second hs eqn
    have same := hinj (show ((coords first).2, chart (coords first).1) ∈ chamber ×ˢ surface from
      ⟨hf.2, inside ⟨_, hf.1, rfl⟩⟩) (show ((coords second).2, chart (coords second).1) ∈ chamber ×ˢ surface from
      ⟨hs.2, inside ⟨_, hs.1, rfl⟩⟩) eqn
    exact coords.injective (Prod.ext (chartInj (sub hf.1) (sub hs.1) (congrArg Prod.snd same)) (congrArg Prod.fst same))
  have rankAng (base) (hb : base ∈ piece) : 0 < (fderiv ℝ chart base).normDet := by
    apply lt_of_le_of_ne (fderiv ℝ chart base).normDet_nonneg
    intro zero
    exact (LinearMap.normDet_eq_zero_iff_ker_ne_bot.mp zero.symm) (LinearMap.ker_eq_bot.mpr (param.2.2.1 _ (sub hb)))
  have rank (pos) (hh : pos ∈ productSet) : Injective (fderiv ℝ (chartOf sweep chart) pos) := by
    apply LinearMap.ker_eq_bot.mp
    by_contra h
    have zero := LinearMap.normDet_eq_zero_iff_ker_ne_bot.mpr h
    exact (mul_pos (rankAng _ hh.1) (positive _ hh.2)).ne' ((law pos hh.1 hh.2).symm.trans zero)
  have angMeas : AEMeasurable (fun base => ENNReal.ofReal (fderiv ℝ chart base).normDet) (volume.restrict piece) := by
    refine ContinuousOn.aemeasurable ?_ hp
    intro base hb
    exact (ENNReal.continuous_ofReal.continuousAt.comp (continuous_normDet.continuousAt.comp
      ((param.2.1.contDiffAt (param.1.mem_nhds (sub hb))).continuousAt_fderiv (by simp)))).continuousWithinAt
  have hint' : AEMeasurable (fun site => ENNReal.ofReal (density site)) (volume.restrict chamber) :=
    hint.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have prodEq : (∫⁻ pos in productSet, ENNReal.ofReal (fderiv ℝ (chartOf sweep chart) pos).normDet) =
      (∫⁻ base in piece, ENNReal.ofReal (fderiv ℝ chart base).normDet) *
      ∫⁻ site in chamber, ENNReal.ofReal (density site) := by
    trans ∫⁻ pos in productSet, ENNReal.ofReal (fderiv ℝ chart (coords pos).1).normDet * ENNReal.ofReal (density (coords pos).2)
    · apply setLIntegral_congr_fun pieceMeas
      intro pos hh
      dsimp only
      rw [law pos hh.1 hh.2, ENNReal.ofReal_mul (fderiv ℝ chart _).normDet_nonneg]
    · rw [(product_preserves_volume dim).setLIntegral_comp_preimage_emb coords.toHomeomorph.measurableEmbedding
        (fun parts => ENNReal.ofReal (fderiv ℝ chart parts.1).normDet * ENNReal.ofReal (density parts.2)) (piece ×ˢ chamber),
        Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod_mul angMeas hint']
  rw [← im, normalized_chart_mass pieceMeas (fun pos hh => diff pos hh.1 hh.2) rank inj, prodEq,
    normalized_chart_mass hp (fun base hb => (param.2.1.contDiffAt (param.1.mem_nhds (sub hb))).differentiableAt (by simp))
      (fun base hb => param.2.2.1 _ (sub hb)) (chartInj.mono sub)]
  have nz : (normalization dim : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr (normalization_pos dim).ne'
  rw [div_eq_mul_inv]
  calc _ = (↑(normalization (dim + 2)) * ((↑(normalization dim) : ℝ≥0∞)⁻¹ * ↑(normalization dim))) *
        ((∫⁻ base in piece, ENNReal.ofReal (fderiv ℝ chart base).normDet) * ∫⁻ site in chamber, ENNReal.ofReal (density site)) := by
          rw [ENNReal.inv_mul_cancel nz ENNReal.coe_ne_top, mul_one]
       _ = _ := by ac_rfl

end Cartan.MeridianProductChartMass
