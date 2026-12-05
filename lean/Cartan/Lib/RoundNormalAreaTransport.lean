import Cartan.Lib.RoundNormalAreaChartLaw
import Cartan.Lib.RoundNormalAreaDensity
import Cartan.Lib.RoundNormalAreaMeasure

noncomputable section

open Set MeasureTheory Filter Topology Cartan.Round Cartan.NormalTube Cartan.Axial
open scoped ENNReal ContDiff

namespace Cartan.RoundAreaTransport

theorem area_image_eq_integral (law : Cartan.Spec.round_patch_hausdorff_area_formula)
    {k : ℕ} {carrier : Set (Space (k + 6))} {normal deform : Space (k + 6) → Space (k + 6)}
    (hcompact : IsCompact carrier) (hreg : Regular (k + 4) carrier)
    (hsphere : ∀ point ∈ carrier, ‖point‖ = 1) (hn : UnitNormal (k + 4) carrier normal)
    (hsmooth : SmoothAlong (k + 4) carrier deform) (hemb : IsClosedEmbedding (carrier.domRestrict deform))
    (himm : ∀ {chart : Space (k + 4) → Space (k + 6)} {dom : Set (Space (k + 4))},
      IsNormalChart carrier normal chart dom → ∀ base ∈ dom, Function.Injective (fderiv ℝ (deform ∘ chart) base)) :
    (μH[(k : ℝ) + 4] (deform '' carrier)).toReal =
      ∫ point in carrier, areaRatio (k + 4) carrier deform point ∂μH[(k : ℝ) + 4] := by
  let : CompactSpace carrier := isCompact_iff_compactSpace.mp hcompact
  let haus : Measure (Space (k + 6)) := μH[(k : ℝ) + 4]
  let initial := haus.comap (Subtype.val : carrier → Space (k + 6))
  let moved := haus.comap (carrier.domRestrict deform)
  let ratio := carrier.domRestrict (areaRatio (k + 4) carrier deform)
  let density (point : carrier) := ENNReal.ofReal (ratio point)
  have hr : Continuous ratio := continuousOn_iff_continuous_domRestrict.mp
    (continuousOn_areaRatio hreg hsphere hn hsmooth)
  have hdensity : Measurable density := hr.measurable.ennreal_ofReal
  obtain ⟨normConst, hpos, formula⟩ := law k
  have hmeas : moved = initial.withDensity density := by
    apply measure_eq_of_compact_charts
    intro point
    obtain ⟨patch, hpoint, dom, hb, hp⟩ := hreg _ point.2
    let chart := patch.chart
    have hc : IsNormalChart carrier normal chart dom := ⟨hp, hsphere, hn⟩
    let param (val : dom) : carrier := ⟨chart val, hc.mem val.2⟩
    have he : IsOpenEmbedding param := chart_openEmbedding hp (fun _ => hc.mem)
    refine ⟨range param, he.isOpen_range, ⟨⟨patch.base, hb⟩, Subtype.ext hpoint⟩, ?_⟩
    let weight (val : dom) := ENNReal.ofReal (normConst * areaElement chart val.val)
    have hw : Measurable weight := by
      have hj : Continuous (dom.domRestrict (areaElement chart)) := continuousOn_iff_continuous_domRestrict.mp
        (fun val hv => (continuousAt_areaElement (hc.contDiffAt_X hv)).continuousWithinAt)
      exact (measurable_const.mul hj.measurable).ennreal_ofReal
    let coordMass := volume.comap (Subtype.val : dom → Space (k + 4))
    apply measure_eq_on_chart he.measurableEmbedding initial moved coordMass weight density hw hdensity
    · exact chart_comap_density hc.isOpen.measurableSet
        (MeasurableEmbedding.subtype_coe hcompact.isClosed.measurableSet) he.measurableEmbedding
        (fun val => rfl) (formula _ _ _ hp)
    · let shifted := deform ∘ chart
      have hnew : ParametrizesOn (shifted '' dom) shifted dom :=
        ⟨hc.isOpen, hc.contDiffOn_comp hsmooth, fun base hv => himm hc base hv,
          hemb.isEmbedding.comp he.isEmbedding, univ, isOpen_univ, (inter_univ _).symm⟩
      have hweight : weight * (density ∘ param) = fun val : dom =>
          ENNReal.ofReal (normConst * areaElement shifted val.val) := by
        funext val
        change ENNReal.ofReal (normConst * areaElement chart val.val) *
          ENNReal.ofReal (areaRatio (k + 4) carrier deform (chart val.val)) = _
        rw [areaRatio_on_chart hc hsmooth val.2, ← ENNReal.ofReal_mul
          (mul_nonneg hpos.le (areaElement_pos (hc.injective_fderiv val.2)).le)]
        congr 1
        change normConst * areaElement chart val.val * (areaElement shifted val.val / areaElement chart val.val) = _
        field_simp [(areaElement_pos (hc.injective_fderiv val.2)).ne']
      rw [hweight]
      exact chart_comap_density hc.isOpen.measurableSet hemb.measurableEmbedding he.measurableEmbedding
        (fun val => rfl) (formula _ _ _ hnew)
  have hmass : haus (deform '' carrier) = ∫⁻ point, density point ∂initial := by
    have heq := congrArg (fun mass : Measure carrier => mass univ) hmeas
    change haus.comap (carrier.domRestrict deform) univ = _ at heq
    simpa only [hemb.measurableEmbedding.comap_apply, image_univ, Set.range_domRestrict,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] using heq
  rw [← integral_subtype_comap hcompact.isClosed.measurableSet]
  change (haus (deform '' carrier)).toReal = ∫ point, ratio point ∂initial
  have hnonneg : 0 ≤ᵐ[initial] ratio := Eventually.of_forall fun point : carrier =>
    areaRatio_nonneg (dim := k + 4) (carrier := carrier) (deform := deform) point.val
  exact (congrArg ENNReal.toReal hmass).trans
    (integral_eq_lintegral_of_nonneg_ae hnonneg hr.measurable.aestronglyMeasurable).symm

end Cartan.RoundAreaTransport
