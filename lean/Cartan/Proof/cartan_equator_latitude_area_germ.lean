import Cartan.Spec.cartan_equator_latitude_area_germ
import Cartan.Lib.EquatorLatitudeChartJacobian
import Cartan.Lib.EmbeddedPatchWeightedHausdorff

noncomputable section

open Set MeasureTheory Function Filter Topology
open scoped ENNReal ContDiff

namespace Cartan.Proof

open Cartan.Round Cartan.Polar Cartan.Polar.Latitude Cartan.EquatorLatitudeArea
open Cartan.EmbeddedPatchWeightedHausdorff

private theorem latitude_mass {dim : ℕ} {height : Vec (dim + 6) → ℝ}
    (hs : ∀ pt ∈ inSpace (equator dim), ContDiffAt ℝ 1 height pt)
    (hc : ∀ pt ∈ inSpace (equator dim), 0 < Real.cos (height pt)) :
    area (graph (equator dim) (equatorUnitNormal dim) height) = ∫⁻ pt in inSpace (equator dim),
      ENNReal.ofReal (equatorGraphDensity dim height pt) ∂μH[(dim : ℝ) + 4] := by
  rw [area_inSpace, latitude_image, ← show ((dim + 4 : ℕ) : ℝ) = (dim : ℝ) + 4 by simp]
  have hdif (pt) (hp : pt ∈ inSpace (equator dim)) := (hs pt hp).differentiableAt (by simp)
  have hcont : ContinuousOn (latitudeMap height) (inSpace (equator dim)) := fun pt hp =>
    (latitude_differentiableAt (hdif pt hp)).continuousAt.continuousWithinAt
  have hinj := latitude_injOn hc
  apply compact_gluing (compact_base dim) (regular_equator dim) hcont hinj
  intro chart domain hparam piece hm hsub
  have hchart : ∀ base ∈ domain, ContDiffAt ℝ 1 chart base := fun base hb =>
    (hparam.2.1.contDiffAt (hparam.1.mem_nhds hb)).of_le (by simp)
  have hi : InjOn chart domain := injOn_iff_injective.mpr hparam.2.2.2.1.injective
  have hreg := hparam.2.2.1
  obtain ⟨hood, _, heq⟩ := hparam.2.2.2.2
  have hmaps : MapsTo chart domain (inSpace (equator dim)) := fun base hb =>
    (show chart base ∈ inSpace (equator dim) ∩ hood from heq ▸ mem_image_of_mem chart hb).1
  have hevent (base) (hb : base ∈ domain) : ∀ᶠ x in 𝓝 base, chart x ∈ inSpace (equator dim) :=
    mem_of_superset (hparam.1.mem_nhds hb) (fun _ hx => hmaps hx)
  let deform := latitudeMap height ∘ chart
  have ratio (base) (hb : base ∈ domain) : (fderiv ℝ deform base).normDet =
      equatorGraphDensity dim height (chart base) * (fderiv ℝ chart base).normDet :=
    chart_jacobian_ratio ((hchart base hb).differentiableAt (by simp)) (hreg base hb) (hevent base hb)
      (hdif _ (hmaps hb)) (hc _ (hmaps hb))
  have df (base) (hb : base ∈ piece) : DifferentiableAt ℝ deform base :=
    (latitude_differentiableAt (hdif _ (hmaps (hsub hb)))).comp base ((hchart _ (hsub hb)).differentiableAt (by simp))
  have full (base) (hb : base ∈ piece) : Injective (fderiv ℝ deform base) := by
    have hnonzero := ((fderiv ℝ chart base).toLinearMap.normDet_ne_zero_tfae.out 5 1).mp (hreg base (hsub hb))
    apply ((fderiv ℝ deform base).toLinearMap.normDet_ne_zero_tfae.out 1 5).mp
    exact (ratio base (hsub hb)).trans_ne (mul_ne_zero (density_pos (hc _ (hmaps (hsub hb)))).ne' hnonzero)
  have hweight : ContinuousOn (fun pt => ENNReal.ofReal (equatorGraphDensity dim height pt)) (chart '' piece) := by
    rintro _ ⟨base, hb, rfl⟩
    exact (ENNReal.continuous_ofReal.continuousAt.comp (density_continuousAt (hs _ (hmaps (hsub hb))))).continuousWithinAt
  rw [← image_comp, chart_mass hm df full ((hinj.comp hi hmaps).mono hsub), weighted_chart hm
    (fun base hb => hchart base (hsub hb)) (fun base hb => hreg base (hsub hb)) (hi.mono hsub) hweight]
  apply setLIntegral_congr_fun hm
  intro base hb
  change ENNReal.ofReal (fderiv ℝ deform base).normDet = _
  rw [ratio base (hsub hb), mul_comm, ENNReal.ofReal_mul (fderiv ℝ chart base).normDet_nonneg]

private theorem integral_from_ambient {dim : ℕ} {field : Vec (dim + 6) → ℝ}
    (hc : ContinuousOn field (inSpace (equator dim))) (hn : ∀ pt ∈ inSpace (equator dim), 0 ≤ field pt) :
    equatorIntegral dim field = (∫⁻ pt in inSpace (equator dim), ENNReal.ofReal (field pt) ∂μH[(dim : ℝ) + 4]).toReal := by
  let incl : Sphere (dim + 5) → Vec (dim + 6) := Subtype.val
  let sphereMass : Measure (Sphere (dim + 5)) := μH[(dim : ℝ) + 4]
  let ambient : Measure (Vec (dim + 6)) := μH[(dim : ℝ) + 4]
  have hemi : Measurable incl := measurable_subtype_coe
  have eqpre : incl ⁻¹' inSpace (equator dim) = equator dim := Subtype.val_injective.preimage_image _
  have he : MeasurableSet (equator dim) := eqpre ▸ hemi (compact_base dim).measurableSet
  have mapsto : MapsTo incl (equator dim) (inSpace (equator dim)) := mapsTo_image _ _
  have hmap : (sphereMass.restrict (equator dim)).map incl = ambient.restrict (inSpace (equator dim)) := by
    ext piece hm
    rw [Measure.map_apply hemi hm, Measure.restrict_apply (hemi hm), Measure.restrict_apply hm]
    have iso : Isometry incl := isometry_subtype_coe
    have heq := iso.hausdorffMeasure_image (Or.inl (by positivity : (0 : ℝ) ≤ (dim : ℝ) + 4))
      (incl ⁻¹' piece ∩ equator dim)
    rw [image_preimage_inter] at heq
    exact heq.symm
  have hn' : 0 ≤ᵐ[sphereMass.restrict (equator dim)] (fun pt => field (incl pt)) :=
    (ae_restrict_mem he).mono (fun _ hx => hn _ (mapsto hx))
  have hm' : AEStronglyMeasurable (fun pt => field (incl pt)) (sphereMass.restrict (equator dim)) :=
    (hc.comp continuous_subtype_val.continuousOn mapsto).aestronglyMeasurable he
  change (∫ pt, field (incl pt) ∂sphereMass.restrict (equator dim)) =
    (∫⁻ pt, ENNReal.ofReal (field pt) ∂ambient.restrict (inSpace (equator dim))).toReal
  rw [integral_eq_lintegral_of_nonneg_ae hn' hm', ← hmap]
  have hmweight : AEMeasurable (fun pt => ENNReal.ofReal (field pt)) ((sphereMass.restrict (equator dim)).map incl) :=
    hmap ▸ (ENNReal.continuous_ofReal.comp_continuousOn hc).aemeasurable (compact_base dim).measurableSet
  rw [lintegral_map' hmweight hemi.aemeasurable]

theorem cartan_equator_latitude_area_germ : Cartan.Spec.cartan_equator_latitude_area_germ := by
  intro _ dim
  refine ⟨equator_area_finite dim, ?_⟩
  intro height hzero hsmooth
  filter_upwards [eventually_regular_slices hzero hsmooth] with time ht
  have hs := fun pt hp => (ht pt hp).1
  have hc := fun pt hp => (ht pt hp).2
  rw [latitude_mass hs hc, integral_from_ambient (fun pt hp => (density_continuousAt (hs pt hp)).continuousWithinAt)
    (fun pt hp => (density_pos (hc pt hp)).le)]

end Cartan.Proof
