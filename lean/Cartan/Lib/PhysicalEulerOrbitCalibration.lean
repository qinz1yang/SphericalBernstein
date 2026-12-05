import Cartan.Lib.EulerAtlasCarrierPairing
import Cartan.Lib.MeridianAngularJacobian
import Cartan.Lib.MeridianAngularMass
import Cartan.Lib.PhysicalDistanceAreaVariation
import Cartan.Lib.PhysicalDistanceMeridianRank
import Cartan.Lib.PhysicalHeightSection
import Cartan.Proof.short_signed_area_variation_calibration

noncomputable section

open Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace Cartan.PhysicalEulerOrbitCalibration

open PhysicalSignedTube PhysicalDistanceHomotopy PhysicalDistanceSchauder PhysicalSchauderVariation
open PhysicalChamberForms FoldedEndpointOrbits PatchHausdorffArea PhysicalSourceChamberHalves

variable {dim : ℕ} {center : PhysicalCenter} {normal : Vec (dim + 6) → Vec (dim + 6)}

def areaScale (dim : ℕ) : ℝ := calibration dim * (normalization (dim + 4) : ℝ) /
  (2 * MeridianAngularMass.factor dim)

theorem explicit_orbit_area (dimension : 0 < dim) {meridian : Field (Vec 4)} (regular : RegularMeridian meridian)
    (separate : chamber.PairwiseDisjoint (fun site : ℝ × ℝ => Folded.meridianOrbit dim (meridian site.1 site.2)))
    (finite : IntegrableOn (fun site : ℝ × ℝ => (physicalGeometry dim meridian site.1 site.2).density) chamber) :
    (area (positiveSamples dim meridian)).toReal = MeridianAngularMass.factor dim *
      chamberIntegral (fun beta label => (physicalGeometry dim meridian beta label).density) := by
  cases dim with
  | zero => omega
  | succ count =>
    apply MeridianAngularMass.area_of_chart_jacobian regular separate finite
    exact fun param pos inside valid => MeridianAngularJacobian.chart_jacobian count regular param pos inside valid

theorem area_rate (dimension : dim = 4 ∨ dim = 6) (tube : SignedTube dim center normal)
    (bounds : ChamberBounds dim center) {height test : Height dim} (signed : SignedC2 dim center height)
    (short : inTube dim center height) (testSigned : SignedC2 dim center test) :
    firstArea dim center height test = areaScale dim * fullFirstArea dim center normal height test := by
  let scale : ℝ := normalization (dim + 4)
  let full := fun step : ℝ => (area (Round.graph (surface dim center) normal (height + step • test))).toReal / scale
  have scalePos : 0 < scale := by exact_mod_cast normalization_pos (dim + 4)
  have factorPos := MeridianAngularMass.factor_pos dim (by omega)
  have same : (fun step : ℝ => graphArea dim center (height + step • test)) =ᶠ[𝓝 0]
      fun step => areaScale dim * full step := by
    filter_upwards [Proof.physical_open_tube_signed_line dim center normal tube height test signed short testSigned] with step good
    let moved := height + step • test
    obtain ⟨positiveGraph, disjoint⟩ := Proof.physical_short_positive_orbit_identification dim center normal dimension tube moved good.1 good.2
    have halfArea := explicit_orbit_area (by omega : 0 < dim)
      (Proof.physical_short_displaced_meridian_regular dim center normal dimension tube bounds moved good.1 good.2) disjoint
      (Proof.physical_displaced_density_integrable_on_chamber dim center normal dimension tube bounds moved good.1.regular)
    change graphArea dim center moved = areaScale dim * ((area (Round.graph (surface dim center) normal moved)).toReal / scale)
    rw [Proof.physical_short_graph_reflection_doubling dim center normal dimension tube moved good.1 good.2,
      ENNReal.toReal_mul, positiveGraph, halfArea]
    simp only [graphArea, areaScale, ENNReal.toReal_ofNat]
    change _ = calibration dim * scale / _ * (_ / scale)
    field_simp [factorPos.ne', scalePos.ne']
  exact same.deriv_eq.trans (deriv_const_mul_field (areaScale dim))

theorem graphArea_line_derivative [NeZero dim] (tube : SignedTube dim center normal)
    (bounds : ChamberBounds dim center) {height test : Height dim} (regular : ContDiff ℝ 2 height)
    (short : inTube dim center height) (testReg : ContDiff ℝ 2 test) :
    HasDerivAt (fun step : ℝ => graphArea dim center (height + step • test)) (firstArea dim center height test) 0 := by
  apply DifferentiableAt.hasDerivAt
  apply (PhysicalDistanceAreaVariation.graphArea_hasDerivAt tube regular testReg _).differentiableAt
  intro point member
  exact PhysicalDistanceMeridianRank.displaced_metric_posDef tube bounds regular member
    (short _ (PhysicalHeightSection.section_mem tube ⟨member.1.1.le, member.1.2.le⟩
      ⟨by linarith [member.2.1, Real.pi_pos], member.2.2.le⟩)).le

def front (dim : ℕ) (center : PhysicalCenter) := Round.inSpace (positiveSamples dim (physicalPoint center))

theorem front_subset : front dim center ⊆ centerSet dim center := by
  rintro _ ⟨point, ⟨beta, label, inside, orbit⟩, rfl⟩
  exact ⟨point, ⟨beta, ⟨inside.1.1.le, inside.1.2.le⟩, label,
    ⟨by linarith [inside.2.1, Real.pi_pos], inside.2.2.le⟩, orbit⟩, rfl⟩

private theorem graph_zero {size : ℕ} (carrier : Set (Sphere (size+1))) (normal : Vec (size+2) → Vec (size+2)) :
    Round.graph carrier normal 0 = carrier := by
  simp [Round.graph, Round.inSpace, Round.normalPoint]

theorem reflected_integral (dimension : dim = 4 ∨ dim = 6) (tube : SignedTube dim center normal)
    {weight : Height dim} (continuous : Continuous weight)
    (even : ∀ point ∈ centerSet dim center, weight (reflection dim point) = weight point) :
    (∫ point, weight point ∂EulerAtlasCarrierPairing.mass dim center) =
      2 * ∫ point in front dim center, weight point ∂μH[((dim+4 : ℕ) : ℝ)] := by
  let carrier := centerSet dim center
  let mass : Measure (Vec (dim+6)) := μH[((dim+4 : ℕ) : ℝ)]
  let positive := front dim center
  let negative := reflection dim '' positive
  obtain ⟨base, emb, covers, samples, _⟩ := tube.parametrization
  let plot : Sphere (dim+4) → Vec (dim+6) := Subtype.val ∘ base
  have embedding : IsClosedEmbedding plot :=
    (continuous_subtype_val.comp emb.isEmbedding.continuous).isClosedEmbedding (Subtype.val_injective.comp emb.isEmbedding.injective)
  have frontEq : plot '' half dim false = positive := by
    rw [show plot = Subtype.val ∘ base from rfl, image_comp, image_half (by omega : 0 < dim) samples false]
    rfl
  have backEq : plot '' half dim true = negative := by
    rw [show plot = Subtype.val ∘ base from rfl, image_comp, image_half (by omega : 0 < dim) samples true, ← reflected_half, image_image]
    change _ = reflection dim '' (Subtype.val '' _)
    rw [image_image]
    rfl
  have frontMeas := frontEq ▸ embedding.measurableEmbedding.measurableSet_image.mpr (half_open dim false).measurableSet
  have backMeas := backEq ▸ embedding.measurableEmbedding.measurableSet_image.mpr (half_open dim true).measurableSet
  have frontSub : positive ⊆ carrier := front_subset
  have backSub : negative ⊆ carrier := by
    rw [← backEq, show plot = Subtype.val ∘ base from rfl, image_comp]
    apply image_mono
    rw [← covers]
    exact image_subset_range ..
  have disjoint : Disjoint positive negative := frontEq ▸ backEq ▸ (half_disjoint dim).image embedding.injective.injOn (subset_univ _) (subset_univ _)
  have reflectedMass : mass negative = mass positive := (reflection dim).isometry.hausdorffMeasure_image (Or.inl (by positivity)) _
  have zeroSigned : SignedC2 dim center 0 := ⟨contDiff_const, fun _ _ _ _ => rfl, fun _ _ => neg_zero.symm⟩
  have total := Proof.physical_short_graph_reflection_doubling dim center normal dimension tube 0 zeroSigned (fun _ _ => by norm_num)
  simp only [graph_zero, EquatorLatitudeArea.area_inSpace] at total
  have totalMass : mass carrier = 2 * mass positive := by simpa only [mass, carrier, positive, front, Nat.cast_add, Nat.cast_ofNat] using total
  have finite : mass carrier ≠ ⊤ := isFiniteMeasure_restrict.mp (EulerAtlasCarrierPairing.mass_finite tube)
  have full : positive ∪ negative =ᵐ[mass] carrier := ae_eq_of_subset_of_measure_ge (union_subset frontSub backSub)
    (by rw [measure_union disjoint backMeas, reflectedMass, totalMass, two_mul]) (frontMeas.union backMeas).nullMeasurableSet finite
  have integrable : IntegrableOn weight carrier mass := EulerAtlasCarrierPairing.integrable_center tube continuous
  have backInt : (∫ point in negative, weight point ∂mass) = ∫ point in positive, weight point ∂mass := by
    trans ∫ point in positive, weight (reflection dim point) ∂mass
    · exact ((reflection dim).toIsometryEquiv.measurePreserving_hausdorffMeasure (((dim+4 : ℕ) : ℝ))).setIntegral_image_emb
        (reflection dim).toHomeomorph.measurableEmbedding weight positive
    exact setIntegral_congr_fun frontMeas (fun point member => even point (frontSub member))
  change (∫ point in carrier, weight point ∂mass) = _
  rw [← setIntegral_congr_set full, setIntegral_union disjoint backMeas (integrable.mono_set frontSub) (integrable.mono_set backSub), backInt, two_mul]

end Cartan.PhysicalEulerOrbitCalibration
