import Cartan.Lib.PhysicalCenterHausdorffEnergy
import Cartan.Lib.PhysicalPolarTestAverage
import Cartan.Lib.SchauderShortGraphMass

noncomputable section

open Set MeasureTheory
open scoped ENNReal ContDiff

namespace Cartan.PhysicalCenterProjectedLoad

open PhysicalDistanceHomotopy PhysicalDistanceSchauder PhysicalCenterHausdorffEnergy PhysicalPolarTestAverage

variable {dim : ℕ} {center : PhysicalCenter} {normal : Vec (dim + 6) → Vec (dim + 6)}

theorem center_finite (tube : PhysicalSignedTube.SignedTube dim center normal) :
    μH[(dim : ℝ) + 4] (centerSet dim center) < ⊤ := by
  have finite := SchauderShortGraphMass.mass_finite tube (height := 0) contDiff_const
  have identity : SchauderShortGraphMass.displaced normal 0 = id := by funext point; simp [SchauderShortGraphMass.displaced, Round.normalPoint]
  simpa [identity] using finite

theorem isometry_integral (tube : PhysicalSignedTube.SignedTube dim center normal)
    {move : Vec (dim + 6) → Vec (dim + 6)} (iso : Isometry move)
    (image : move '' centerSet dim center = centerSet dim center) (field : Height dim) :
    centerIntegral dim center (field ∘ move) = centerIntegral dim center field := by
  let carrier := centerSet dim center
  let haus : Measure (Vec (dim + 6)) := μH[(dim : ℝ) + 4]
  have measurable : MeasurableSet carrier := (SchauderShortGraphMass.center_compact tube).measurableSet
  have pre : move ⁻¹' carrier = carrier := by
    calc move ⁻¹' carrier = move ⁻¹' (move '' carrier) := congrArg (preimage move) image.symm
         _ = carrier := preimage_image_eq _ iso.injective
  have within : carrier ⊆ range move := image.symm.subset.trans (image_subset_range move carrier)
  have preserves : MeasurePreserving move (haus.restrict carrier) (haus.restrict carrier) := by
    refine ⟨iso.continuous.measurable, ?_⟩
    calc
      (haus.restrict carrier).map move = (haus.map move).restrict carrier := by rw [Measure.restrict_map iso.continuous.measurable measurable, pre]
      _ = haus.restrict carrier := by
        rw [show haus.map move = haus.restrict (range move) from iso.map_hausdorffMeasure (Or.inl (by positivity)),
          Measure.restrict_restrict measurable, inter_eq_left.mpr within]
  exact preserves.integral_comp iso.isClosedEmbedding.measurableEmbedding field

theorem center_projection (tube : PhysicalSignedTube.SignedTube dim center normal) {field test : Height dim}
    (regular : ContinuousOn field (centerSet dim center)) (signed : SignedTrace dim center field) (testReg : ContDiff ℝ 2 test) :
    centerIntegral dim center (fun point => field point * projected test point) =
      centerIntegral dim center (fun point => field point * test point) := by
  let carrier := centerSet dim center
  have compact : IsCompact carrier := SchauderShortGraphMass.center_compact tube
  let : CompactSpace carrier := isCompact_iff_compactSpace.mp compact
  let haus : Measure (Vec (dim + 6)) := μH[(dim : ℝ) + 4]
  let measure := haus.comap (Subtype.val : carrier → Vec (dim + 6))
  let : IsFiniteMeasure measure := by
    constructor
    change haus.comap _ univ < ⊤
    rw [(MeasurableEmbedding.subtype_coe compact.measurableSet).comap_apply, image_univ, Subtype.range_coe]
    exact center_finite tube
  have fieldCont : Continuous (fun point : carrier => field point.val) := continuousOn_iff_continuous_domRestrict.mp regular
  have transfer (func : Height dim) : (∫ point : carrier, func point.val ∂measure) = centerIntegral dim center func :=
    integral_subtype_comap compact.measurableSet func
  let odd := oddPart test
  have oddCont : Continuous odd := (oddPart_regular testReg).continuous
  have rot (element : PhysicalPolarTestAverage.Group dim) :
      (∫ point : carrier, field point.val * odd (operator element point.val) ∂measure) =
        ∫ point : carrier, field point.val * odd point.val ∂measure := by
    calc
      _ = ∫ point : carrier, field (operator element point.val) * odd (operator element point.val) ∂measure := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun point => congrArg (· * odd (operator element point.val))
          (signed.1 element.1 element.2 point.val point.property).symm
      _ = _ := (transfer ((fun point => field point * odd point) ∘ operator element)).trans
        ((isometry_integral tube (Polar.actLinearIsometry element.1 element.2).isometry (tube.invariantImage ..) _).trans (transfer _).symm)
  have reflected : reflection dim '' carrier = carrier := by
    calc
      _ = Subtype.val '' (sigma '' PhysicalSignedTube.surface dim center) := by simp only [carrier, Round.inSpace, image_image]; rfl
      _ = carrier := by rw [tube.reflectedImage]; rfl
  let reflectedTest := fun point => -test (reflection dim point)
  have reflectCont : Continuous reflectedTest := (testReg.continuous.comp (reflection dim).continuous).neg
  have reflEq : (∫ point : carrier, field point.val * reflectedTest point.val ∂measure) =
      ∫ point : carrier, field point.val * test point.val ∂measure := by
    calc
      _ = ∫ point : carrier, field (reflection dim point.val) * test (reflection dim point.val) ∂measure := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun point => by
          change field point.val * -test (reflection dim point.val) = field (reflection dim point.val) * _
          rw [signed.2 _ point.property, neg_mul, mul_neg]
      _ = _ := (transfer ((fun point => field point * test point) ∘ reflection dim)).trans
        ((isometry_integral tube (reflection dim).isometry reflected _).trans (transfer _).symm)
  let family := fun pair : carrier × PhysicalPolarTestAverage.Group dim =>
    field pair.1.val * odd (operator pair.2 pair.1.val)
  have continuousFamily : Continuous family := (fieldCont.comp continuous_fst).mul (oddCont.comp
    (((continuous_operator dim).comp continuous_snd).clm_apply (continuous_subtype_val.comp continuous_fst)))
  have integrable : Integrable family (measure.prod (mass dim)) :=
    continuousFamily.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← transfer, ← transfer]
  calc
    _ = ∫ point : carrier, ∫ element, family (point, element) ∂mass dim ∂measure := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun point => (integral_const_mul ..).symm
    _ = ∫ element, ∫ point : carrier, family (point, element) ∂measure ∂mass dim := integral_integral_swap integrable
    _ = ∫ point : carrier, field point.val * odd point.val ∂measure := by
      simp_rw [show ∀ element, (∫ point : carrier, family (point, element) ∂measure) = _ from rot]
      simp
    _ = _ := by
      have bound {func : Height dim} (hc : Continuous func) : Integrable (fun point : carrier => field point.val * func point.val) measure :=
        (fieldCont.mul (hc.comp continuous_subtype_val)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      calc
        _ = ∫ point : carrier, (1 / 2 : ℝ) * (field point.val * test point.val + field point.val * reflectedTest point.val) ∂measure := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall fun point => by dsimp [odd, oddPart, reflectedTest]; ring
        _ = _ := by rw [integral_const_mul, integral_add (bound testReg.continuous) (bound reflectCont), reflEq]; ring

end Cartan.PhysicalCenterProjectedLoad
