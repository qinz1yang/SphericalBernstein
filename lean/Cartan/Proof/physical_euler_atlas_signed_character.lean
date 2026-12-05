import Cartan.Spec.physical_euler_atlas_signed_character
import Cartan.Lib.EulerAtlasCarrierPairing
import Cartan.Lib.EulerIsometryDetection
import Cartan.Lib.SignedGraphTestOrbits

noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace Cartan.Proof

open PhysicalDistanceHomotopy PhysicalDistanceSchauder PhysicalSchauderAtlas PhysicalSchauderVariation
  PhysicalSignedTube PhysicalEulerAtlas EulerAtlasCarrierPairing

theorem physical_euler_atlas_signed_character : Cartan.Spec.physical_euler_atlas_signed_character := by
  intro dim center normal _ tube atlas time height signed short
  let carrier := centerSet dim center
  let value := field atlas normal time height
  let areaRate := fullFirstArea dim center normal
  have zeroSigned : SignedC2 dim center 0 := ⟨contDiff_const, fun _ _ _ _ => rfl, fun _ _ => neg_zero.symm⟩
  have regular : Continuous value := field_continuous tube atlas time signed.regular short
  have : IsFiniteMeasure (mass dim center) := mass_finite tube
  have character (move : Vec (dim + 6) ≃ₗᵢ[ℝ] Vec (dim + 6)) (sign : ℝ) (base : move '' carrier = carrier)
      (transform : ∀ (test : Height dim) (graph : Height dim), SignedC2 dim center graph →
        areaRate graph (fun point => sign * test (move point)) = areaRate graph test) :
      ∀ point ∈ carrier, value (move point) = sign * value point := by
    have pre : move ⁻¹' carrier = carrier := by
      conv_lhs => rw [← base]
      exact move.injective.preimage_image _
    have preserves := (move.toIsometryEquiv.measurePreserving_hausdorffMeasure (((dim + 4 : ℕ) : ℝ))).restrict_preimage
      (SchauderShortGraphMass.center_compact tube).measurableSet
    change MeasurePreserving move ((_ : Measure (Vec (dim + 6))).restrict (move ⁻¹' carrier)) (mass dim center) at preserves
    rw [pre] at preserves
    have ae := EulerIsometryDetection.ae_character (measure := mass dim center) move sign preserves regular (by
      intro test testReg
      have pulledReg : ContDiff ℝ 2 (fun site => sign * test (move site)) :=
        (contDiff_const (c := sign)).mul (testReg.comp move.contDiff)
      calc
        _ = (PatchHausdorffArea.normalization (dim + 4) : ℝ) *
            (areaRate height (fun site => sign * test (move site)) - (1 - time) * areaRate 0 (fun site => sign * test (move site))) :=
          field_pairing tube atlas time signed.regular short _ pulledReg
        _ = _ := by
          rw [transform test height signed, transform test 0 zeroSigned]
          exact (field_pairing tube atlas time signed.regular short test testReg).symm)
    have everywhere := EulerIsometryDetection.on_carrier atlas
      ((regular.comp move.continuous).sub (continuous_const.mul regular)) ae
    exact fun _ hp => sub_eq_zero.mp (everywhere hp)
  constructor
  · intro rotation orthogonal point hp
    let move := (Polar.actLinearIsometry rotation orthogonal).toLinearIsometryEquiv rfl
    have move_apply (site) : move site = act rotation orthogonal site :=
      LinearIsometry.toLinearIsometryEquiv_apply _ rfl site
    have eqn := character move 1 (tube.invariantImage _ _) (fun test graph hs => by
      simp only [one_mul, move_apply]
      exact SignedGraphTestOrbits.rotated_firstArea tube hs test rotation orthogonal) point hp
    simpa only [one_mul, move_apply, value] using eqn
  · intro point hp
    have base : reflection dim '' carrier = carrier := by
      calc
        _ = Subtype.val '' (sigma '' surface dim center) := by simp only [carrier, Round.inSpace, image_image]; rfl
        _ = _ := by rw [tube.reflectedImage]; rfl
    have eqn := character (reflection dim) (-1) base (fun test graph hs => by
      simpa only [neg_one_mul] using SignedGraphTestOrbits.reflected_firstArea tube hs test) point hp
    simpa only [neg_one_mul] using eqn

end Cartan.Proof
