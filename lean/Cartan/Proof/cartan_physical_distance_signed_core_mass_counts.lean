import Cartan.Spec.cartan_physical_distance_signed_core_mass_counts
import Cartan.Lib.PhysicalSignedChamberGram
import Cartan.Lib.PhysicalSignedTestExtension

noncomputable section

open Set MeasureTheory Filter
open scoped Topology ContDiff

namespace Cartan.Proof

open PhysicalSignedTube PhysicalChamberForms PhysicalDistanceMassForms PhysicalTrialQuadrature
open PhysicalSignedMassPairing PhysicalSignedCoreApproximation PhysicalSignedChamberGram
open NegativePlaneSequentialTransfer Spectral

namespace SignedCoreCounts

variable {dim count : ℕ} {center : PhysicalCenter} {normal : Vec (dim + 6) → Vec (dim + 6)}

theorem form_smul (bounds : ChamberBounds dim center) (alpha shift scalar : ℝ) (test : tests) :
    form dim center alpha shift (scalar • test) = scalar ^ 2 * form dim center alpha shift test := by
  rw [test_integral bounds, test_integral bounds]
  unfold PhysicalTrialQuadrature.integral
  rw [← integral_const_mul]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro p
  change pair dim center alpha shift (scalar • test.val) (scalar • test.val) p = _
  simp only [pair_fiber, CylinderTestJets.jet_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, sq, mul_assoc]

theorem upper_transfer [NeZero dim] (dim_ge : 2 ≤ dim) (tube : SignedTube dim center normal)
    (bounds : ChamberBounds dim center) (alpha shift : ℝ) (cap : IndexAtMost (form dim center alpha shift) count) :
    IndexAtMost (signedValue dim center alpha shift) count := by
  classical
  intro bad
  apply cap
  obtain ⟨coords, negative⟩ := DenseFaceTrial.map_of_plane _ bad
  let basis (i : Fin (count+1)) := coords (fun j => if i = j then 1 else 0)
  let raw := fun i => restrictHeight dim center (basis i)
  have expands (c : Fin (count+1) → ℝ) : coords c = ∑ i, c i • basis i := LinearMap.pi_apply_eq_sum_univ coords c
  have raw_eq (c : Fin (count+1) → ℝ) : restrictHeight dim center (coords c) = ∑ i, c i • raw i := by
    rw [expands, map_sum]; simp only [map_smul, raw]
  have diff (i p) (hp : p ∈ chamber) : DifferentiableAt ℝ (raw i) p := by
    obtain ⟨model, smooth, agrees⟩ := restriction_model tube (basis i)
    apply ((smooth.differentiable (by decide)) p).congr_of_eventuallyEq
    filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp] with q hq using agrees (chamber_subset_closed hq)
  choose seq major hi hb hc using fun i => exists_core dim_ge tube (basis i)
  let entry := fun i j n => PhysicalTrialQuadrature.integral (pair dim center alpha shift (seq i n).val (seq j n).val)
  let gram := fun i j => PhysicalTrialQuadrature.integral (pair dim center alpha shift (raw i) (raw j))
  have entries (i j) := approx_pair dim_ge bounds alpha shift (hi i) (hi j) (hb i) (hb j) (hc i) (hc j)
  let original := fun (c : Fin (count+1) → ℝ) => ∑ i, ∑ j, c i * c j * gram i j
  have original_eq (c : Fin (count+1) → ℝ) : signedValue dim center alpha shift (coords c) = calibration dim * original c := by
    rw [signed_integral dim_ge tube bounds, raw_eq, sum_pair raw c alpha shift diff (fun i j => (entries i j).2.1)]
  apply of_sequence (maps := fun n => synthesis (fun i => seq i n)) (original := original)
  · exact form_smul bounds alpha shift
  · intro c hnorm
    have hn := negative c (by rintro rfl; simp at hnorm)
    rw [original_eq] at hn
    exact neg_of_mul_neg_right hn (calibration_pos dim).le
  · intro idx mono coeff c _ conv
    have eval (n : ℕ) (v : Fin (count+1) → ℝ) : form dim center alpha shift (synthesis (fun i => seq i n) v) =
        ∑ i, ∑ j, v i * v j * entry i j n := by
      rw [test_integral bounds, synthesis_apply, Submodule.coe_sum]
      simp only [SetLike.val_smul]
      exact sum_pair _ _ _ _ (fun i p _ => ((PhysicalFaceCoordinates.test_regular (seq i n)).1.differentiable (by simp)) p)
        (fun i j => (entries i j).1 n)
    simp only [eval, original]
    apply tendsto_finsetSum _; intro i _
    apply tendsto_finsetSum _; intro j _
    exact ((((continuous_apply i).tendsto c).comp conv).mul (((continuous_apply j).tendsto c).comp conv)).mul
      (((entries i j).2.2).comp mono.tendsto_atTop)

theorem lower_transfer [NeZero dim] (dim_ge : 2 ≤ dim) (tube : SignedTube dim center normal)
    (bounds : ChamberBounds dim center) (alpha shift : ℝ) (plane : HasNegativePlane (form dim center alpha shift) count) :
    HasNegativePlane (signedValue dim center alpha shift) count := by
  classical
  have compare {v : SignedHeight dim center} {test : tests} (agrees : EqOn (restrictHeight dim center v) test.val chamber) :
      signedValue dim center alpha shift v = calibration dim * form dim center alpha shift test := by
    rw [signed_integral dim_ge tube bounds, test_integral bounds]
    congr 1
    apply integral_congr_ae
    filter_upwards [ae_interior] with p hp
    have germ : restrictHeight dim center v =ᶠ[𝓝 p] test.val := by
      filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp] with q hq using agrees hq
    simp only [pair_fiber, CylinderTestJets.jet_germ germ]
  obtain ⟨coords, negative⟩ := DenseFaceTrial.map_of_plane _ plane
  let basis (i : Fin count) := coords (fun j => if i = j then 1 else 0)
  choose lifts agrees using fun i => PhysicalSignedTestExtension.lift_test tube (basis i)
  refine DenseFaceTrial.plane_of_map _ ?_ (synthesis lifts) ?_
  · have hz := compare (v := 0) (test := 0) (fun _ _ => rfl)
    simpa [show form dim center alpha shift 0 = 0 by simpa using form_smul bounds alpha shift 0 (0 : tests)] using hz
  · intro c nonzero
    rw [compare (test := coords c) ?_]
    · exact mul_neg_of_pos_of_neg (calibration_pos dim) (negative c nonzero)
    intro p hp
    have expand : coords c = ∑ i, c i • basis i := LinearMap.pi_apply_eq_sum_univ coords c
    simp only [synthesis_apply, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, expand, Submodule.coe_sum, SetLike.val_smul]
    exact Finset.sum_congr rfl (fun i _ => congrArg (c i • ·) (agrees i hp))

end SignedCoreCounts

theorem cartan_physical_distance_signed_core_mass_counts : Cartan.Spec.cartan_physical_distance_signed_core_mass_counts := by
  intro dim center normal sizes tube bounds upper lower
  have dim_ge : 2 ≤ dim := by omega
  letI : NeZero dim := ⟨by omega⟩
  refine ⟨massForm dim_ge tube bounds, fun _ _ => rfl, mass_diagonal_nonneg dim_ge tube bounds,
    SignedCoreCounts.upper_transfer dim_ge tube bounds _ _ upper, ?_⟩
  have shifted : signedValue dim center (255 / 257) (-2) = fun v => gradientEnergy v - (255 / 257) * potentialEnergy v +
      2 * massForm dim_ge tube bounds v v := by
    funext v
    simp only [signedValue, neg_mul, sub_neg_eq_add, massForm_apply]
  rw [← shifted]
  exact SignedCoreCounts.lower_transfer dim_ge tube bounds _ _ lower

end Cartan.Proof
