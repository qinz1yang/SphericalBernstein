import Cartan.Lib.PhysicalSignedCoreApproximation
import Cartan.Lib.PhysicalFaceCoordinates
import Cartan.Lib.NegativePlaneSequentialTransfer

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace Cartan.PhysicalSignedChamberGram

open PhysicalSignedTube PhysicalChamberForms PhysicalDistanceMassForms PhysicalTrialQuadrature
open PhysicalSignedMassPairing PhysicalSignedCoreApproximation PhysicalTrialEnergyComparison

abbrev Jets := CylinderTestJets.Jet
abbrev jet3 := CylinderTestJets.jet

variable {dim : ℕ} {center : PhysicalCenter} {normal : Vec (dim + 6) → Vec (dim + 6)}

def fiber (dim : ℕ) (center : PhysicalCenter) (alpha shift : ℝ) (p : ℝ × ℝ) : Jets →ₗ[ℝ] Jets →ₗ[ℝ] ℝ :=
  let geom := geometry dim center p.1 p.2
  let ev := fun a b : Jets => geom.density *
    ((![a 1, a 2] : Coords 2) ⬝ᵥ geom.metric⁻¹.mulVec ![b 1, b 2] - (alpha * geom.potential + shift) * a 0 * b 0)
  LinearMap.mk₂ ℝ ev (by intros; simp [ev, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring)
    (by intros; simp [ev, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring)
    (by intros; simp [ev, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring)
    (by intros; simp [ev, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring)

theorem pair_fiber (dim : ℕ) (center : PhysicalCenter) (alpha shift : ℝ) (f g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    pair dim center alpha shift f g p = fiber dim center alpha shift p (jet3 f p) (jet3 g p) := by
  have eq (h : ℝ × ℝ → ℝ) : jet h p = ![jet3 h p 1, jet3 h p 2] := by ext i; fin_cases i <;> rfl
  simp only [pair, eq]; rfl

private theorem fiber_limit (form : Jets →ₗ[ℝ] Jets →ₗ[ℝ] ℝ) {left right : ℕ → Jets} {a b : Jets}
    (first : Tendsto left atTop (𝓝 a)) (second : Tendsto right atTop (𝓝 b)) :
    Tendsto (fun n => form (left n) (right n)) atTop (𝓝 (form a b)) := by
  have cont : Continuous (fun point : Jets × Jets => form point.1 point.2) := form.toContinuousBilinearMap.continuous₂
  exact (cont.tendsto (a,b)).comp (first.prodMk_nhds second)

theorem approx_pair {left right : ℝ × ℝ → ℝ} (dim_ge : 2 ≤ dim) (bounds : ChamberBounds dim center)
    (alpha shift : ℝ) {seq₁ seq₂ : ℕ → tests} {maj₁ maj₂ : ℝ × ℝ → ℝ}
    (hi₁ : Integrable maj₁ rectangle) (hi₂ : Integrable maj₂ rectangle)
    (hb₁ : ∀ n p, p ∈ chamber → sourceEnergy dim (seq₁ n).val p ≤ maj₁ p)
    (hb₂ : ∀ n p, p ∈ chamber → sourceEnergy dim (seq₂ n).val p ≤ maj₂ p)
    (hc₁ : ∀ᵐ p ∂rectangle, Tendsto (fun n => jet3 (seq₁ n).val p) atTop (𝓝 (jet3 left p)))
    (hc₂ : ∀ᵐ p ∂rectangle, Tendsto (fun n => jet3 (seq₂ n).val p) atTop (𝓝 (jet3 right p))) :
    (∀ n, Integrable (pair dim center alpha shift (seq₁ n).val (seq₂ n).val) rectangle) ∧
      Integrable (pair dim center alpha shift left right) rectangle ∧
      Tendsto (fun n => integral (pair dim center alpha shift (seq₁ n).val (seq₂ n).val)) atTop
        (𝓝 (integral (pair dim center alpha shift left right))) := by
  obtain ⟨factor, hf, compare⟩ := pair_le_source dim_ge bounds alpha shift
  let major := fun p => factor * (maj₁ p + maj₂ p)
  let fs := fun n => pair dim center alpha shift (seq₁ n).val (seq₂ n).val
  have hi : Integrable major rectangle := (hi₁.add hi₂).const_mul factor
  have hm (n : ℕ) : AEStronglyMeasurable (fs n) rectangle := pair_measurable bounds _ _
    (PhysicalFaceCoordinates.test_regular _).1 (PhysicalFaceCoordinates.test_regular _).1
  have hb (n : ℕ) : ∀ᵐ p ∂rectangle, ‖fs n p‖ ≤ major p := by
    filter_upwards [ae_interior] with p hp
    exact (compare _ _ p hp).trans (mul_le_mul_of_nonneg_left (add_le_add (hb₁ n p hp) (hb₂ n p hp)) hf)
  have hc : ∀ᵐ p ∂rectangle, Tendsto (fun n => fs n p) atTop (𝓝 (pair dim center alpha shift left right p)) := by
    filter_upwards [hc₁, hc₂] with p hleft hright
    simp only [fs, pair_fiber]
    exact fiber_limit _ hleft hright
  refine ⟨fun n => hi.mono' (hm n) (hb n), hi.mono' (aestronglyMeasurable_of_tendsto_ae atTop hm hc) ?_,
    tendsto_integral_of_dominated_convergence major hm hi hb hc⟩
  filter_upwards [hc, ae_all_iff.mpr hb] with p conv bound
  exact le_of_tendsto conv.norm (Eventually.of_forall bound)

theorem signed_integrable [NeZero dim] (dim_ge : 2 ≤ dim) (tube : SignedTube dim center normal)
    (bounds : ChamberBounds dim center) (alpha shift : ℝ) (v w : SignedHeight dim center) :
    Integrable (pair dim center alpha shift (restrictHeight dim center v) (restrictHeight dim center w)) rectangle := by
  obtain ⟨_, _, hi, hb, hc⟩ := exists_core dim_ge tube v
  obtain ⟨_, _, hi', hb', hc'⟩ := exists_core dim_ge tube w
  exact (approx_pair dim_ge bounds alpha shift hi hi' hb hb' hc hc').2.1

def signedValue (dim : ℕ) (center : PhysicalCenter) (alpha shift : ℝ) (v : SignedHeight dim center) :=
  gradientEnergy v - alpha * potentialEnergy v - shift * massPair v v

theorem signed_integral [NeZero dim] (dim_ge : 2 ≤ dim) (tube : SignedTube dim center normal)
    (bounds : ChamberBounds dim center) (alpha shift : ℝ) (v : SignedHeight dim center) :
    signedValue dim center alpha shift v = calibration dim *
      integral (pair dim center alpha shift (restrictHeight dim center v) (restrictHeight dim center v)) := by
  let raw := restrictHeight dim center v
  let kin := fun p : ℝ × ℝ => (geometry dim center p.1 p.2).density *
    quadratic (geometry dim center p.1 p.2).metric⁻¹ (jet raw p)
  let pot := fun p : ℝ × ℝ => (geometry dim center p.1 p.2).density * ((geometry dim center p.1 p.2).potential * raw p ^ 2)
  let mass := massIntegrand v v
  have eq (a b : ℝ) : pair dim center a b raw raw = fun p => kin p - a * pot p - b * mass p := by
    funext p; dsimp only [kin, pot, mass, massIntegrand, pair, quadratic, raw]; ring
  have hk := signed_integrable dim_ge tube bounds 0 0 v v
  change Integrable (pair dim center 0 0 raw raw) rectangle at hk
  simp only [eq, zero_mul, sub_zero] at hk
  have hk' := signed_integrable dim_ge tube bounds 1 0 v v
  change Integrable (pair dim center 1 0 raw raw) rectangle at hk'
  simp only [eq, one_mul, zero_mul, sub_zero] at hk'
  have hp : Integrable pot rectangle := by
    have diff := hk.sub hk'
    change Integrable (fun p => kin p - (kin p - pot p)) rectangle at diff
    simpa only [sub_sub_cancel] using diff
  have hm := mass_integrable dim_ge tube bounds v v
  change Integrable mass rectangle at hm
  have kinetic : gradientEnergy v = calibration dim * integral kin := congrArg (calibration dim * ·) (integral_eq hk).symm
  have potential : potentialEnergy v = calibration dim * integral pot := congrArg (calibration dim * ·) (integral_eq hp).symm
  change gradientEnergy v - alpha * potentialEnergy v - shift * massPair v v = calibration dim * integral (pair dim center alpha shift raw raw)
  rw [kinetic, potential, mass_integral dim_ge tube bounds, eq]
  change _ = _ * ∫ p, kin p - alpha * pot p - shift * mass p ∂rectangle
  have hd : Integrable (fun p => kin p - alpha * pot p) rectangle := hk.sub (hp.const_mul alpha)
  rw [integral_sub hd (hm.const_mul shift), integral_sub hk (hp.const_mul alpha),
    integral_const_mul, integral_const_mul]
  dsimp [PhysicalTrialQuadrature.integral, mass]; ring

theorem test_chamber (dim : ℕ) (center : PhysicalCenter) (alpha shift : ℝ) (test : tests) :
    form dim center alpha shift test = chamberIntegral (fun x z => pair dim center alpha shift test.val test.val (x,z)) := by
  simp only [form, pair, quadratic, sq, mul_assoc]; rfl

theorem test_integrable (bounds : ChamberBounds dim center) (alpha shift : ℝ) (test : tests) :
    Integrable (pair dim center alpha shift test.val test.val) rectangle := by
  rw [rectangle_eq]
  have hc := PhysicalFaceCoordinates.density_continuous bounds alpha shift test
  have hi := hc.continuousOn.integrableOn_compact (μ := volume) (isCompact_Icc.prod isCompact_Icc : IsCompact closedChamber)
  apply (hi.mono_set chamber_subset_closed).congr_fun _ chamber_measurable
  intro p _
  dsimp only [PhysicalFaceCoordinates.density, pair, quadratic]
  change _ * (_ - _ * test.val p ^ 2) = _ * (_ - _ * test.val p * test.val p)
  rw [sq, mul_assoc]; rfl

theorem test_integral (bounds : ChamberBounds dim center) (alpha shift : ℝ) (test : tests) :
    form dim center alpha shift test = integral (pair dim center alpha shift test.val test.val) :=
  (test_chamber ..).trans (integral_eq (test_integrable bounds alpha shift test)).symm

theorem sum_pair {size : ℕ} (basis : Fin size → ℝ × ℝ → ℝ) (coeff : Fin size → ℝ) (alpha shift : ℝ)
    (diff : ∀ i p, p ∈ chamber → DifferentiableAt ℝ (basis i) p)
    (hi : ∀ i j, Integrable (pair dim center alpha shift (basis i) (basis j)) rectangle) :
    integral (pair dim center alpha shift (∑ i, coeff i • basis i) (∑ i, coeff i • basis i)) =
      ∑ i, ∑ j, coeff i * coeff j * integral (pair dim center alpha shift (basis i) (basis j)) := by
  let entry := fun i j => pair dim center alpha shift (basis i) (basis j)
  have hsum (p : ℝ × ℝ) (hp : p ∈ chamber) : pair dim center alpha shift (∑ i, coeff i • basis i) (∑ i, coeff i • basis i) p =
      ∑ i, ∑ j, coeff i * coeff j * entry i j p := by
    simp only [entry, pair_fiber, CylinderTestJets.jet_sum basis coeff (fun i => diff i p hp), map_sum,
      map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact mul_left_comm ..
  have hij (i j) := (hi i j).const_mul (coeff i * coeff j)
  unfold PhysicalTrialQuadrature.integral
  rw [integral_congr_ae (ae_interior.mono hsum)]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hij i j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hij i j)]
  simp only [integral_const_mul, entry]

end Cartan.PhysicalSignedChamberGram
