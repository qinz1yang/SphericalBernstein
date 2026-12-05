import Cartan.Lib.PhysicalChamberCoreDensity
import Cartan.Lib.NegativePlaneSequentialTransfer

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology Matrix

namespace Cartan.PhysicalChamberGramTransfer

open PhysicalChamberForms PhysicalTrialQuadrature PhysicalChamberCoreDensity NegativePlaneSequentialTransfer

private abbrev Data := Coords 2 × ℝ

private def dataAt (field : ℝ × ℝ → ℝ) (point : ℝ × ℝ) : Data := (jet field point, field point)

private def pairing (geom : PhysicalGeometry) (alpha shift : ℝ) : LinearMap.BilinForm ℝ Data where
  toFun left := {
    toFun := fun right => geom.density *
      (left.1 ⬝ᵥ geom.metric⁻¹.mulVec right.1 - (alpha * geom.potential + shift) * left.2 * right.2)
    map_add' := by intro first second; change _ * (_ ⬝ᵥ (_ *ᵥ (first.1 + second.1)) - _ * (first.2 + second.2)) = _
                   simp only [Matrix.mulVec_add, dotProduct_add]; ring
    map_smul' := by intro scale right; change _ * (_ ⬝ᵥ (_ *ᵥ (scale • right.1)) - _ * (scale * right.2)) = scale * _
                    simp only [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]; ring }
  map_add' := by intro first second; apply LinearMap.ext; intro right
                 change _ * ((first.1 + second.1) ⬝ᵥ _ - _ * (first.2 + second.2) * _) = _
                 simp only [add_dotProduct, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]; ring
  map_smul' := by intro scale left; apply LinearMap.ext; intro right
                  change _ * ((scale • left.1) ⬝ᵥ _ - _ * (scale * left.2) * _) = scale * _
                  simp only [smul_dotProduct, smul_eq_mul, LinearMap.coe_mk, AddHom.coe_mk]; ring

private theorem data_sum {size : ℕ} (family : Fin size → ℝ × ℝ → ℝ) (coeff : Fin size → ℝ)
    (point : ℝ × ℝ) (diff : ∀ slot, DifferentiableAt ℝ (family slot) point) :
    dataAt (∑ slot, coeff slot • family slot) point = ∑ slot, coeff slot • dataAt (family slot) point := by
  have hd := HasFDerivAt.sum (u := Finset.univ) (fun slot _ => (diff slot).hasFDerivAt.const_smul (coeff slot))
  apply Prod.ext
  · ext axis
    change jet _ point axis = _
    rw [jet_eq hd.differentiableAt, hd.fderiv]
    simp [dataAt, Prod.fst_sum, Finset.sum_apply, jet_eq (diff _)]
  · simp [dataAt, Prod.snd_sum, Finset.sum_apply]

theorem gram_expansion {dim size : ℕ} {center : PhysicalCenter} {alpha shift : ℝ}
    (family : Fin size → ℝ × ℝ → ℝ) (coeff : Fin size → ℝ)
    (diff : ∀ point ∈ chamber, ∀ slot, DifferentiableAt ℝ (family slot) point)
    (entries : ∀ first second, Integrable (pair dim center alpha shift (family first) (family second)) rectangle) :
    let combined := ∑ slot, coeff slot • family slot
    let value := pair dim center alpha shift combined combined
    Integrable value rectangle ∧ integral value = ∑ first, ∑ second, coeff first * coeff second *
      integral (pair dim center alpha shift (family first) (family second)) := by
  intro combined value
  let entry := fun first second => pair dim center alpha shift (family first) (family second)
  let summand := fun first second point => (coeff first * coeff second) * entry first second point
  have intSummand (first second : Fin size) : Integrable (summand first second) rectangle :=
    (entries first second).const_mul _
  have equal : value =ᵐ[rectangle] fun point => ∑ first, ∑ second, summand first second point := by
    filter_upwards [ae_interior] with point member
    let form := pairing (geometry dim center point.1 point.2) alpha shift
    change form (dataAt combined point) (dataAt combined point) = ∑ first, ∑ second,
      coeff first * coeff second * form (dataAt (family first) point) (dataAt (family second) point)
    rw [show dataAt combined point = _ from data_sum family coeff point (diff point member)]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun first _ => Finset.sum_congr rfl fun second _ => by ring
  have intInner (first : Fin size) := integrable_finsetSum Finset.univ fun second _ => intSummand first second
  refine ⟨(integrable_finsetSum Finset.univ fun first _ => intInner first).congr equal.symm, ?_⟩
  unfold PhysicalTrialQuadrature.integral
  rw [integral_congr_ae equal, integral_finsetSum _ fun first _ => intInner first]
  apply Finset.sum_congr rfl
  intro first _
  rw [integral_finsetSum _ fun second _ => intSummand first second]
  simp only [summand, integral_const_mul, entry]

theorem form_diagonal {dim : ℕ} {center : PhysicalCenter} (alpha shift : ℝ) (test : tests) :
    form dim center alpha shift test = chamberIntegral (fun beta label =>
      pair dim center alpha shift test.val test.val (beta,label)) := by
  apply congrArg chamberIntegral
  funext beta label
  simp only [pair, quadratic, sq, mul_assoc]
  rfl

theorem form_smul (dim : ℕ) (center : PhysicalCenter) (alpha shift scale : ℝ) (test : tests) :
    form dim center alpha shift (scale • test) = scale ^ 2 * form dim center alpha shift test := by
  have hj (point : ℝ × ℝ) : jet (scale • test.val) point = scale • jet test.val point := by
    ext axis
    simp only [jet, derivAxis, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> rw [deriv_const_mul_field]
  rw [form_diagonal, form_diagonal]
  have scaled (beta label : ℝ) : pair dim center alpha shift (scale • test).val (scale • test).val (beta,label) =
      scale ^ 2 * pair dim center alpha shift test.val test.val (beta,label) := by
    simp only [pair, hj, SetLike.val_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, Pi.smul_apply,
      smul_eq_mul]
    ring
  simp only [scaled, chamberIntegral, intervalIntegral.integral_const_mul]

theorem plane_of_negative_gram {dim size : ℕ} (dim_ge : 2 ≤ dim) {center : PhysicalCenter}
    (bounds : ChamberBounds dim center) (alpha shift : ℝ) (family : Fin size → ℝ × ℝ → ℝ)
    (approx : ∀ slot, Approximation dim (family slot))
    (negative : ∀ coeff : Fin size → ℝ, ‖coeff‖ = 1 → ∑ first, ∑ second,
      coeff first * coeff second * integral (pair dim center alpha shift (family first) (family second)) < 0) :
    Spectral.HasNegativePlane (form dim center alpha shift) size := by
  let testsAt := fun index slot => (approx slot).testsAt index
  let matrixAt := fun index first second => integral (pair dim center alpha shift
    (testsAt index first).val (testsAt index second).val)
  have entries (first second : Fin size) := mixed_convergence dim_ge bounds alpha shift (approx first) (approx second)
  have identity (index : ℕ) (coeff : Fin size → ℝ) :
      form dim center alpha shift (synthesis (testsAt index) coeff) = ∑ first, ∑ second,
        coeff first * coeff second * matrixAt index first second := by
    have expand := gram_expansion (fun slot => (testsAt index slot).val) coeff
      (fun point _ slot => (approx slot).smooth index |>.differentiable (by decide) point)
      (fun first second => (entries first second).1 index)
    rw [form_diagonal, synthesis_apply, Submodule.coe_sum]
    simp_rw [SetLike.val_smul]
    exact (integral_eq expand.1).symm.trans expand.2
  apply of_sequence (form_smul dim center alpha shift) (fun index => synthesis (testsAt index)) _ negative
  intro idx strict coords coeff _ limit
  simp_rw [identity]
  apply tendsto_finsetSum
  intro first _
  apply tendsto_finsetSum
  intro second _
  exact (((tendsto_pi_nhds.mp limit first).mul (tendsto_pi_nhds.mp limit second))).mul
    ((entries first second).2.2.comp strict.tendsto_atTop)

end Cartan.PhysicalChamberGramTransfer
