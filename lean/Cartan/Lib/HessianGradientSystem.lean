import Cartan.Lib.HessianGradientExchange
import Cartan.Lib.HessianGradientForms

noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace Cartan.HessianGradientSystem

open Round HessianGradientForms HessianGradientExchange

variable {dim : ℕ} {domain : Set (Space dim)}

private def Balance (domain : Set (Space dim)) (left right : Space dim → ℝ) : Prop :=
  IntegrableOn left domain ∧ IntegrableOn right domain ∧ (∫ point in domain, left point) = ∫ point in domain, right point

private theorem balance_sum {Index : Type} [Fintype Index] {left right : Index → Space dim → ℝ}
    (each : ∀ idx, Balance domain (left idx) (right idx)) :
    Balance domain (fun point => ∑ idx, left idx point) (fun point => ∑ idx, right idx point) := by
  have leftInt := fun idx (_ : idx ∈ (Finset.univ : Finset Index)) => (each idx).1
  have rightInt := fun idx (_ : idx ∈ (Finset.univ : Finset Index)) => (each idx).2.1
  refine ⟨integrable_finsetSum _ leftInt, integrable_finsetSum _ rightInt, ?_⟩
  rw [integral_finsetSum _ leftInt, integral_finsetSum _ rightInt]
  exact Finset.sum_congr rfl fun idx _ => (each idx).2.2

private theorem balance_frozen (base : Square dim) {field test : Space dim → Space dim} (opened : IsOpen domain)
    (regular : ContDiffOn ℝ 1 field domain)
    (symmetric : ∀ point ∈ domain, ∀ row col, (fderiv ℝ field point (axis row)) col =
      (fderiv ℝ field point (axis col)) row) (testReg : ContDiff ℝ 1 test)
    (compact : HasCompactSupport test) (inside : tsupport test ⊆ domain) :
    Balance domain (fun point => frozen base (fderiv ℝ field point) (fderiv ℝ test point))
      (fun point => contraction base (fderiv ℝ field point) * diagonal (fderiv ℝ test point)) := by
  have pointwise (left right : Tensor dim) : contraction base left * diagonal right =
      ∑ component, ∑ row, ∑ col, base row col * (entry row col left * entry component component right) := by
    rw [contraction_apply, diagonal_apply, Finset.mul_sum]
    simp_rw [Finset.sum_mul, mul_assoc]
  simp_rw [frozen_apply, pointwise]
  apply balance_sum; intro component; apply balance_sum; intro row; apply balance_sum; intro col
  have leftInt := test_entry_integrable testReg compact inside
    (derivative_entry_continuousOn opened regular component col) component row
  have rightInt := test_entry_integrable testReg compact inside
    (derivative_entry_continuousOn opened regular row col) component component
  refine ⟨leftInt.const_mul (base row col), rightInt.const_mul (base row col), ?_⟩
  rw [integral_const_mul, integral_const_mul]
  exact congrArg (base row col * ·) (weak_exchange opened regular symmetric testReg compact inside component row col)

theorem weak_system (base : Square dim) {matrix : Space dim → Square dim} {source : Space dim → ℝ}
    {field : Space dim → Space dim} (opened : IsOpen domain) (regular : ContDiffOn ℝ 1 field domain)
    (symmetric : ∀ point ∈ domain, ∀ row col, (fderiv ℝ field point (axis row)) col =
      (fderiv ℝ field point (axis col)) row) (sourceCont : ContinuousOn source domain)
    (equation : ∀ point ∈ domain, contraction (matrix point) (fderiv ℝ field point) = source point)
    (test : Space dim → Space dim) (testReg : ContDiff ℝ 1 test) (compact : HasCompactSupport test)
    (inside : tsupport test ⊆ domain) :
    (∫ point in domain, systemForm base (matrix point) (fderiv ℝ field point) (fderiv ℝ test point)) =
      ∫ point in domain, source point * diagonal (fderiv ℝ test point) := by
  have balance := balance_frozen base opened regular symmetric testReg compact inside
  have sourceInt : IntegrableOn (fun point => source point * diagonal (fderiv ℝ test point)) domain := by
    simp_rw [diagonal_apply, Finset.mul_sum]
    exact integrable_finsetSum _ fun idx _ => test_entry_integrable testReg compact inside sourceCont idx idx
  calc
    _ = ∫ point in domain, (source point * diagonal (fderiv ℝ test point) +
        (frozen base (fderiv ℝ field point) (fderiv ℝ test point) -
          contraction base (fderiv ℝ field point) * diagonal (fderiv ℝ test point))) := by
      apply setIntegral_congr_fun opened.measurableSet; intro point member
      dsimp only; rw [systemForm_apply, equation point member]; ring
    _ = (∫ point in domain, source point * diagonal (fderiv ℝ test point)) +
        ∫ point in domain, (frozen base (fderiv ℝ field point) (fderiv ℝ test point) -
          contraction base (fderiv ℝ field point) * diagonal (fderiv ℝ test point)) :=
      integral_add sourceInt (balance.1.sub balance.2.1)
    _ = _ := by rw [integral_sub balance.1 balance.2.1, balance.2.2, sub_self, add_zero]

end Cartan.HessianGradientSystem
