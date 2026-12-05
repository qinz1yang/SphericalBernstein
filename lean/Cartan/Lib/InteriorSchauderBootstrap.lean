import Cartan.Lib.InteriorSchauderGain

noncomputable section

open Filter Metric Set
open scoped ContDiff Topology

namespace Cartan.DivergenceJets.Interior

variable {Index : Type} {dim : ℕ} {site : Index → Space dim} {exponent lower : ℝ}
  {principal : Index → Space dim → Space dim →L[ℝ] Space dim} {forcing : Index → Space dim → Space dim}
  {value : Index → Space dim → ℝ}

def derivedForcing (principal : Index → Space dim → Space dim →L[ℝ] Space dim)
    (forcing : Index → Space dim → Space dim) (value : Index → Space dim → ℝ) (index : Fin dim)
    (idx : Index) (pos : Space dim) : Space dim :=
  coordinate forcing index idx pos - coordinate principal index idx pos (gradient (value idx) pos)

theorem derivative_residual (index : Fin dim) {idx : Index} {pos : Space dim}
    (opReg : ContDiffAt ℝ ∞ (principal idx) pos) (rhsReg : ContDiffAt ℝ ∞ (forcing idx) pos)
    (valueReg : ContDiffAt ℝ ∞ (value idx) pos) :
    fderiv ℝ (residual (principal idx) (forcing idx) (value idx)) pos (axis index) =
      residual (principal idx) (derivedForcing principal forcing value index idx) (coordinate value index idx) pos := by
  have der := (((opReg.differentiableAt (by simp)).hasFDerivAt.clm_apply
    ((gradient_smoothAt valueReg).differentiableAt (by simp)).hasFDerivAt).sub (rhsReg.differentiableAt (by simp)).hasFDerivAt).fderiv
  have resEq : fderiv ℝ (residual (principal idx) (forcing idx) (value idx)) pos = _ := der
  rw [resEq]
  simp only [add_apply, sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    fderiv_gradient_apply (valueReg.of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)), residual, derivedForcing, coordinate]
  rw [show directionalSlope (value idx) (axis index) = coordinate value index idx by rfl]
  abel

theorem LinearEquation.differentiate (eq : LinearEquation site lower principal forcing value)
    (opReg : Near site (fun idx pos => ContDiffAt ℝ ∞ (principal idx) pos))
    (rhsReg : Near site (fun idx pos => ContDiffAt ℝ ∞ (forcing idx) pos))
    (valueReg : Near site (fun idx pos => ContDiffAt ℝ ∞ (value idx) pos)) (index : Fin dim) :
    LinearEquation site lower principal (derivedForcing principal forcing value index) (coordinate value index) := by
  have regular := opReg.and (rhsReg.and valueReg)
  have same := regular.mono fun idx pos regs => derivative_residual (principal := principal) (forcing := forcing)
    (value := value) index regs.1 regs.2.1 regs.2.2
  have all := ((eq.and regular).and same.germ).and eq.germ
  apply all.mono
  intro idx pos holds
  refine ⟨holds.1.1.1.1, ?_⟩
  let field := residual (principal idx) (forcing idx) (value idx)
  have fieldReg : ContDiffAt ℝ ∞ field pos := residual_regular holds.1.1.2.1 holds.1.1.2.2.1 holds.1.1.2.2.2
  have germ : (fun loc => fderiv ℝ field loc (axis index)) =ᶠ[𝓝 pos]
      residual (principal idx) (derivedForcing principal forcing value index idx) (coordinate value index idx) := holds.1.2
  have divZero : fieldDivergence field =ᶠ[𝓝 pos] (fun _ => 0) := holds.2.mono fun _ data => data.2
  rw [← fieldDivergence_congr germ, ← fderiv_fieldDivergence (fieldReg.of_le (by simp)), divZero.fderiv_eq]
  simp

theorem linear_gain (order : ℕ) (dimension : 1 ≤ dim) (expPos : 0 < exponent) (expLt : exponent < 1)
    (lowerPos : 0 < lower) (opReg : Jets site exponent order principal) (rhsReg : Jets site exponent order forcing)
    (valBound : Bounded site exponent value) (eq : LinearEquation site lower principal forcing value) :
    Jets site exponent (order + 1) value := by
  induction order generalizing forcing value with
  | zero => exact linear_first_gain dimension expPos expLt lowerPos opReg rhsReg valBound eq
  | succ order previous =>
    have lowerOrder := previous opReg.pred rhsReg.pred valBound eq
    refine ⟨valBound, fun index => ?_⟩
    apply previous opReg.pred (forcing := derivedForcing principal forcing value index)
    · exact (rhsReg.2 index).sub ((opReg.2 index).applyCLM lowerOrder.gradient)
    · exact (lowerOrder.2 index).base
    · exact eq.differentiate opReg.1.smooth rhsReg.1.smooth valBound.smooth index

end Cartan.DivergenceJets.Interior
