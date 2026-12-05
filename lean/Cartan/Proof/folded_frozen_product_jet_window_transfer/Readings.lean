import Cartan.Lib.FoldedFrozenJetWindow

noncomputable section

namespace Cartan.FrozenProductJetTransfer

open FoldedFrozenJetWindow SharpContinuation BindingMeridianBlockAlgebra

abbrev Jet := ℝ × Coords 3
abbrev Input := Jet × Jet × (Fin 3 → Fin 3 → ℝ)

def jet (field : Coords 3 → ℝ) (site : Coords 3) : Jet :=
  (field site, coordinateDeriv field site)

def inputs (dim : ℕ) (sectionMap : Field (Vec 4)) (site : Coords 3) : Input :=
  (jet (numerator dim sectionMap) site, jet (reciprocalRatio (parameter dim) sectionMap) site,
    activeCometric (parameter dim) sectionMap site)

def productCovector (input : Input) : Coords 3 := fun axis =>
  input.1.2 axis * input.2.1.1 + input.1.1 * input.2.1.2 axis

def evaluate (input : Input) : ℝ × ℝ :=
  (|input.1.1 * input.2.1.1|, Real.sqrt (quadratic input.2.2 (productCovector input)))

theorem continuous_evaluate : Continuous evaluate := by
  unfold evaluate quadratic Matrix.mulVec dotProduct productCovector
  fun_prop

private def firstThree (pos : Coords 6) : Coords 3 := fun axis => pos (axis.castAdd 3)

private theorem extend_head (site : Coords 3) (axis : Fin 3) :
    extend site (axis.castAdd 3) = site axis := by
  fin_cases axis <;> rfl

private theorem extend_tail (site : Coords 3) (axis : Fin 3) :
    extend site (axis.addNat 3) = 0 := by
  fin_cases axis <;> rfl

private theorem deriv_lift (field : Coords 3 → ℝ) (site : Coords 3) :
    coordinateDeriv (fun pos => field (firstThree pos)) (extend site) =
      extend (coordinateDeriv field site) := by
  have headUpdate (axis : Fin 3) (arg : ℝ) :
      firstThree (Function.update (extend site) (axis.castAdd 3) arg) =
        Function.update site axis arg := by
    funext index
    by_cases same : index = axis
    · subst index
      simp [firstThree]
    · have distinct : index.castAdd 3 ≠ axis.castAdd 3 := fun eqn =>
        same (Fin.ext (congrArg (fun coord : Fin 6 => coord.val) eqn))
      simp only [firstThree, Function.update_of_ne distinct, Function.update_of_ne same, extend_head]
  have tailUpdate (axis : Fin 3) (arg : ℝ) :
      firstThree (Function.update (extend site) (axis.addNat 3) arg) = site := by
    funext index
    have distinct : index.castAdd 3 ≠ axis.addNat 3 := by
      intro eqn
      have values := congrArg Fin.val eqn
      simp at values
      omega
    simp only [firstThree, Function.update_of_ne distinct, extend_head]
  funext axis
  refine Fin.addCases (m := 3) (n := 3) (fun index => ?_) (fun index => ?_) axis
  · simp only [coordinateDeriv, headUpdate, extend_head]
  · simp [coordinateDeriv, tailUpdate, extend_tail]

private theorem coordinate_mul {left right : Coords 3 → ℝ} {site : Coords 3}
    (leftDiff : DifferentiableAt ℝ left site) (rightDiff : DifferentiableAt ℝ right site) :
    coordinateDeriv (fun pos => left pos * right pos) site = fun axis =>
      coordinateDeriv left site axis * right site + left site * coordinateDeriv right site axis := by
  funext axis
  have along (field : Coords 3 → ℝ) (reg : DifferentiableAt ℝ field site) :
      DifferentiableAt ℝ (fun arg => field (Function.update site axis arg)) (site axis) := by
    have atUpdate : DifferentiableAt ℝ field (Function.update site axis (site axis)) := by
      simpa only [Function.update_eq_self] using reg
    exact atUpdate.comp (site axis) (hasDerivAt_update site axis (site axis)).differentiableAt
  simpa only [coordinateDeriv, Function.update_eq_self] using
    deriv_fun_mul (along left leftDiff) (along right rightDiff)

private theorem restrict_quadratic (matrix : SqMat 6) (vec : Coords 3) :
    quadratic matrix (extend vec) =
      quadratic (fun row col : Fin 3 => matrix (row.castAdd 3) (col.castAdd 3)) vec := by
  simp [quadratic, Matrix.mulVec, dotProduct, extend, Fin.sum_univ_succ]

theorem readings_eq (dim : ℕ) (sectionMap : Field (Vec 4)) (site : Coords 3)
    (numDiff : DifferentiableAt ℝ (numerator dim sectionMap) site)
    (recDiff : DifferentiableAt ℝ (reciprocalRatio (parameter dim) sectionMap) site) :
    readings dim sectionMap site = evaluate (inputs dim sectionMap site) := by
  have forceEq (pos : Coords 6) :
      FoldedSlabPrescribedForce.frozenForce dim sectionMap (pos 0) (pos 1) (pos 2) =
        numerator dim sectionMap (firstThree pos) *
          reciprocalRatio (parameter dim) sectionMap (firstThree pos) := by
    simp only [FoldedSlabPrescribedForce.frozenForce, numerator, reciprocalRatio, div_eq_mul_inv]
    rfl
  have covEq : coordinateDeriv (fun pos : Coords 6 =>
      FoldedSlabPrescribedForce.frozenForce dim sectionMap (pos 0) (pos 1) (pos 2)) (extend site) =
      extend (productCovector (inputs dim sectionMap site)) := by
    simp_rw [forceEq]
    exact (deriv_lift (fun pos => numerator dim sectionMap pos *
      reciprocalRatio (parameter dim) sectionMap pos) site).trans
        (congrArg extend (coordinate_mul numDiff recDiff))
  apply Prod.ext
  · change abs (_ / _) = abs (_ * _⁻¹)
    rw [div_eq_mul_inv]
    rfl
  · change Real.sqrt (quadratic _ (coordinateDeriv _ _)) =
      Real.sqrt (quadratic _ (productCovector (inputs dim sectionMap site)))
    rw [covEq, restrict_quadratic]
    rfl

end Cartan.FrozenProductJetTransfer
