import Cartan.Lib.BindingWeylGenerators
import Cartan.Lib.BindingWeylJetAlgebra

noncomputable section

open scoped ContDiff Topology

namespace Cartan.BindingWeylSignedJets

open BindingDiagonalTrace BindingWeylGenerators BindingWeylJetAlgebra

def sign (odd : Bool) : ℝ := if odd then -1 else 1

structure Scalar (odd : Bool) where
  val : Disk → ℝ
  smooth : ContDiff ℝ ∞ val
  symm : Invariant val
  neg : ∀ point, val (-point) = sign odd * val point

instance {odd : Bool} : CoeFun (Scalar odd) (fun _ => Disk → ℝ) := ⟨Scalar.val⟩

structure Factors {odd : Bool} (field : Scalar odd) where
  first : Scalar odd
  second : Scalar (!odd)
  deriv : ∀ point, HasFDerivAt field.val
    (first point • radialForm point + second point • cubicForm point) point

def factors {odd : Bool} (field : Scalar odd) : Factors field := by
  classical
  apply Classical.choice
  obtain ⟨first, second, hfirst, hsecond, hd⟩ := differential_factors field.smooth field.symm
  let coeff (tag : Bool) (func : Disk → ℝ) := fun arg => (func arg + sign tag * func (-arg)) / 2
  have average (tag : Bool) (func : Disk → ℝ) (sm : ContDiff ℝ ∞ func) (inv : Invariant func) :
      ∃ item : Scalar tag, item.val = coeff tag func := by
    refine ⟨⟨_, ?_, ?_, ?_⟩, rfl⟩
    · fun_prop
    · intro perm point; simp only [coeff, ← permute_neg, inv perm]
    · intro point; cases tag <;> simp [coeff, sign] <;> ring
  obtain ⟨rad, hrad⟩ := average odd first hfirst.1 hfirst.2
  obtain ⟨cub, hcub⟩ := average (!odd) second hsecond.1 hsecond.2
  refine ⟨⟨rad, cub, fun point => ?_⟩⟩
  have nd := (hd (-point)).comp point (-(ContinuousLinearMap.id ℝ Disk)).hasFDerivAt
  have dd := ((hd point).add (nd.const_mul (sign odd))).mul_const (2 : ℝ)⁻¹
  convert dd using 1
  · funext arg; change field arg = (field arg + sign odd * field (-arg)) * 2⁻¹
    rw [field.neg]; cases odd <;> simp [sign] <;> ring
  · ext dir
    change (rad.val point • radialForm point + cub.val point • cubicForm point) dir = _
    rw [hrad, hcub]; cases odd <;> simp [coeff, sign, radialForm, cubicForm, coord] <;> ring

def jet {odd : Bool} (field : Scalar odd) (point : Disk) : Jet :=
  let split := factors field
  ⟨field point, (split.first point, split.second point),
    ((factors split.first).first point, (factors split.first).second point),
    ((factors split.second).first point, (factors split.second).second point)⟩

def reflected (scale : ℝ) (item : Jet) : Jet :=
  ⟨scale * item.value, (scale * item.grad.1, -scale * item.grad.2),
    (scale * item.firstGrad.1, -scale * item.firstGrad.2),
    (-scale * item.secondGrad.1, scale * item.secondGrad.2)⟩

theorem jet_permute {odd : Bool} (field : Scalar odd) (perm : Equiv.Perm (Fin 3)) (point : Disk) :
    jet field (permute perm point) = jet field point := by
  have hs {tag : Bool} (item : Scalar tag) : item (permute perm point) = item point := item.symm _ _
  simp only [jet, hs]

theorem jet_neg {odd : Bool} (field : Scalar odd) (point : Disk) :
    jet field (-point) = reflected (sign odd) (jet field point) := by
  cases odd <;> simp [jet, reflected, Scalar.neg, sign]

end Cartan.BindingWeylSignedJets
