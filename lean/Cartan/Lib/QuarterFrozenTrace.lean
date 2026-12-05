import Cartan.Defs

noncomputable section

namespace Cartan.QuarterFrozenTrace

def node (index : Fin 129) : ℝ := (1 - Real.cos (index.val * Real.pi / 128)) / 8

theorem node_mem_quarter (index : Fin 129) : node index ∈ Set.Icc (0 : ℝ) (1 / 4) := by
  unfold node
  constructor <;> linarith [Real.neg_one_le_cos (index.val * Real.pi / 128),
    Real.cos_le_one (index.val * Real.pi / 128)]

def numerator (moving : MovingData) (param : ℂ) : Field ℂ := fun radial angularSq =>
  (cofactorFields moving param radial angularSq).numerator

def divider (moving : MovingData) (target : ℝ) : Field ℝ := fun radial angularSq =>
  (cofactorFields moving target radial angularSq).divider

def quotient (moving : MovingData) (target : ℝ) (param : ℂ) : Field ℂ := fun radial angularSq =>
  numerator moving param radial angularSq / (divider moving target radial angularSq : ℂ)

def scalarCurve (moving : MovingData) (target radial angularSq : ℝ) (param : ℂ) : ℂ :=
  (Real.sqrt (radial * angularSq) : ℂ) * quotient moving target param radial angularSq

def gradientCurve (moving : MovingData) (target radial angularSq : ℝ) (param : ℂ) :
    EuclideanSpace ℂ (Fin 2) :=
  traceGrad (quotient moving target param) radial angularSq

end Cartan.QuarterFrozenTrace
