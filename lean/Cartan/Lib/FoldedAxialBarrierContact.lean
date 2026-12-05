import Cartan.Lib.FoldedSharpStripEstimates

noncomputable section

namespace Cartan.FoldedAxialBarrierContact

def profile (radius : ℝ) : ℝ := 1 - 4 * radius ^ 2

def trial (amp : ℝ) : Field ℝ := fun logq _ => amp * profile (Real.exp logq)

def collar : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) (3 / 8) ×ˢ Set.Icc (0 : ℝ) (Real.pi / 6)

def regular (logq label : ℝ) : Prop :=
  Real.exp logq ≤ 3 / 8 ∧ label ∈ Set.Ioo (0 : ℝ) (Real.pi / 6)

def ExtendsHeight (height : Field ℝ) (value : ℝ × ℝ → ℝ) : Prop :=
  ContinuousOn value collar ∧ ∀ logq label, (Real.exp logq, label) ∈ collar →
    value (Real.exp logq, label) = height logq label

def Supports (value : ℝ × ℝ → ℝ) (amp : ℝ) (site : ℝ × ℝ) : Prop :=
  site.1 ∈ Set.Ico (0 : ℝ) (3 / 8) ∧ site.2 ∈ Set.Ioc (0 : ℝ) (Real.pi / 6) ∧
  value site = amp * profile site.1 ∧
  ∀ other ∈ collar, amp * (value other - amp * profile other.1) ≤ 0

end Cartan.FoldedAxialBarrierContact
