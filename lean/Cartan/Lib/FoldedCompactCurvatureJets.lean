import Cartan.Lib.FoldedFrozenJetWindow

noncomputable section

namespace Cartan.FoldedCompactCurvatureJets

def curvature (param : ℝ) (sectionMap : Field (Vec 4)) (index : Fin 4) (site : Coords 3) : ℝ :=
  (measureSlice (Folded.sectionSlice sectionMap) param (site 0) (site 1)).curv index

def FirstJetBoundAt (field : Coords 3 → ℝ) (site : Coords 3) (bound : ℝ) : Prop :=
  DifferentiableAt ℝ field site ∧ |field site| ≤ bound ∧
    ∀ axis : Fin 3, |coordinateDeriv field site axis| ≤ bound

theorem FirstJetBoundAt.mono {field : Coords 3 → ℝ} {site : Coords 3} {small large : ℝ}
    (jet : FirstJetBoundAt field site small) (bound : small ≤ large) : FirstJetBoundAt field site large :=
  ⟨jet.1, jet.2.1.trans bound, fun axis => (jet.2.2 axis).trans bound⟩

end Cartan.FoldedCompactCurvatureJets
