import Cartan.Lib.BindingCayleyColumns
import Cartan.Lib.FoldedFrozenJetWindow
import Cartan.Lib.FoldedSharpDistanceCharts
import Cartan.Lib.FoldedSixJetRowChart

noncomputable section

open Filter Matrix Topology
open scoped Matrix.Norms.Frobenius

namespace Cartan.FoldedCayleyMatrixScalarChart

open BindingCayleyColumns FoldedSixJetRowChart

abbrev MetricField := Coords 6 → SqMat 6

abbrev MetricC2At {Space : Type*} [NormedAddCommGroup Space] [NormedSpace ℝ Space]
    (field : Space → SqMat 6) (point : Space) : Prop := ContDiffAt ℝ 2 field point

def sourceChart (coord : Coords 6) : Coords 6 :=
  let rotation := cayley (skewOf coord)
  let diagonal := diagonalOf !₂[Real.cos (coord 1), Real.sin (coord 1), 0]
  let sample := observe (rotation * diagonal * rotationᵀ, 0)
  ![coord 0, sample 1, coord 2, sample 2, sample 3, sample 4]

def pullMetric (metric : MetricField) (chart : Coords 6 → Coords 6) : MetricField := fun coord =>
  let jacobian : SqMat 6 := Matrix.of fun row col => coordinateDeriv chart coord col row
  jacobianᵀ * metric (chart coord) * jacobian

def closedSample (site : Coords 3) : Prop :=
  site 1 ∈ Set.Icc (0 : ℝ) (Real.pi / 6) ∧ |site 2| ≤ 1 / 2 ^ 22

abbrev atSample (site : Coords 3) := BindingMeridianBlockAlgebra.extend site

abbrev sectionMetric (param : ℝ) (sectionMap : Field (Vec 4)) : MetricField :=
  tubeMetric (Folded.sectionSlice sectionMap) param

structure MetricModel (moving : MovingData) (param : ℝ) (site : Coords 3)
    (family : Parameter → MetricField) : Prop where
  joint : MetricC2At (Function.uncurry family) (0, sourceChart (atSample site))
  positive : (family 0 (sourceChart (atSample site))).PosDef
  represents : ∀ᶠ arg : Parameter × Coords 3 in 𝓝 (0, site),
    FoldedCenterPreparation.SectionBuffer (sectionAt moving param arg.1) →
    FoldedFrozenJetWindow.Regular arg.2 →
    let coord := atSample arg.2
    let metric := family arg.1
    MetricC2At metric (sourceChart coord) ∧
      (∀ᶠ point in 𝓝 (sourceChart coord), (metric point).PosDef) ∧
      sectionMetric param (sectionAt moving param arg.1) =ᶠ[𝓝 coord] pullMetric metric sourceChart

def LocalReading (moving : MovingData) (param : ℝ)
    (quantity : Field (Vec 4) → Coords 3 → ℝ) (site : Coords 3) : Prop :=
  ∃ reading : Parameter × Coords 3 → ℝ, ContinuousAt reading (0, site) ∧
    ∀ᶠ arg : Parameter × Coords 3 in 𝓝 (0, site),
      FoldedCenterPreparation.SectionBuffer (sectionAt moving param arg.1) →
      FoldedFrozenJetWindow.Regular arg.2 → reading arg = quantity (sectionAt moving param arg.1) arg.2

end Cartan.FoldedCayleyMatrixScalarChart
