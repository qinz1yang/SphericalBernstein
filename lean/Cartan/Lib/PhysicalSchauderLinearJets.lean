import Cartan.Lib.PhysicalSchauderAtlas

noncomputable section

namespace Cartan.PhysicalSchauderLinearJets

abbrev heightCap : ℝ := 1 / 320000

def openJets (dim : ℕ) : Set (DivergenceJets.Jet dim) :=
  PhysicalSchauderAtlas.ball dim 3 ×ˢ
    (Set.Ioo (-(1 / 1024 : ℝ)) (1 / 1024) ×ˢ Set.univ)

def compactJets (dim : ℕ) (chartBound : ℝ) : Set (DivergenceJets.Jet dim) :=
  Metric.closedBall (0 : Vec dim) 2 ×ˢ
    (Set.Icc (-heightCap) heightCap ×ˢ Metric.closedBall (0 : Vec dim) chartBound)

def rankAt {dim amb : ℕ} (chart : Vec dim → Vec amb) (normal : Vec amb → Vec amb)
    (point : Vec dim) (height : ℝ) : Prop :=
  Function.Injective fun pair : Vec dim × ℝ =>
    fderiv ℝ (fun pos => Round.normalPoint (chart pos) (normal (chart pos)) height) point pair.1 +
      pair.2 • Round.normalDirection (chart point) (normal (chart point)) height

def forcing {dim : ℕ} (flux : DivergenceJets.Jet dim → Vec dim)
    (source : DivergenceJets.Jet dim → ℝ) (jet : DivergenceJets.Jet dim) : ℝ :=
  source jet - ∑ index : Fin dim,
    fderiv ℝ (fun arg => flux arg index) jet (EuclideanSpace.single index 1, jet.2.2 index, 0)

def contraction {dim : ℕ} (coeff : Vec dim →L[ℝ] Vec dim)
    (graph : Vec dim → ℝ) (point : Vec dim) : ℝ :=
  ∑ index : Fin dim, ∑ column : Fin dim,
    inner ℝ (EuclideanSpace.single index (1 : ℝ)) (coeff (EuclideanSpace.single column 1)) *
      iteratedFDeriv ℝ 2 graph point ![EuclideanSpace.single index 1, EuclideanSpace.single column 1]

end Cartan.PhysicalSchauderLinearJets
