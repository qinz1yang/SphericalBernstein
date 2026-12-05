import Cartan.Lib.PhysicalSchauderVariation

noncomputable section

namespace Cartan.PatchRayGram

def ray {dim amb : ℕ} (chart normalTrace : Vec dim → Vec amb)
    (point : Vec dim × ℝ) : Vec amb :=
  Round.normalPoint (chart point.1) (normalTrace point.1) point.2

def rayDomain {dim : ℕ} (domain : Set (Vec dim)) : Set (Vec dim × ℝ) :=
  {point | point.1 ∈ domain ∧ |point.2| < 1 / 1024}

def gramDet {dim amb : ℕ} (chart : Vec dim → Vec amb) (normal : Vec amb → Vec amb)
    (jet : DivergenceJets.Jet dim) : ℝ :=
  let height := jet.2.1
  let velocity := Round.normalDirection (chart jet.1) (normal (chart jet.1)) height
  let horizontal := fderiv ℝ (fun point => Round.normalPoint (chart point) (normal (chart point)) height) jet.1
  let tangent := fun index : Fin dim => horizontal (EuclideanSpace.single index 1) + jet.2.2 index • velocity
  (Matrix.gram ℝ tangent).det

end Cartan.PatchRayGram
