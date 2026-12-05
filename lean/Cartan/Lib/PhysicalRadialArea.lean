import Cartan.Lib.PhysicalDistanceMassForms

noncomputable section

namespace Cartan.PhysicalRadialArea

open PhysicalDistanceMassForms

def fiberMean {size : ℕ} (curv : Fin size → ℝ) (base left right : Jet size) : ℝ :=
  ∫ scale in (0 : ℝ)..1,
    iteratedFDeriv ℝ 2 (areaRatio curv) (scale • base) ![left, right]

def meanField {dim : ℕ} {center : PhysicalCenter} (model : FiberModel dim)
    (height left right : SignedHeight dim center) : Field ℝ := fun beta label =>
  let jet := fun test : SignedHeight dim center => model.jet center test.val beta label
  fiberMean (model.curv beta label) (jet height) (jet left) (jet right)

def meanPair {dim : ℕ} {center : PhysicalCenter} (model : FiberModel dim)
    (height left right : SignedHeight dim center) : ℝ :=
  weightedIntegral dim center (meanField model height left right)

def ChamberIntegrable (dim : ℕ) (center : PhysicalCenter) (field : Field ℝ) : Prop :=
  MeasureTheory.IntegrableOn (fun pair : ℝ × ℝ =>
    (PhysicalChamberForms.geometry dim center pair.1 pair.2).density * field pair.1 pair.2)
    PhysicalChamberForms.chamber

end Cartan.PhysicalRadialArea
