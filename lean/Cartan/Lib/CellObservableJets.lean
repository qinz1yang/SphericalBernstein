import Cartan.Lib.SmoothCylinderCellCalculus
import Cartan.Lib.CellSchurMoments

noncomputable section

open Matrix

namespace Cartan.CellObservableJets

open BoundedCellAverages CellSchurMoments SmoothCylinderCellCalculus

def pointEval (point : ℝ × ℝ) : Observable →+* ℝ where
  toFun field := field.val point
  map_zero' := rfl
  map_one' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem eval_apply (point : ℝ × ℝ) (field : Observable) : pointEval point field = field.val point := rfl

def principal {field : Field Form} (regular : regularCoefficients field) (row col : Fin 2) : Observable :=
  ⟨fun point => (field point.1 point.2).principal row col, (regular.1 row col).1,
    (regular.1 row col).2.imp fun _ hb point => hb point.1 point.2⟩

def drift {field : Field Form} (regular : regularCoefficients field) (axis : Fin 2) : Observable :=
  ⟨fun point => (field point.1 point.2).linear axis, (regular.2.1 axis).1,
    (regular.2.1 axis).2.imp fun _ hb point => hb point.1 point.2⟩

def potential {field : Field Form} (regular : regularCoefficients field) : Observable :=
  ⟨fun point => (field point.1 point.2).potential, regular.2.2.1,
    regular.2.2.2.imp fun _ hb point => hb point.1 point.2⟩

def heightObs {height : Field ℝ} (smooth : ContDiff ℝ 1 height.uncurry) : Observable :=
  ofContinuous height.uncurry smooth.continuous

def grad {height : Field ℝ} (smooth : ContDiff ℝ 1 height.uncurry) (axis : Fin 2) : Observable :=
  ofContinuous (derivAxis axis height).uncurry (partial_cont smooth axis)

def energy {field : Field Form} (regular : regularCoefficients field) {height : Field ℝ}
    (smooth : ContDiff ℝ 1 height.uncurry) : Observable :=
  grad smooth ⬝ᵥ (Matrix.of (principal regular) *ᵥ grad smooth)

theorem energy_at {field : Field Form} (regular : regularCoefficients field) {height : Field ℝ}
    (smooth : ContDiff ℝ 1 height.uncurry) (point : ℝ × ℝ) :
    (energy regular smooth).val point = quadratic (field point.1 point.2).principal (cellGradient height point.1 point.2) := by
  rw [← eval_apply point (energy regular smooth)]
  simp only [energy, quadratic, dotProduct, Matrix.mulVec, map_sum, map_mul]
  rfl

theorem mean_energy (cell : Cell .cylinder) {field : Field Form} (regular : regularCoefficients field)
    {height : Field ℝ} (smooth : ContDiff ℝ 1 height.uncurry) :
    mean cell (energy regular smooth) = gradientEnergy cell field height := by
  simp only [mean_eq, energy_at, gradientEnergy]

end Cartan.CellObservableJets
