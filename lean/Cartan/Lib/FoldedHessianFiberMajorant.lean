import Cartan.Lib.FoldedContactBlockBudget

noncomputable section

namespace Cartan.FoldedHessianFiberMajorant

open FoldedContactBlockBudget

def tangentBound (value direction : ℝ) := value * (71/10 * slopeGate) + 131/100 * direction
def accelerationBound (value direction : ℝ) := value ^ 2 * (74 * slopeGate) + (2*value) * (71/10 * direction)
def mixedBound (value direction : ℝ) := value * heightGate * (74 * slopeGate) + value * (71/10 * slopeGate) +
  heightGate * (71/10 * direction)
def jerkBound (value direction : ℝ) := value^2 * heightGate * (1200 * slopeGate) + value^2 * (74 * slopeGate) +
  (2*value*heightGate) * (74 * direction)

def majorant (value dir : ℝ) :=
  let along := tangentBound heightGate slopeGate
  let vel := tangentBound value dir
  let acc := accelerationBound value dir
  let cross := mixedBound value dir
  let jerk := jerkBound value dir
  ((1200 * heightGate * value ^ 2 * (4/3) + 107 * value^2 * (2/3 * along)) +
    (2 * (107 * heightGate) * value * (2/3 * vel) + 2 * (102/10) * value * (2 * along * vel + 2/3 * cross)) +
    (102/10 * heightGate * (2 * vel * vel + 2/3 * acc) + 1001/1000 *
      (6 * along * vel * vel + 2 * cross * vel + 2 * vel * cross + (2 * along * acc + 2/3 * jerk))))

theorem majorant_le (value dir : ℝ) : majorant value dir ≤ (790 * heightGate + 350 * slopeGate) * (value ^ 2 + dir ^ 2) := by
  unfold majorant tangentBound accelerationBound mixedBound jerkBound heightGate slopeGate
  linarith only [sq_nonneg (value-dir),sq_nonneg value,sq_nonneg dir]

def Mag (val bound : ℝ) := |val| ≤ bound

theorem Mag.add {aa bb cc dd : ℝ} (ha : Mag aa cc) (hb : Mag bb dd) : Mag (aa+bb) (cc+dd) :=
  (abs_add_le ..).trans (add_le_add ha hb)

theorem Mag.mul {aa bb cc dd : ℝ} (ha : Mag aa cc) (hb : Mag bb dd) : Mag (aa*bb) (cc*dd) := by
  unfold Mag at *; rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

theorem Mag.sq {aa bb : ℝ} (ha : Mag aa bb) : Mag (aa^2) (bb^2) := by
  simpa only [pow_two] using ha.mul ha

theorem Mag.trans_le {aa bb cc : ℝ} (ha : Mag aa bb) (hb : bb ≤ cc) : Mag aa cc := ha.trans hb

end Cartan.FoldedHessianFiberMajorant
