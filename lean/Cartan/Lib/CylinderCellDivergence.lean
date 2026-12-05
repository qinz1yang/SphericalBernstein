import Cartan.Lib.CylinderFluxInterpolation
import Cartan.Lib.CylinderSquareIntegration

noncomputable section

open Set

namespace Cartan.CylinderCellDivergence

open MovingWindowForms CylinderCellPullback CylinderFormAlgebra CylinderFluxInterpolation
open CylinderSquareIntegration CylinderChamberDensity

def physicalCell (moving : MovingData) (param upper shift : ℝ) (cell : Cell .cylinder)
    (test : Folded.chamberTests) := squareIntegral fun time angle => width upper *
  (stepZ * density moving param shift test (site upper cell time angle))

theorem local_balance {moving : MovingData} {param ref : ℝ} (hp : 0 ≤ param) (hr : 0 ≤ ref)
    (upper shift : ℝ) (hc : coefficientControl moving param shift) (flux : Flux)
    (cell : Cell .cylinder) (test : Folded.chamberTests) :
    cellBilinear (cylinderCellForm moving param ref upper shift flux true cell) cell.weight
      (cellHeight param ref upper cell test) (cellHeight param ref upper cell test) =
    physicalCell moving param upper shift cell test -
      (xBoundary param ref upper flux cell test + zBoundary param ref upper flux cell test) := by
  let height := cellHeight param ref upper cell test
  let first := cellDx param ref upper cell test
  let second := cellDz param ref upper cell test
  let radial := vx param ref upper flux cell
  let angular := vz ref upper flux cell
  let dr := vxt param ref upper flux cell
  let da := vzy ref upper flux cell
  let termX (time angle : ℝ) := dr time angle * height time angle ^ 2 +
    radial time angle * (2 * height time angle * first time angle)
  let termZ (time angle : ℝ) := da time angle * height time angle ^ 2 +
    angular time angle * (2 * height time angle * second time angle)
  let integrand (time angle : ℝ) := width upper * (stepZ * density moving param shift test (site upper cell time angle))
  have hh := cellHeight_cont hp hr upper cell test
  have cx : Continuous (Function.uncurry termX) :=
    ((vxt_cont param ref upper flux cell).mul (hh.pow 2)).add ((vx_cont param ref upper flux cell).mul
      ((continuous_const.mul hh).mul (cellDx_cont hp hr upper cell test)))
  have cz : Continuous (Function.uncurry termZ) :=
    ((vzy_cont hr upper flux cell).mul (hh.pow 2)).add ((vz_cont hr upper flux cell).mul
      ((continuous_const.mul hh).mul (cellDz_cont hp hr upper cell test)))
  have ci : Continuous (Function.uncurry integrand) := continuous_const.mul (continuous_const.mul
    ((density_continuous hp hc test).comp (site_continuous upper cell)))
  have dx (time angle : ℝ) : HasDerivAt (fun arg => radial arg angle * height arg angle ^ 2)
      (termX time angle) time := by
    have hd := (hasDerivAt_vx param ref upper flux cell time angle).mul
      ((hasDerivAt_heightX hp hr upper cell test time angle).pow 2)
    convert hd using 1 <;> first | rfl | simp only [termX, dr, height, radial, first,
      Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.pow_apply]
  have dz (time angle : ℝ) : HasDerivAt (fun arg => angular time arg * height time arg ^ 2)
      (termZ time angle) angle := by
    have hd := (hasDerivAt_vz ref upper flux cell time angle).mul
      ((hasDerivAt_heightZ param ref upper cell test time angle).pow 2)
    convert hd using 1 <;> first | rfl | simp only [termZ, da, height, angular, second,
      Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.pow_apply]
  have hdiv : squareIntegral (fun time angle => termX time angle + termZ time angle) =
      xBoundary param ref upper flux cell test + zBoundary param ref upper flux cell test :=
    square_derivatives (first := fun time angle => radial time angle * height time angle ^ 2)
      (second := fun time angle => angular time angle * height time angle ^ 2) cx cz dx dz
  change _ = squareIntegral integrand - _
  rw [← hdiv, ← square_sub (second := fun time angle => termX time angle + termZ time angle) ci (cx.add cz)]
  apply square_congr; intro time angle ha
  let vel : Coords 2 := fun axis => derivAxis axis height time angle
  let form := cylinderCellForm moving param ref upper shift flux true cell time angle
  change cell.weight time angle / 2 * (form.eval (vel + vel) (height time angle + height time angle) -
    form.eval vel (height time angle) - form.eval vel (height time angle)) = _
  rw [diagonal_polarization]
  have hv : vel = ![first time angle, second time angle] := by
    funext axis; fin_cases axis
    · exact (hasDerivAt_heightX hp hr upper cell test time angle).deriv
    · exact (hasDerivAt_heightZ param ref upper cell test time angle).deriv
  rw [hv]; unfold form
  rw [eq_adjusted_field, adjusted_eval _ _ _ _ _ (weight_ne cell ha time)]
  change cell.weight time angle * (cylinderCellForm moving param ref upper shift flux false cell time angle).eval
    ![first time angle, second time angle] (height time angle) - _ = _
  rw [original_eval hp hr moving upper shift flux cell test time angle ha]
  simp only [integrand, termX, termZ, dr, da, radial, angular, first, second,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem physical_sum {moving : MovingData} {param shift : ℝ} (hp : 0 ≤ param) (upper : ℝ)
    (hc : coefficientControl moving param shift) (test : Folded.chamberTests) :
    (∑ cell, physicalCell moving param upper shift cell test) =
      ∫ radial in start upper..(Real.log 16), sliceValue moving param shift test.val radial := by
  rw [cells_sum]
  have hgrid := partition_rectangle (density_continuous hp hc test) (start upper) (width upper) stepZ 256 56
  have hx : start upper + width upper * (256 : ℝ) = Real.log 16 := by unfold start width CylinderWindowFlux.radialWidth; ring
  have hz : stepZ * (56 : ℝ) = Real.pi / 6 := by unfold stepZ CylinderWindowFlux.angularWidth; ring
  simp only [Nat.cast_ofNat, hx, hz] at hgrid
  simp_rw [slice_eq]
  exact hgrid

end Cartan.CylinderCellDivergence
