import Cartan.Lib.CylinderChamberDensity
import Cartan.Lib.CylinderMassTransport
import Cartan.Lib.CylinderFormAlgebra
import Cartan.Lib.CylinderWindowFlux

noncomputable section

open Set

namespace Cartan.CylinderCellPullback

open MovingWindowForms CylinderMassTransport CylinderChamberDensity CylinderFormAlgebra

def start (upper : ℝ) := Real.log (leftCut upper)
abbrev width := CylinderWindowFlux.radialWidth
abbrev stepZ := CylinderWindowFlux.angularWidth
def gridX (upper : ℝ) (row : ℕ) (time : ℝ) := start upper + width upper * (row + time)
def gridZ (col : ℕ) (angle : ℝ) := stepZ * (col + angle)
def site (upper : ℝ) (cell : Cell .cylinder) (time angle : ℝ) : ℝ × ℝ :=
  (gridX upper cell.row time, gridZ cell.col angle)

def lift (param ref : ℝ) (test : Folded.chamberTests) (point : ℝ × ℝ) :=
  scale param ref point.1 * test.val point

def cellDx (param ref upper : ℝ) (cell : Cell .cylinder) (test : Folded.chamberTests) (time angle : ℝ) :=
  let point := site upper cell time angle
  (scale param ref point.1 * transport param ref point.1 * test.val point +
    scale param ref point.1 * radialD test.val point) * width upper

def cellDz (param ref upper : ℝ) (cell : Cell .cylinder) (test : Folded.chamberTests) (time angle : ℝ) :=
  let point := site upper cell time angle
  scale param ref point.1 * angularD test.val point * stepZ

theorem width_pos (upper : ℝ) : 0 < width upper := by
  apply div_pos _ (by norm_num)
  apply sub_pos.mpr
  apply Real.log_lt_log (CylinderTailWeight.cut_pos upper)
  linarith [CylinderTailWeight.cut_small upper]

theorem stepZ_pos : 0 < stepZ := by unfold stepZ CylinderWindowFlux.angularWidth; positivity

theorem site_continuous (upper : ℝ) (cell : Cell .cylinder) : Continuous (Function.uncurry (site upper cell)) := by
  unfold site gridX gridZ Function.uncurry; fun_prop

theorem cellHeight_eq (param ref upper : ℝ) (cell : Cell .cylinder) (test : Folded.chamberTests)
    (time angle : ℝ) : cellHeight param ref upper cell test time angle =
      lift param ref test (site upper cell time angle) := rfl

theorem cellHeight_cont {param ref : ℝ} (hp : 0 ≤ param) (hr : 0 ≤ ref) (upper : ℝ) (cell : Cell .cylinder)
    (test : Folded.chamberTests) : Continuous (Function.uncurry (cellHeight param ref upper cell test)) := by
  have hscale := scale_continuous hp hr
  have htest := (test_properties test).1.continuous
  have hsite := site_continuous upper cell
  exact (hscale.comp (continuous_fst.comp hsite)).mul (htest.comp hsite)

theorem cellDx_cont {param ref : ℝ} (hp : 0 ≤ param) (hr : 0 ≤ ref) (upper : ℝ) (cell : Cell .cylinder)
    (test : Folded.chamberTests) : Continuous (Function.uncurry (cellDx param ref upper cell test)) := by
  have hsite := site_continuous upper cell
  have hscale := (scale_continuous hp hr).comp (continuous_fst.comp hsite)
  have htr := (transport_continuous hp hr).comp (continuous_fst.comp hsite)
  have ht := (test_properties test).1.continuous.comp hsite
  have hx := (radial_continuous test).comp hsite
  exact (((hscale.mul htr).mul ht).add (hscale.mul hx)).mul continuous_const

theorem cellDz_cont {param ref : ℝ} (hp : 0 ≤ param) (hr : 0 ≤ ref) (upper : ℝ) (cell : Cell .cylinder)
    (test : Folded.chamberTests) : Continuous (Function.uncurry (cellDz param ref upper cell test)) := by
  have hsite := site_continuous upper cell
  exact (((scale_continuous hp hr).comp (continuous_fst.comp hsite)).mul
    ((angular_continuous test).comp hsite)).mul continuous_const

theorem hasDerivAt_gridX (upper : ℝ) (row : ℕ) (time : ℝ) :
    HasDerivAt (gridX upper row) (width upper) time := by
  unfold gridX
  simpa only [id_eq, mul_one] using ((((hasDerivAt_id time).const_add (row : ℝ)).const_mul (width upper)).const_add (start upper))

theorem hasDerivAt_gridZ (col : ℕ) (angle : ℝ) : HasDerivAt (gridZ col) stepZ angle := by
  unfold gridZ
  simpa only [id_eq, mul_one] using (((hasDerivAt_id angle).const_add (col : ℝ)).const_mul stepZ)

theorem hasDerivAt_heightX {param ref : ℝ} (hp : 0 ≤ param) (hr : 0 ≤ ref) (upper : ℝ) (cell : Cell .cylinder)
    (test : Folded.chamberTests) (time angle : ℝ) :
    HasDerivAt (fun arg => cellHeight param ref upper cell test arg angle)
      (cellDx param ref upper cell test time angle) time := by
  let radial := gridX upper cell.row time
  let label := gridZ cell.col angle
  exact ((hasDerivAt_scale hp hr radial).mul (radial_hasDerivAt test radial label)).comp time
    (hasDerivAt_gridX upper cell.row time)

theorem hasDerivAt_heightZ (param ref upper : ℝ) (cell : Cell .cylinder)
    (test : Folded.chamberTests) (time angle : ℝ) :
    HasDerivAt (cellHeight param ref upper cell test time)
      (cellDz param ref upper cell test time angle) angle := by
  let radial := gridX upper cell.row time
  let label := gridZ cell.col angle
  have derivHeight := ((angular_hasDerivAt test radial label).const_mul (scale param ref radial)).comp angle
    (hasDerivAt_gridZ cell.col angle)
  exact derivHeight

theorem weight_ne (cell : Cell .cylinder) {angle : ℝ} (ha : angle ∈ Ioo 0 1) (time : ℝ) :
    cell.weight time angle ≠ 0 := by
  simp only [Cell.weight, one_mul]; split <;> linarith [ha.2]

theorem original_eval {param ref : ℝ} (hp : 0 ≤ param) (hr : 0 ≤ ref) (moving : MovingData)
    (upper shift : ℝ) (flux : Flux) (cell : Cell .cylinder) (test : Folded.chamberTests)
    (time angle : ℝ) (ha : angle ∈ Ioo 0 1) :
    cell.weight time angle * (cylinderCellForm moving param ref upper shift flux false cell time angle).eval
      ![cellDx param ref upper cell test time angle, cellDz param ref upper cell test time angle]
      (cellHeight param ref upper cell test time angle) = width upper * (stepZ *
        density moving param shift test (site upper cell time angle)) := by
  let point := site upper cell time angle
  let form := shiftedForm moving param shift point.1 point.2
  let factor := scale param ref point.1
  let tr := transport param ref point.1
  let rate := timeRate param point.1
  let val := test.val point
  let first := radialD test.val point
  let second := angularD test.val point
  let omega := cell.weight time angle
  let rho := Real.cos (3 * point.2)
  change omega * (formOf fun speed height =>
    (radialMass ref point.1 * width upper * stepZ * rho / omega) * form.eval
      ![rate * (speed 0 / width upper - tr * height), speed 1 / stepZ] height).eval
      ![(factor * tr * val + factor * first) * width upper, factor * second * stepZ]
      (factor * val) = width upper * (stepZ * (radialMass param point.1 * rho *
        form.eval ![rate * first, second] val))
  rw [transformed_eval]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_div_cancel_right₀ _ (width_pos upper).ne',
    mul_div_cancel_right₀ _ stepZ_pos.ne']
  rw [show rate * (factor * tr * val + factor * first - tr * (factor * val)) =
    factor * (rate * first) by ring, eval_scaled]
  have hmass : radialMass ref point.1 * factor ^ 2 = radialMass param point.1 := mass_mul_scale_sq hp hr _
  have hw : omega ≠ 0 := weight_ne cell ha time
  rw [← hmass]; field_simp

end Cartan.CylinderCellPullback
