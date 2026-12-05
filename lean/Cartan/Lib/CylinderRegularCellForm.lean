import Cartan.Lib.BoundedCellAverages
import Cartan.Lib.CylinderFluxInterpolation
import Cartan.Spec.cartan_cylinder_adjusted_cell_coefficients

noncomputable section

open Set Real Matrix

namespace Cartan.CylinderRegularCellForm

open BoundedCellAverages CylinderCellPullback CylinderFluxInterpolation CylinderMassTransport MovingWindowForms

def Regular (field : Field ℝ) : Prop := ContinuousOn field.uncurry domain ∧
  ∃ bound : ℝ, ∀ time angle, unitSquare time angle → |field time angle| ≤ bound

theorem regular_of_rep {field : Field ℝ} (rep : Observable)
    (equation : ∀ point ∈ domain, field point.1 point.2 = rep.val point) : Regular field := by
  refine ⟨rep.property.1.congr equation, ?_⟩
  obtain ⟨bound, hb⟩ := rep.property.2
  exact ⟨bound, fun time angle hp => (equation (time, angle) hp) ▸ hb (time, angle) hp⟩

def rhoExtension (cell : Cell .cylinder) (angle : ℝ) := if cell.col.val + 1 = 56 then
  (3 * stepZ) * sinc (3 * stepZ * (1 - angle)) else rho cell.col angle

theorem rho_cont (cell : Cell .cylinder) : Continuous (rhoExtension cell) := by
  unfold rhoExtension
  by_cases focal : cell.col.val + 1 = 56 <;> simp [focal, rho, gridZ] <;> fun_prop

theorem rho_ratio (cell : Cell .cylinder) (time angle : ℝ) (ha : angle ∈ Ioo (0 : ℝ) 1) :
    rho cell.col angle / cell.weight time angle = rhoExtension cell angle := by
  by_cases focal : cell.col.val + 1 = 56
  · have column : cell.col.val = 55 := by omega
    have complement : 3 * gridZ cell.col angle = π / 2 - (3 * stepZ * (1 - angle)) := by
      rw [gridZ, column]; unfold stepZ CylinderWindowFlux.angularWidth; push_cast; ring
    have hz : 0 < 3 * stepZ * (1 - angle) := mul_pos (mul_pos (by norm_num) stepZ_pos) (sub_pos.mpr ha.2)
    simp only [Cell.weight, Mesh.cols, focal, ↓reduceIte, one_mul, rhoExtension, rho, complement,
      cos_pi_div_two_sub, sinc_of_ne_zero hz.ne']
    field_simp [(sub_pos.mpr ha.2).ne', stepZ_pos.ne']
  · simp [rhoExtension, Cell.weight, Mesh.cols, focal]

private theorem site_interior (upper : ℝ) (cell : Cell .cylinder) (point : ℝ × ℝ) (hp : point ∈ domain) :
    site upper cell point.1 point.2 ∈ (univ : Set ℝ) ×ˢ Ioo 0 (π / 6) := by
  refine ⟨trivial, ?_, ?_⟩
  · exact mul_pos stepZ_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hp.2.1)
  · have hc : cell.col.val ≤ 55 := by have := cell.col.isLt; change _ < 56 at this; omega
    have row_bound : (cell.col.val : ℝ) + point.2 < 56 := by exact_mod_cast (show (cell.col.val : ℝ) + point.2 < 56 by linarith [hp.2.2, (show (cell.col.val : ℝ) ≤ 55 by exact_mod_cast hc)])
    change stepZ * _ < _
    convert mul_lt_mul_of_pos_left row_bound stepZ_pos using 1
    unfold stepZ CylinderWindowFlux.angularWidth; ring

private def sample {moving : MovingData} {param upper shift : ℝ} (cell : Cell .cylinder)
    (control : coefficientControl moving param shift) (first second height : ℝ) : Observable := by
  let location := (site upper cell).uncurry
  let form := fun point : ℝ × ℝ => shiftedForm moving param shift (location point).1 (location point).2
  refine ⟨fun point => (form point).eval ![first,second] height, ?_, ?_⟩
  · exact (control.1 _ _).comp (site_continuous upper cell).continuousOn (site_interior upper cell)
  · obtain ⟨cap, _, hb⟩ := control.2
    exact ⟨cap * (first ^ 2 + second ^ 2 + height ^ 2), fun point hp => hb _ _ (site_interior upper cell point hp).2 _ _⟩

private def interpolate (jet : ℝ → ℝ → ℝ → Observable) (first second height : Observable) : Observable :=
  jet 1 0 0 * first ^ 2 + jet 0 1 0 * second ^ 2 + jet 0 0 1 * height ^ 2 +
    (jet 1 1 0 - jet 1 0 0 - jet 0 1 0) * first * second +
    (jet 1 0 1 - jet 1 0 0 - jet 0 0 1) * first * height +
    (jet 0 1 1 - jet 0 1 0 - jet 0 0 1) * second * height

private theorem interpolate_at {moving : MovingData} {param upper shift : ℝ} (cell : Cell .cylinder)
    (control : coefficientControl moving param shift) (first second height : Observable) (point : ℝ × ℝ) :
    (interpolate (sample (upper := upper) cell control) first second height).val point =
      (shiftedForm moving param shift (gridX upper cell.row point.1) (gridZ cell.col point.2)).eval
        ![first.val point, second.val point] (height.val point) := by
  simp [interpolate, sample, Function.uncurry, site, CylinderTailSquare.eval_pair]; ring

theorem regular : Spec.cartan_cylinder_adjusted_cell_coefficients := by
  intro moving param ref upper flux hp hr control cell
  let base := fun point : ℝ × ℝ => bare ref upper cell.row point.1
  let rate := fun point : ℝ × ℝ => timeRate param (gridX upper cell.row point.1)
  let shift := fun point : ℝ × ℝ => transport param ref (gridX upper cell.row point.1)
  have grid_cont : Continuous (fun point : ℝ × ℝ => gridX upper cell.row point.1) := by unfold gridX; fun_prop
  have base_cont : Continuous base := ((CylinderTailWeight.mass_continuous hr).comp grid_cont).mul continuous_const
  have rate_cont : Continuous rate := (CylinderTailWeight.rate_continuous param).comp grid_cont
  have shift_cont : Continuous shift := (transport_continuous hp hr).comp grid_cont
  let angular := ofContinuous (fun point : ℝ × ℝ => rhoExtension cell point.2) ((rho_cont cell).comp continuous_snd)
  let bareObs := ofContinuous base base_cont
  let scale := bareObs * constant stepZ * angular
  let first := fun (velocity : Coords 2) (value : ℝ) => ofContinuous rate rate_cont *
    (constant (velocity 0 / width upper) - ofContinuous shift shift_cont * constant value)
  let sampleObs := fun (velocity : Coords 2) (value : ℝ) => scale * interpolate (sample (upper := upper) cell control)
    (first velocity value) (constant (velocity 1 / stepZ)) (constant value)
  let coeff := fun (velocity : Coords 2) (value time angle : ℝ) => base (time,angle) * stepZ * rho cell.col angle /
    cell.weight time angle * (shiftedForm moving param (-1/256) (gridX upper cell.row time) (gridZ cell.col angle)).eval
      ![rate (time,angle) * (velocity 0 / width upper - shift (time,angle) * value), velocity 1 / stepZ] value
  have sampled (velocity : Coords 2) (value : ℝ) (point : ℝ × ℝ) (member : point ∈ domain) :
      coeff velocity value point.1 point.2 = (sampleObs velocity value).val point := by
    dsimp only [sampleObs, Subalgebra.coe_mul, Pi.mul_apply]
    rw [interpolate_at]
    change base point * stepZ * rho cell.col point.2 / cell.weight point.1 point.2 * _ =
      (base point * stepZ * rhoExtension cell point.2) * _
    rw [← rho_ratio cell _ _ member.2, mul_div_assoc]
    rfl
  let left := xFace param ref upper flux cell.col cell.row.castSucc
  let right := xFace param ref upper flux cell.col cell.row.succ
  let bot := zFace flux cell.row cell.col.castSucc
  let top := zFace flux cell.row cell.col.succ
  let hflux := angular * (constant left + ofContinuous Prod.fst continuous_fst * constant (right-left))
  let vmix : Observable := if cell.col.val + 1 = 56 then ofContinuous (fun point : ℝ × ℝ => (1-point.2)*bot) (by fun_prop)
    else ofContinuous (fun point : ℝ × ℝ => bot + point.2*(top-bot)) (by fun_prop)
  let vslope := constant (if cell.col.val + 1 = 56 then -2*bot else top-bot)
  let vflux := bareObs * vmix
  let divergence := angular * constant (right-left) + bareObs * vslope
  have heq (point : ℝ × ℝ) (member : point ∈ domain) :
      vx param ref upper flux cell point.1 point.2 / cell.weight point.1 point.2 = hflux.val point := by
    change rho cell.col point.2 * (left + point.1 * (right-left)) / cell.weight point.1 point.2 =
      rhoExtension cell point.2 * (left + point.1 * (right-left))
    rw [← rho_ratio cell _ _ member.2]; ring
  have veq (point : ℝ × ℝ) (member : point ∈ domain) :
      vz ref upper flux cell point.1 point.2 / cell.weight point.1 point.2 = vflux.val point := by
    have hn := (sub_pos.mpr member.2.2).ne'
    by_cases focal : cell.col.val + 1 = 56 <;>
      simp [vz, zMix, Cell.weight, Mesh.cols, focal, vflux, bareObs, vmix, ofContinuous, base, bot, top] <;>
      field_simp [hn] <;> ring
  have deq (point : ℝ × ℝ) (member : point ∈ domain) :
      (vxt param ref upper flux cell point.1 point.2 + vzy ref upper flux cell point.1 point.2) /
        cell.weight point.1 point.2 = divergence.val point := by
    rw [add_div]
    change rho cell.col point.2 * (right-left) / cell.weight point.1 point.2 +
      base point * zSlope cell.col bot top point.2 / cell.weight point.1 point.2 =
      rhoExtension cell point.2 * (right-left) + base point * (if cell.col.val + 1 = 56 then -2*bot else top-bot)
    rw [← rho_ratio cell point.1 point.2 member.2]
    have hn := (sub_pos.mpr member.2.2).ne'
    by_cases focal : cell.col.val + 1 = 56 <;>
      simp [zSlope, Cell.weight, Mesh.cols, focal] <;> field_simp [hn] <;> ring
  let unit : Fin 2 → Coords 2 := fun axis => Pi.single axis 1
  constructor
  · intro row col
    apply regular_of_rep (constant (1/2) * (sampleObs (unit row + unit col) 0 - sampleObs (unit row) 0 - sampleObs (unit col) 0))
    intro point member
    change (coeff (unit row + unit col) 0 point.1 point.2 - coeff (unit row) 0 point.1 point.2 -
      coeff (unit col) 0 point.1 point.2)/2 = (1/2) * _
    simp only [sampled _ _ point member, Subalgebra.coe_sub, Pi.sub_apply]; ring
  constructor
  · intro axis
    apply regular_of_rep (constant (1/2) * (sampleObs (unit axis) 1 - sampleObs (unit axis) 0 - sampleObs 0 1) -
      (![hflux,vflux] axis))
    intro point member
    change (coeff (unit axis) 1 point.1 point.2 - coeff (unit axis) 0 point.1 point.2 - coeff 0 1 point.1 point.2)/2 -
      ![vx param ref upper flux cell point.1 point.2 / cell.weight point.1 point.2,
        vz ref upper flux cell point.1 point.2 / cell.weight point.1 point.2] axis = _
    simp only [sampled _ _ point member, heq point member, veq point member]
    fin_cases axis <;> simp [constant] <;> ring
  · apply regular_of_rep (-sampleObs 0 1 + divergence)
    intro point member
    change -coeff 0 1 point.1 point.2 + (vxt param ref upper flux cell point.1 point.2 +
      vzy ref upper flux cell point.1 point.2) / cell.weight point.1 point.2 = _
    rw [sampled _ _ point member, deq point member]; rfl

end Cartan.CylinderRegularCellForm
