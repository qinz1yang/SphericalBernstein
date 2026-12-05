import Cartan.Lib.FoldedSliceFieldRegularity
import Cartan.Lib.MovingFoldedFrameSmooth

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Cartan.FoldedBindingBaseRegularity

open FoldedSlice MovingFoldedFrameSmooth

theorem stretch_first {square : ℝ} (hs : 0 ≤ square) : 0 < stretch firstScale square :=
  add_pos_of_pos_of_nonneg (by norm_num [firstScale]) (mul_nonneg (by norm_num [firstScale]) hs)

theorem stretch_second {square : ℝ} (hs : 0 ≤ square) : 0 < stretch secondScale square :=
  add_pos_of_pos_of_nonneg (by norm_num [secondScale]) (mul_nonneg (by norm_num [secondScale]) hs)

theorem stretch_spline {square : ℝ} (hs : 0 ≤ square) : 0 < stretch splineScale square :=
  add_pos_of_pos_of_nonneg (by norm_num [splineScale]) (mul_nonneg (by norm_num [splineScale]) hs)

variable {Space : Type*} [NormedAddCommGroup Space] [NormedSpace ℝ Space] {site : Space}
  {radial angular : Space → ℝ}

@[fun_prop] theorem native_at {scale : ℝ} (hr : ContDiffAt ℝ ∞ radial site)
    (den : stretch scale (radial site) ≠ 0) : ContDiffAt ℝ ∞ (fun p => native scale (radial p)) site :=
  hr.div (contDiffAt_const.add (contDiffAt_const.mul hr)) den

@[fun_prop] theorem row_at (coeff : List ℚ) (hr : ContDiffAt ℝ ∞ radial site) (hs : 0 ≤ radial site) :
    ContDiffAt ℝ ∞ (fun p => radialRowAt firstScale coeff (radial p)) site := by
  have den := (stretch_first hs).ne'
  unfold radialRowAt
  fun_prop (disch := assumption)

@[fun_prop] theorem turn_at (base : FoldedBase) (hr : ContDiffAt ℝ ∞ radial site)
    (ha : ContDiffAt ℝ ∞ angular site) (hs : 0 ≤ radial site) :
    ContDiffAt ℝ ∞ (fun p => turning base (radial p) (angular p)) site := by
  have den := (stretch_second hs).ne'
  unfold turning turnField
  fun_prop (disch := assumption)

theorem base_fields (base : FoldedBase) (p : ℝ × ℝ) :
    ContDiffAt ℝ ∞ (Function.uncurry (baseRay base)) p ∧
    ContDiffAt ℝ ∞ (Function.uncurry (baseNormal base)) p ∧
    ContDiffAt ℝ ∞ (Function.uncurry (rotAngle base)) p := by
  let radial := fun t : ℝ × ℝ => Real.sin t.1 ^ 2
  let sine := fun t : ℝ × ℝ => Real.sin (3*t.2)
  let square := fun t => sine t ^ 2
  have hr : ContDiffAt ℝ ∞ radial p := by dsimp [radial]; fun_prop
  have hs : ContDiffAt ℝ ∞ sine p := by dsimp [sine]; fun_prop
  have hq : ContDiffAt ℝ ∞ square p := hs.pow 2
  have nonneg : 0 ≤ radial p := sq_nonneg _
  have height : ContDiffAt ℝ ∞ (fun t => heightAt base (radial t)) p := row_at _ hr nonneg
  have turn := turn_at base hr hq nonneg
  have diffHeight : ContDiffAt ℝ ∞ (fun t => deriv (heightAt base) (radial t)) p := by
    apply partial_smooth (family := fun _ : ℝ × ℝ => heightAt base) (input := hr)
    exact row_at _ contDiffAt_snd nonneg
  have dAngle : ContDiffAt ℝ ∞ (fun t => deriv (turning base (radial t)) (square t)) p := by
    apply partial_smooth (family := fun t => turning base (radial t)) (input := hq)
    exact turn_at base (hr.comp (p,square p) contDiffAt_fst) contDiffAt_snd nonneg
  have dRad : ContDiffAt ℝ ∞ (fun t => deriv (fun v => turning base v (square t)) (radial t)) p := by
    apply partial_smooth (family := fun t v => turning base v (square t)) (input := hr)
    exact turn_at base contDiffAt_snd (hq.comp (p,radial p) contDiffAt_fst) nonneg
  have hsq : 0 ≤ square p * (1-square p) := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (Real.sin_sq_le_one _))
  have den : 1 + square p * (1-square p) * turning base (radial p) (square p)^2 ≠ 0 := by positivity
  have gainReg : ContDiffAt ℝ ∞ (fun t => gain base (radial t) (square t)) p := by
    unfold gain; fun_prop (disch := assumption)
  have tangent : ContDiffAt ℝ ∞ (fun t => tangentAt base (radial t) (square t)) p := by
    unfold tangentAt; fun_prop (disch := assumption)
  have slope : ContDiffAt ℝ ∞ (fun t => slopeAt base (radial t) (square t)) p := by
    unfold slopeAt; fun_prop (disch := assumption)
  refine ⟨?_, ?_, ?_⟩
  · change ContDiffAt ℝ ∞ (fun t : ℝ × ℝ => rayVec (Real.sin t.1) (Real.cos t.1) (sine t) (heightAt base (radial t))) p
    unfold rayVec; apply vec4 <;> fun_prop
  · change ContDiffAt ℝ ∞ (fun t : ℝ × ℝ => normalVec (Real.sin t.1) (Real.cos t.1) (sine t)
      (Real.cos (3*t.2)) (heightAt base (radial t)) (tangentAt base (radial t) (square t))
      (slopeAt base (radial t) (square t))) p
    unfold normalVec; apply vec4 <;> fun_prop
  · exact contDiffAt_snd.add (Real.contDiff_arctan.contDiffAt.comp p
      ((hs.mul (by fun_prop : ContDiffAt ℝ ∞ (fun t : ℝ × ℝ => Real.cos (3*t.2)) p)).mul turn))

theorem turning_zero (base : FoldedBase) (square : ℝ) : turning base 0 square = 0 := by
  simp [turning, turnField, native, pow_add]

theorem normal_zero (base : FoldedBase) (z : ℝ) : baseNormal base 0 z = !₂[0,0,0,1] := by
  have func : turning base 0 = fun _ => 0 := funext (turning_zero base)
  simp [baseNormal, normalVec, tangentAt, turning_zero, func]

theorem normal_zero_ne (base : FoldedBase) (z : ℝ) : baseNormal base 0 z ≠ 0 := by
  intro eqn
  have contra := congrArg (fun v : Vec 4 => v 3) ((normal_zero base z).symm.trans eqn)
  norm_num at contra

end Cartan.FoldedBindingBaseRegularity
