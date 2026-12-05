import Cartan.Lib.CylinderNodalTiling
import Cartan.Lib.CylinderNodalPolarization
import Cartan.Lib.CylinderRadialConjugation

noncomputable section

open Set Filter MeasureTheory

namespace Cartan.CylinderNodalIntegration

open CylinderNodalGrid CylinderNodalTiling CylinderNodalPolarization MovingWindowForms CylinderRadialConjugation

def weight (param : ℝ) (pos : ℝ × ℝ) := radialMass param pos.1 * Real.cos (3 * pos.2)

def energy (moving : MovingData) (param shift : ℝ) (jets : ℝ × ℝ → Jet) (pos : ℝ × ℝ) :=
  weight param pos * evaluate (shiftedForm moving param shift pos.1 pos.2) (jets pos)

def polarized (moving : MovingData) (param shift : ℝ) (first second : ℝ × ℝ → Jet) (pos : ℝ × ℝ) :=
  weight param pos * polar (shiftedForm moving param shift pos.1 pos.2) (first pos) (second pos)

private def axes : Fin 3 → Jet := ![(![1,0], 0), (![0,1], 0), (0, 1)]

private def components (jet : Jet) : Fin 3 → ℝ := ![jet.1 0, jet.1 1, jet.2]

private theorem expand_axes (jet : Jet) : ∑ axis, components jet axis • axes axis = jet := by
  ext axis
  · fin_cases axis <;> simp [Fin.sum_univ_three, components, axes]
  · simp [Fin.sum_univ_three, components, axes]

private theorem continuousOn_eval {moving : MovingData} {param shift upper : ℝ} (cell : Cell .cylinder)
    (hc : coefficientControl moving param shift) {jets : ℝ × ℝ → Jet} (hj : Continuous jets) :
    ContinuousOn (fun pos : ℝ × ℝ => evaluate (shiftedForm moving param shift pos.1 pos.2) (jets pos))
      (box upper cell) := by
  have fixed (vector : Jet) : ContinuousOn (fun pos : ℝ × ℝ => evaluate
      (shiftedForm moving param shift pos.1 pos.2) vector) (box upper cell) :=
    (hc.1 vector.1 vector.2).mono (fun _ hp => ⟨mem_univ _, box_in_strip hp⟩)
  have compCont (axis : Fin 3) : Continuous (fun pos => components (jets pos) axis) := by
    fin_cases axis <;> simp [components] <;> fun_prop
  have hp (first second : Fin 3) : ContinuousOn (fun pos : ℝ × ℝ => polar
      (shiftedForm moving param shift pos.1 pos.2) (axes first) (axes second)) (box upper cell) :=
    (((fixed _).sub (fixed _)).sub (fixed _)).div_const 2
  apply ContinuousOn.congr (f := fun pos => ∑ first, ∑ second, components (jets pos) first *
    components (jets pos) second * polar (shiftedForm moving param shift pos.1 pos.2) (axes first) (axes second))
  · fun_prop (disch := assumption)
  · intro pos _
    simpa only [expand_axes] using evaluate_sum (shiftedForm moving param shift pos.1 pos.2) (components (jets pos)) axes

theorem integrable_energy {moving : MovingData} {param shift : ℝ} (hparam : 0 ≤ param)
    (hc : coefficientControl moving param shift) (upper : ℝ) (cell : Cell .cylinder)
    {jets : ℝ × ℝ → Jet} (hj : Continuous jets) :
    IntegrableOn (energy moving param shift jets) (box upper cell) := by
  have hm : Continuous (radialMass param) := by
    have he := funext (radialMass_eq_exp hparam)
    rw [he]
    apply Real.continuous_exp.comp
    exact continuous_iff_continuousAt.mpr fun radial => (logMass_hasDerivAt hparam radial).continuousAt
  have hw : Continuous (weight param) := by unfold weight; fun_prop
  have he : ContinuousOn (energy moving param shift jets) (box upper cell) :=
    hw.continuousOn.mul (continuousOn_eval cell hc hj)
  obtain ⟨bound, _, hb⟩ := hc.2
  let major (pos : ℝ × ℝ) := |weight param pos| * (bound *
    ((jets pos).1 0 ^ 2 + (jets pos).1 1 ^ 2 + (jets pos).2 ^ 2))
  have hmajor : Continuous major := by unfold major; fun_prop
  let rect := Icc (point (start upper) (width upper) cell.row.val 0) (point (start upper) (width upper) cell.row.val 1) ×ˢ
    Icc (point 0 height cell.col.val 0) (point 0 height cell.col.val 1)
  have hrect : IsCompact rect := isCompact_Icc.prod isCompact_Icc
  have hbound : IntegrableOn major (box upper cell) := (hmajor.continuousOn.integrableOn_compact hrect).mono_set
    (fun _ hp => ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩)
  apply hbound.integrable.mono' (he.aestronglyMeasurable (measurable_box ..))
  filter_upwards [ae_restrict_mem (measurable_box upper cell)] with pos hp
  simpa only [energy, evaluate, major, Real.norm_eq_abs, abs_mul] using
    mul_le_mul_of_nonneg_left (hb pos.1 pos.2 (box_in_strip hp) (jets pos).1 (jets pos).2) (abs_nonneg (weight param pos))

theorem integrable_polarized {moving : MovingData} {param shift : ℝ} (hparam : 0 ≤ param)
    (hc : coefficientControl moving param shift) (upper : ℝ) (cell : Cell .cylinder)
    {first second : ℝ × ℝ → Jet} (hf : Continuous first) (hg : Continuous second) :
    IntegrableOn (polarized moving param shift first second) (box upper cell) := by
  have hsum := integrable_energy hparam hc upper cell (hf.add hg)
  apply IntegrableOn.congr_fun (((hsum.sub (integrable_energy hparam hc upper cell hf)).sub
    (integrable_energy hparam hc upper cell hg)).const_mul (2 : ℝ)⁻¹) _ (measurable_box ..)
  intro pos _
  simp [energy, polarized, polar]; ring

private theorem interval_point (origin step : ℝ) (index : ℕ) (field : ℝ → ℝ) :
    (∫ pos in point origin step index 0..point origin step index 1, field pos) =
    ∫ coord in (0 : ℝ)..1, step * field (point origin step index coord) := by
  rw [intervalIntegral.integral_const_mul]
  have h := intervalIntegral.smul_integral_comp_add_mul (f := field) (a := 0) (b := 1) step (origin + step * index)
  simpa only [point, mul_add, ← add_assoc, smul_eq_mul] using h.symm

theorem box_pullback (upper : ℝ) (cell : Cell .cylinder) (field : ℝ × ℝ → ℝ)
    (hf : IntegrableOn field (box upper cell)) :
    (∫ pos in box upper cell, field pos) = squareIntegral (fun time angle => width upper * height *
      field (point (start upper) (width upper) cell.row.val time, point 0 height cell.col.val angle)) := by
  have horder (origin : ℝ) {step : ℝ} (hs : 0 < step) (index : ℕ) :
      point origin step index 0 ≤ point origin step index 1 := by unfold point; nlinarith
  have hinterval {left right : ℝ} (hlr : left ≤ right) (func : ℝ → ℝ) :
      (∫ arg in Ioo left right, func arg) = ∫ arg in left..right, func arg := by
    rw [intervalIntegral.integral_of_le hlr, integral_Ioc_eq_integral_Ioo]
  rw [show (∫ pos in box upper cell, field pos) = _ from setIntegral_prod field hf]
  unfold spanAt
  simp_rw [hinterval (horder _ height_pos _) _, hinterval (horder _ (width_pos upper) _) _, interval_point]
  unfold squareIntegral
  apply intervalIntegral.integral_congr
  intro time _
  dsimp only
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro angle _; ring

end Cartan.CylinderNodalIntegration
