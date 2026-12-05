import Cartan.Lib.BindingCollarRadiusCalculus

noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace Cartan.BindingCollarPolarEstimate

open FoldedBindingCollar BindingCollarRadiusCalculus

abbrev State (dim : ℕ) := Vec dim × (ℝ × ℝ) × ℝ

private def liftState {dim : ℕ} (param : ℝ) (axis : Vec dim) (coord : Coords 6) : State dim :=
  (axis, (radiusAt param (coord 0), coord 1), coord 2)

private def step (index slot : Fin 6) : ℝ := if slot = index then 1 else 0

private theorem update_deriv (coord : Coords 6) (index slot : Fin 6) :
    HasDerivAt (fun arg => Function.update coord index arg slot) (step index slot) (coord index) := by
  by_cases equal : slot = index
  · subst slot
    simp only [Function.update_self, step]
    exact hasDerivAt_id' _
  · simpa [step, Function.update_of_ne equal, equal] using hasDerivAt_const (coord index) (coord slot)

private theorem partial_estimate {dim : ℕ} {param : ℝ} (positive : 0 < param)
    (axis : Vec dim) (coord : Coords 6) (factor : State dim → ℝ) (err : Coords 6 → ℝ)
    (agreement : err =ᶠ[𝓝 coord] fun data => radiusAt param (data 0) * factor (liftState param axis data))
    (smooth : DifferentiableAt ℝ factor (liftState param axis coord)) (index : Fin 6) :
    let state := liftState param axis coord
    let radial := radiusAt param (coord 0)
    |coordinateDeriv err coord index| ≤ radial * (|factor state| + ‖fderiv ℝ factor state‖) ∧
      (3 ≤ index.val → coordinateDeriv err coord index = 0) := by
  let state := liftState param axis coord
  let radial := radiusAt param (coord 0)
  let rate := -radial * (1 - radial ^ 2)
  let speed := rate * step index 0
  let tangent : State dim := (0, (speed, step index 1), step index 2)
  have baseEq := Function.update_eq_self index coord
  have along : HasDerivAt (fun arg => radiusAt param (Function.update coord index arg 0)) speed (coord index) :=
    (radius_hasDerivAt positive (coord 0)).comp_of_eq (coord index) (update_deriv coord index 0) (by rw [baseEq])
  have stateDer : HasDerivAt (fun arg => liftState param axis (Function.update coord index arg)) tangent (coord index) :=
    (hasDerivAt_const (coord index) axis).prodMk ((along.prodMk (update_deriv coord index 1)).prodMk (update_deriv coord index 2))
  have factorDer := smooth.hasFDerivAt.comp_hasDerivAt_of_eq (coord index) stateDer (by rw [baseEq])
  have fullDer : HasDerivAt (fun arg => err (Function.update coord index arg))
      (speed * factor state + radial * fderiv ℝ factor state tangent) (coord index) := by
    have tend : Tendsto (Function.update coord index) (𝓝 (coord index)) (𝓝 coord) := by
      simpa only [baseEq] using (hasDerivAt_update coord index (coord index)).continuousAt.tendsto
    apply HasDerivAt.congr_of_eventuallyEq _ (agreement.comp_tendsto tend)
    simpa only [Function.comp_def, Pi.mul_def, baseEq, state, radial] using along.mul factorDer
  have formula : coordinateDeriv err coord index = speed * factor state + radial * fderiv ℝ factor state tangent := fullDer.deriv
  have radialNonneg : 0 ≤ radial := (radius_pos positive _).le
  have speedBound : |speed| ≤ radial := by
    by_cases zero : (0 : Fin 6) = index
    · rw [show speed = rate by simp only [speed, step, ite_eq_left zero, mul_one]]
      exact abs_radius_rate_le positive (coord 0)
    · simpa [speed, step, zero] using radialNonneg
  have stepBound (slot : Fin 6) : ‖step index slot‖ ≤ 1 := by by_cases eq : slot = index <;> simp [step, eq]
  have tangentBound : ‖tangent‖ ≤ 1 := by
    have speedOne : ‖speed‖ ≤ 1 := speedBound.trans (radius_lt_one positive _).le
    refine norm_prod_le_iff.mpr ⟨?_, norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr ⟨speedOne, stepBound 1⟩, stepBound 2⟩⟩
    change ‖(0 : Vec dim)‖ ≤ 1
    simp
  have diffBound : |fderiv ℝ factor state tangent| ≤ ‖fderiv ℝ factor state‖ :=
    ((fderiv ℝ factor state).le_opNorm tangent).trans (mul_le_of_le_one_right (norm_nonneg _) tangentBound)
  change |coordinateDeriv err coord index| ≤ radial * (|factor state| + ‖fderiv ℝ factor state‖) ∧ _
  rw [formula]
  constructor
  · calc
      _ ≤ |speed * factor state| + |radial * fderiv ℝ factor state tangent| := abs_add_le _ _
      _ ≤ radial * |factor state| + radial * ‖fderiv ℝ factor state‖ := by
        rw [abs_mul speed (factor state), abs_mul radial _, abs_of_nonneg radialNonneg]
        exact add_le_add (mul_le_mul_of_nonneg_right speedBound (abs_nonneg _)) (mul_le_mul_of_nonneg_left diffBound radialNonneg)
      _ = _ := (mul_add ..).symm
  · intro inactive
    have zero : (0 : Fin 6) ≠ index := by intro eq; subst index; contradiction
    have one : (1 : Fin 6) ≠ index := by intro eq; subst index; contradiction
    have two : (2 : Fin 6) ≠ index := by intro eq; subst index; contradiction
    have tangentZero : tangent = 0 := by simp [tangent, speed, step, zero, one, two]
    simp [tangentZero, speed, step, zero]

theorem collarJet_of_factor {dim : ℕ} {param width : ℝ} (positive : 0 < param) (widthPos : 0 < width)
    (factor : State dim → ℝ) (error : Vec dim → Coords 6 → ℝ)
    (smooth : ∀ state : State dim, state.2.1.1 ∈ Icc 0 width → state.2.1.2 ∈ Icc 0 (Real.pi / 6) →
      ContDiffAt ℝ ∞ factor state)
    (center : ∀ (axis : Vec dim) (pair : ℝ × ℝ), factor (axis, pair, 0) = 0)
    (agree : ∀ axis : Vec dim, ‖axis‖ = 1 → ∀ coord : Coords 6, coord 1 ∈ Ioo 0 (Real.pi / 6) →
      radiusAt param (coord 0) < width → error axis coord = radiusAt param (coord 0) *
        factor (axis, (radiusAt param (coord 0), coord 1), coord 2)) : CollarJet param error := by
  let heightCap : ℝ := 1 / 2 ^ 22
  let box : Set (State dim) := Metric.closedBall (0 : Vec dim) 1 ×ˢ
    ((Icc 0 width ×ˢ Icc 0 (Real.pi / 6)) ×ˢ Icc (-heightCap) heightCap)
  have compact : IsCompact box := (isCompact_closedBall _ _).prod ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc)
  have localSmooth (state : State dim) (mem : state ∈ box) := smooth state mem.2.1.1 mem.2.1.2
  have cont : ContinuousOn (fun state => |factor state| + ‖fderiv ℝ factor state‖) box := by
    intro state mem
    have hs := localSmooth state mem
    exact (hs.continuousAt.abs.add (hs.continuousAt_fderiv (by simp)).norm).continuousWithinAt
  obtain ⟨bound, boundSpec⟩ := (compact.image_of_continuousOn cont).bddAbove
  refine ⟨width, widthPos, max 1 bound, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro axis unit logq label height labelMem heightMem small
  let coord : Coords 6 := ![logq, label, height, 0, 0, 0]
  let state := liftState param axis coord
  let radial := radiusAt param logq
  have radialNonneg : 0 ≤ radial := (radius_pos positive logq).le
  have mem : state ∈ box := ⟨by simp [Metric.mem_closedBall, state, liftState, unit],
    ⟨⟨⟨radialNonneg, small.le⟩, ⟨labelMem.1.le, labelMem.2.le⟩⟩, abs_le.mp heightMem⟩⟩
  have sumBound : |factor state| + ‖fderiv ℝ factor state‖ ≤ max 1 bound := by
    exact (boundSpec (mem_image_of_mem _ mem)).trans (le_max_right _ _)
  have inputDiff : DifferentiableAt ℝ (fun data : Coords 6 => radiusAt param (data 0)) coord :=
    (radius_hasDerivAt positive _).differentiableAt.comp coord (differentiableAt_apply 0 coord)
  have modelDiff : DifferentiableAt ℝ (fun data => radiusAt param (data 0) * factor (liftState param axis data)) coord :=
    inputDiff.mul (((localSmooth state mem).differentiableAt (by simp)).comp coord
      ((differentiableAt_const axis).prodMk ((inputDiff.prodMk (differentiableAt_apply 1 coord)).prodMk (differentiableAt_apply 2 coord))))
  have agreement : error axis =ᶠ[𝓝 coord] fun data => radiusAt param (data 0) * factor (liftState param axis data) := by
    have labelNear : ∀ᶠ data : Coords 6 in 𝓝 coord, data 1 ∈ Ioo 0 (Real.pi / 6) :=
      (continuous_apply 1).continuousAt (isOpen_Ioo.mem_nhds labelMem)
    have smallNear : ∀ᶠ data : Coords 6 in 𝓝 coord, radiusAt param (data 0) < width :=
      inputDiff.continuousAt (isOpen_Iio.mem_nhds small)
    filter_upwards [labelNear, smallNear] with data hlabel hsmall
    exact agree axis unit data hlabel hsmall
  change error axis ![logq, label, 0, 0, 0, 0] = 0 ∧ DifferentiableAt ℝ (error axis) coord ∧
    |error axis coord| ≤ max 1 bound * radial ∧ (∀ index, |coordinateDeriv (error axis) coord index| ≤ max 1 bound * radial) ∧ _
  refine ⟨?_, modelDiff.congr_of_eventuallyEq agreement, ?_, ?_, ?_⟩
  · rw [agree axis unit _ labelMem small]
    change radial * factor (axis, (radial, label), 0) = 0
    rw [center, mul_zero]
  · rw [agreement.self_of_nhds]
    change |radial * factor state| ≤ max 1 bound * radial
    rw [abs_mul, abs_of_nonneg radialNonneg, mul_comm (max 1 bound)]
    exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right (norm_nonneg _)).trans sumBound) radialNonneg
  · intro index
    have estimate := (partial_estimate positive axis coord factor _ agreement ((localSmooth state mem).differentiableAt (by simp)) index).1
    exact estimate.trans ((mul_le_mul_of_nonneg_left sumBound radialNonneg).trans_eq (mul_comm _ _))
  · intro index inactive
    exact (partial_estimate positive axis coord factor _ agreement ((localSmooth state mem).differentiableAt (by simp)) index).2 inactive

end Cartan.BindingCollarPolarEstimate
