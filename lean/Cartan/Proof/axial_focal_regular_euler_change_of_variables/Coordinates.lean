import Cartan.Lib.AxialFocalWeightedEuler

noncomputable section

open Set Filter Topology

namespace Cartan.AxialEulerChange

open AxialFocalWeightedEuler

def chart (time label : ℝ) : Plane := (Real.exp time, wall - label)

theorem chart_continuous : Continuous (fun old : Plane => chart old.1 old.2) := by
  unfold chart
  fun_prop

structure Interior (domain : Set Plane) (field : Plane → ℝ) (point : Plane) : Prop where
  mem : point ∈ domain
  radial : 0 < point.1
  radialUpper : point.1 < 3 / 8
  angular : 0 < point.2
  angularUpper : point.2 < wall
  small : |field point| < width
  smooth : ContDiffAt ℝ 2 field point

theorem Interior.near {domain : Set Plane} {field : Plane → ℝ} {point : Plane}
    (inside : Interior domain field point) (opened : IsOpen domain) :
    ∀ᶠ pos in 𝓝 point, Interior domain field pos := by
  filter_upwards [opened.mem_nhds inside.mem,
    continuousAt_const.eventually_lt continuousAt_fst inside.radial,
    continuousAt_fst.eventually_lt continuousAt_const inside.radialUpper,
    continuousAt_const.eventually_lt continuousAt_snd inside.angular,
    continuousAt_snd.eventually_lt continuousAt_const inside.angularUpper,
    inside.smooth.continuousAt.abs.eventually_lt continuousAt_const inside.small,
    inside.smooth.eventually (by decide)] with pos mem radial radialUpper angular angularUpper small smooth
  exact ⟨mem, radial, radialUpper, angular, angularUpper, small, smooth⟩

theorem inward_interior {domain : Set Plane} {value : Plane → ℝ} {site : Plane}
    (opened : IsOpen domain) (atSite : site ∈ sites) (mem : AxialFocalWeightedEuler.coordinates site ∈ domain)
    (smooth : ContDiffAt ℝ 2 (reflected value) (AxialFocalWeightedEuler.coordinates site)) (small : |value site| < width) :
    ∀ᶠ step in positiveSteps, Interior domain (reflected value) (inward site step) := by
  obtain ⟨⟨radial, radialUpper⟩, label, labelUpper⟩ := atSite
  have nonneg : 0 ≤ wall - site.2 := sub_nonneg.mpr labelUpper
  have atFold : reflected value (AxialFocalWeightedEuler.coordinates site) = value site := by
    simp [reflected, fold, AxialFocalWeightedEuler.coordinates, abs_of_nonneg radial, abs_of_nonneg nonneg]
  have smallSite : |reflected value (AxialFocalWeightedEuler.coordinates site)| < width := by rwa [atFold]
  have upper : (AxialFocalWeightedEuler.coordinates site).2 < wall := sub_lt_self _ label
  have approach : Tendsto (inward site) positiveSteps (𝓝 (AxialFocalWeightedEuler.coordinates site)) := by
    have cont : ContinuousAt (inward site) 0 := by unfold inward; fun_prop
    simpa only [inward, AxialFocalWeightedEuler.coordinates, add_zero, positiveSteps] using
      (cont.continuousWithinAt (s := Ioi 0)).tendsto
  have positive : ∀ᶠ step in positiveSteps, 0 < step := self_mem_nhdsWithin
  filter_upwards [positive, approach (opened.mem_nhds mem),
    approach (continuousAt_fst.eventually_lt continuousAt_const radialUpper),
    approach (continuousAt_snd.eventually_lt continuousAt_const upper),
    approach (smooth.continuousAt.abs.eventually_lt continuousAt_const smallSite),
    approach (smooth.eventually (by decide))] with step stepPos memPos radialBound angularBound bound diff
  exact ⟨memPos, add_pos_of_nonneg_of_pos radial stepPos, radialBound,
    add_pos_of_nonneg_of_pos nonneg stepPos, angularBound, bound, diff⟩

theorem height_chart {domain : Set Plane} {value : Plane → ℝ} {height : Field ℝ}
    (extending : FoldedAxialBarrierContact.ExtendsHeight height value) {time label : ℝ}
    (inside : Interior domain (reflected value) (chart time label)) :
    height time label = reflected value (chart time label) := by
  have below : 0 < wall - label := inside.angular
  have above : wall - label < wall := inside.angularUpper
  have collar : (Real.exp time, label) ∈ FoldedAxialBarrierContact.collar :=
    ⟨⟨(Real.exp_pos _).le, inside.radialUpper.le⟩, ⟨by linarith, by change label ≤ wall; linarith⟩⟩
  simpa [reflected, fold, chart, abs_of_pos (Real.exp_pos time), abs_of_pos below] using
    (extending.2 time label collar).symm

theorem pullback_slopes {old : Field ℝ} {field : Plane → ℝ} {time label : ℝ}
    (agree : ∀ᶠ pos : Plane in 𝓝 (time, label), old pos.1 pos.2 = field (chart pos.1 pos.2))
    (diff : DifferentiableAt ℝ field (chart time label)) :
    derivAxis 0 old time label = Real.exp time * (slope field (chart time label)).1 ∧
    derivAxis 1 old time label = -(slope field (chart time label)).2 := by
  have radialLine : ContinuousAt (fun arg : ℝ => (arg, label)) time := by fun_prop
  have angularLine : ContinuousAt (fun arg : ℝ => (time, arg)) label := by fun_prop
  have radialDiff : DifferentiableAt ℝ (fun arg => field (arg, wall - label)) (Real.exp time) :=
    diff.comp (f := fun arg : ℝ => (arg, wall - label)) _ (by fun_prop)
  constructor
  · change deriv (fun arg => old arg label) time = _
    calc
      _ = deriv (fun arg => field (Real.exp arg, wall - label)) time :=
        Filter.EventuallyEq.deriv_eq (radialLine.tendsto agree)
      _ = _ := by
        rw [mul_comm (Real.exp time)]
        exact (radialDiff.hasDerivAt.comp time (Real.hasDerivAt_exp time)).deriv
  · change deriv (old time) label = _
    calc
      _ = deriv (fun arg => field (Real.exp time, wall - arg)) label :=
        Filter.EventuallyEq.deriv_eq (angularLine.tendsto agree)
      _ = _ := deriv_comp_const_sub (fun arg => field (Real.exp time, arg)) wall label

end Cartan.AxialEulerChange
