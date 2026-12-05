import Cartan.Lib.FoldedGateSheetLimits

noncomputable section

open Set Filter Function Topology Metric
open scoped ContDiff

namespace Cartan.FoldedSheetJetConvergence

variable {Base Mid Target : Type*} [NormedAddCommGroup Base] [NormedSpace ℝ Base]
  [NormedAddCommGroup Mid] [NormedSpace ℝ Mid] [NormedAddCommGroup Target] [NormedSpace ℝ Target]

abbrev differential (field : Base → Target) := fderiv ℝ field
abbrev hessian (field : Base → Target) := fderiv ℝ (fderiv ℝ field)

private theorem diff_near {func : Base → Target} {point : Base} (hs : ContDiffAt ℝ ∞ func point) :
    ∀ᶠ other in 𝓝 point, DifferentiableAt ℝ func other :=
  ((hs.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)).mono fun _ good => good.differentiableAt_one

theorem hessian_comp {inner : Base → Mid} {outer : Mid → Target} {site : Base}
    (inside : ContDiffAt ℝ ∞ inner site) (outside : ContDiffAt ℝ ∞ outer (inner site)) (left right : Base) :
    hessian (outer ∘ inner) site left right = differential outer (inner site) (hessian inner site left right) +
      hessian outer (inner site) (differential inner site left) (differential inner site right) := by
  have diff := inside.differentiableAt (by simp)
  have inReg := (inside.fderiv_right (m := 1) (by simp)).differentiableAt_one
  have outReg := (outside.fderiv_right (m := 1) (by simp)).differentiableAt_one
  have eqNear : differential (outer ∘ inner) =ᶠ[𝓝 site] fun point =>
      (differential outer (inner point)).comp (differential inner point) := by
    filter_upwards [diff_near inside, inside.continuousAt.tendsto.eventually (diff_near outside)] with point hi ho
    exact fderiv_comp point ho hi
  have chain := ((outReg.hasFDerivAt.comp site diff.hasFDerivAt).clm_comp inReg.hasFDerivAt).fderiv
  exact DFunLike.congr_fun (DFunLike.congr_fun (eqNear.fderiv_eq.trans chain) left) right

structure Jets (seq : ℕ → Base → Target) (limit : Base → Target) (points : ℕ → Base) (point : Base) : Prop where
  smooth : ContDiffAt ℝ ∞ limit point
  eventually_smooth : ∀ᶠ index in atTop, ContDiffAt ℝ ∞ (seq index) (points index)
  values : Tendsto (fun index => seq index (points index)) atTop (𝓝 (limit point))
  first : ∀ {vectors : ℕ → Base} {vector : Base}, Tendsto vectors atTop (𝓝 vector) →
    Tendsto (fun index => differential (seq index) (points index) (vectors index)) atTop (𝓝 (differential limit point vector))
  second : ∀ {left right : ℕ → Base} {one two : Base}, Tendsto left atTop (𝓝 one) → Tendsto right atTop (𝓝 two) →
    Tendsto (fun index => hessian (seq index) (points index) (left index) (right index)) atTop (𝓝 (hessian limit point one two))

private theorem apply_limit {maps : ℕ → Base →L[ℝ] Target} {map : Base →L[ℝ] Target} {vectors : ℕ → Base} {vector : Base}
    (hm : Tendsto maps atTop (𝓝 map)) (hv : Tendsto vectors atTop (𝓝 vector)) :
    Tendsto (fun index => maps index (vectors index)) atTop (𝓝 (map vector)) := by
  have cont : Continuous (fun pair : (Base →L[ℝ] Target) × Base => pair.1 pair.2) := continuous_fst.clm_apply continuous_snd
  exact (cont.tendsto (map, vector)).comp (hm.prodMk_nhds hv)

theorem Jets.fixed {func : Base → Target} {points : ℕ → Base} {point : Base}
    (regular : ContDiffAt ℝ ∞ func point) (near : ∀ᶠ index in atTop, ContDiffAt ℝ ∞ func (points index))
    (position : Tendsto points atTop (𝓝 point)) : Jets (fun _ => func) func points point := by
  have firstDeriv := (regular.continuousAt_fderiv (by simp)).tendsto.comp position
  have secondDeriv := ((regular.fderiv_right (m := 1) (by simp)).continuousAt_fderiv (by simp)).tendsto.comp position
  exact ⟨regular, near, regular.continuousAt.tendsto.comp position, fun hv => apply_limit firstDeriv hv,
    fun hl hr => apply_limit (apply_limit secondDeriv hl) hr⟩

theorem Jets.comp {inner : ℕ → Base → Mid} {outer : ℕ → Mid → Target} {inside : Base → Mid} {outside : Mid → Target}
    {points : ℕ → Base} {point : Base} (left : Jets inner inside points point)
    (right : Jets outer outside (fun index => inner index (points index)) (inside point)) :
    Jets (fun index => outer index ∘ inner index) (outside ∘ inside) points point := by
  refine ⟨right.smooth.comp point left.smooth, ?_, right.values, ?_, ?_⟩
  · filter_upwards [left.eventually_smooth, right.eventually_smooth] with index hi ho using ho.comp _ hi
  · intro vectors vector hv
    rw [differential, fderiv_comp point (right.smooth.differentiableAt (by simp)) (left.smooth.differentiableAt (by simp))]
    apply (right.first (left.first hv)).congr'
    filter_upwards [left.eventually_smooth, right.eventually_smooth] with index hi ho
    exact (DFunLike.congr_fun (fderiv_comp _ (ho.differentiableAt (by simp)) (hi.differentiableAt (by simp))) _).symm
  · intro first second one two hf hs
    rw [hessian_comp left.smooth right.smooth]
    apply ((right.first (left.second hf hs)).add (right.second (left.first hf) (left.first hs))).congr'
    filter_upwards [left.eventually_smooth, right.eventually_smooth] with index hi ho using (hessian_comp hi ho _ _).symm

theorem Jets.sub {seq other : ℕ → Base → Target} {limit next : Base → Target} {points : ℕ → Base} {point : Base}
    (left : Jets seq limit points point) (right : Jets other next points point) :
    Jets (fun index => seq index - other index) (limit - next) points point := by
  have diff₂ {one two : Base → Target} {base : Base} (ho : ContDiffAt ℝ ∞ one base) (ht : ContDiffAt ℝ ∞ two base)
      (first second : Base) : hessian (one - two) base first second = hessian one base first second - hessian two base first second := by
    have eqn := DFunLike.congr_fun (iteratedFDeriv_sub_apply (i := 2) (ho.of_le (by simp)) (ht.of_le (by simp))) ![first, second]
    simpa only [sub_apply, iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one] using eqn
  refine ⟨left.smooth.sub right.smooth, ?_, left.values.sub right.values, ?_, ?_⟩
  · filter_upwards [left.eventually_smooth, right.eventually_smooth] with index hi ho using hi.sub ho
  · intro vectors vector hv
    rw [differential, fderiv_sub (left.smooth.differentiableAt (by simp)) (right.smooth.differentiableAt (by simp))]
    apply ((left.first hv).sub (right.first hv)).congr'
    filter_upwards [left.eventually_smooth, right.eventually_smooth] with index hi ho
    exact (DFunLike.congr_fun (fderiv_sub (hi.differentiableAt (by simp)) (ho.differentiableAt (by simp))) _).symm
  · intro first second one two hf hs
    rw [diff₂ left.smooth right.smooth]
    apply ((left.second hf hs).sub (right.second hf hs)).congr'
    filter_upwards [left.eventually_smooth, right.eventually_smooth] with index hi ho using (diff₂ hi ho _ _).symm

theorem of_window {dim : ℕ} {charts : ℕ → FoldedGateSheetLimits.SheetMap dim} {chart : FoldedGateSheetLimits.SheetMap dim}
    {points : ℕ → Vec (dim + 4)} {point : Vec (dim + 4)} (site : point ∈ closedBall 0 1)
    (position : Tendsto points atTop (𝓝 point)) (regular : ContDiffOn ℝ ∞ chart (ball 0 2))
    (chartsReg : ∀ᶠ index in atTop, ContDiffOn ℝ ∞ (charts index) (ball 0 2))
    (conv : ∀ order : ℕ, TendstoUniformlyOn (fun index => iteratedFDeriv ℝ order (charts index)) (iteratedFDeriv ℝ order chart)
      atTop (closedBall 0 (3 / 2 : ℝ))) : Jets charts chart points point := by
  have inside : point ∈ ball 0 (3 / 2 : ℝ) := closedBall_subset_ball (by norm_num) site
  have inner : ∀ᶠ index in atTop, points index ∈ ball 0 (3 / 2 : ℝ) := position.eventually (isOpen_ball.mem_nhds inside)
  have small : ball (0 : Vec (dim + 4)) (3 / 2 : ℝ) ⊆ ball 0 2 := ball_subset_ball (by norm_num)
  have smooth := regular.contDiffAt (isOpen_ball.mem_nhds (small inside))
  have jets (order : ℕ) : Tendsto (fun index => iteratedFDeriv ℝ order (charts index) (points index)) atTop (𝓝 (iteratedFDeriv ℝ order chart point)) := by
    have limit := (smooth.continuousAt_iteratedFDeriv (k := order) (by simp)).tendsto.comp position
    apply Metric.tendsto_nhds.mpr
    intro epsilon hp
    filter_upwards [inner, Metric.tendsto_nhds.mp limit (epsilon / 2) (by positivity),
      Metric.tendstoUniformlyOn_iff.mp (conv order) (epsilon / 2) (by positivity)] with index mem close bound
    have sample := bound _ (ball_subset_closedBall mem)
    rw [dist_comm] at sample
    exact (dist_triangle _ (iteratedFDeriv ℝ order chart (points index)) _).trans_lt (by dsimp only [comp_apply] at close; linarith)
  have evaluate {order : ℕ} {vectors : ℕ → Fin order → Vec (dim + 4)} {vector : Fin order → Vec (dim + 4)}
      (hv : Tendsto vectors atTop (𝓝 vector)) := (jets order).eval hv
  refine ⟨smooth, ?_, ?_, ?_, ?_⟩
  · filter_upwards [inner, chartsReg] with index mem reg using reg.contDiffAt (isOpen_ball.mem_nhds (small mem))
  · simpa only [comp_def, iteratedFDeriv_zero_apply] using evaluate (order := 0) (vector := fun _ => 0) tendsto_const_nhds
  · intro vectors vector hv
    have all : Tendsto (fun index => fun _ : Fin 1 => vectors index) atTop (𝓝 (fun _ => vector)) := tendsto_pi_nhds.mpr fun _ => hv
    simpa only [comp_def, iteratedFDeriv_one_apply] using evaluate all
  · intro left right one two hl hr
    have all : Tendsto (fun index => ![left index, right index]) atTop (𝓝 ![one, two]) :=
      tendsto_pi_nhds.mpr fun index => by fin_cases index <;> first | exact hl | exact hr
    simpa only [comp_def, iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one] using evaluate all

end Cartan.FoldedSheetJetConvergence
