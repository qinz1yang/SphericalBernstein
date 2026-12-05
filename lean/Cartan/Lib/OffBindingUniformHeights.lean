import Cartan.Lib.OffBindingGraphBoxes
import Cartan.Lib.OffBindingRayRadial
import Cartan.Lib.OffBindingPhysicalAxes
import Cartan.Lib.FoldedSourceDirectionLabel

noncomputable section

open Set Filter Topology Metric
open scoped ContDiff

namespace Cartan.OffBindingUniformHeights

open FoldedDoubledRayAtlas OffBindingGraphBoxes SharpContinuation AngularCylinder OffBindingPhysicalAxes

def scale : ℝ := 2 ^ 23

theorem scale_pos : 0 < scale := by norm_num [scale]

def graphHeight {dim : ℕ} (axis : Vec (dim+4) → Vec dim) (input : Vec (dim+4) → Vec 5)
    (lift : Point 5 → ℝ) (base : Vec (dim+4)) := scale * lift (clock (axis base), input base)

theorem smooth_height {dim : ℕ} (pos : 1 ≤ dim) {axis : Vec (dim+4) → Vec dim} {input : Vec (dim+4) → Vec 5}
    (axReg : ContDiff ℝ ∞ axis) (inReg : ContDiff ℝ ∞ input) (unit : ∀ base, ‖input base‖ = 1)
    {param : ℝ} {height : Field ℝ} {lift : Point 5 → ℝ} (values : HeightValues param height lift)
    (reg : ContDiffOn ℝ ∞ lift puncturedBase) : ContDiff ℝ ∞ (graphHeight axis input lift) := by
  apply contDiff_iff_contDiffAt.mpr
  intro base
  have nz : input base ≠ 0 := norm_ne_zero_iff.mp ((unit base).trans_ne one_ne_zero)
  have near : ∀ᶠ pt in 𝓝 (clock (axis base), input base), pt ∈ puncturedBase := FoldedLiftedGraphSamples.punctured_open.mem_nhds nz
  have smooth := OffBindingRayRadial.smooth_clock pos lift (axis := axis base) (base := input base)
    (near.mono fun _ hp => reg.contDiffAt (FoldedLiftedGraphSamples.punctured_open.mem_nhds hp))
    (Eventually.of_forall fun pt => values.even pt)
  exact contDiffAt_const.mul (smooth.comp base (f := fun x => (axis x, input x)) (axReg.contDiffAt.prodMk inReg.contDiffAt))

private theorem extension_reads {param top : ℝ} (hp : 0 < param) (ht : 0 < top) {height : Field ℝ}
    {lift : Point 5 → ℝ} (vals : HeightValues param height lift) (lip : LocallyLipschitzOn puncturedBase lift)
    {field : ℝ × ℝ → ℝ} (cont : Continuous field)
    (agree : EqOn (fun site : ℝ × ℝ => height (Real.log site.1) site.2) field (Ioo 0 top ×ˢ labels))
    {angle : Vec 5 → ℝ} (reads : ∀ lab ∈ labels, ∀ rot, angle (sourceDirection rot lab) = lab)
    {input : Vec 5} (unit : ‖input‖ = 1) {radius : ℝ} (hr : radius ∈ Icc 0 top) :
    lift (Real.arsinh (radius / √param), input) = field (radius, angle input) := by
  obtain ⟨label, valid, rot, eqn⟩ := FoldedSlabChartRayLaws.direction_presentation unit
  change input = sourceDirection rot label at eqn
  have nz := norm_ne_zero_iff.mp (unit.trans_ne one_ne_zero)
  have lhs : Continuous (fun rad : ℝ => lift (Real.arsinh (rad / √param),input)) :=
    lip.continuousOn.comp_continuous ((Real.continuous_arsinh.comp (continuous_id.div_const _)).prodMk continuous_const) (fun _ => nz)
  have rhs := cont.comp (continuous_id.prodMk (continuous_const (y := angle input)))
  have eqOn : EqOn (fun rad : ℝ => lift (Real.arsinh (rad / √param),input)) (fun rad => field (rad, angle input)) (Ioo 0 top) := by
    intro rad inside
    have clockId : |Real.arsinh (rad / √param)| = stripTime param (Real.exp (Real.log rad)) := by
      rw [Real.exp_log inside.1, stripTime, ite_eq_right hp.ne', abs_of_nonneg (Real.arsinh_nonneg_iff.mpr (div_nonneg inside.1.le (Real.sqrt_nonneg _)))]
    obtain eqVal := vals.regular (Real.log rad) label valid rot _ clockId 1 zero_lt_one
    rw [one_smul, ← eqn] at eqVal
    change lift _ = field _
    rw [eqVal, show angle input = label from eqn ▸ reads _ valid rot]
    exact agree (show (rad,label) ∈ Ioo 0 top ×ˢ labels from ⟨inside,valid⟩)
  exact eqOn.closure lhs rhs (by rwa [closure_Ioo ht.ne])

theorem common_slope {dim : ℕ} {param : ℝ} (hp : 0 < param) {axis : Vec (dim+4) → Vec dim}
    {input : Vec (dim+4) → Vec 5} (axReg : ContDiff ℝ ∞ axis) (inReg : ContDiff ℝ ∞ input)
    (unit : ∀ base, ‖input base‖ = 1) {heights : ℕ → Field ℝ} {lifts : ℕ → Point 5 → ℝ}
    (values : ∀ idx, HeightValues param (heights idx) (lifts idx)) (lip : ∀ idx, LocallyLipschitzOn puncturedBase (lifts idx))
    (control : ∀ top : ℝ, 0 < top → ∃ bound, ∀ idx, RadiusLabelBound top bound (heights idx)) :
    ∃ bound : ℝ, ∀ idx, ∀ base ∈ ball 0 3, ‖gradient (graphHeight axis input (lifts idx)) base‖ ≤ bound := by
  let scaled := fun x => √param • axis x
  have scaledReg : ContDiff ℝ ∞ scaled := axReg.const_smul _
  let compact := closedBall (0 : Vec (dim+4)) 3
  have compactSet : IsCompact compact := isCompact_closedBall ..
  obtain ⟨radMax, radiusBound⟩ := compactSet.bddAbove_image scaledReg.continuous.norm.continuousOn
  let top := |radMax| + 1
  have ht : 0 < top := by dsimp [top]; positivity
  obtain ⟨constant, constants⟩ := control top ht
  obtain ⟨angle, angleLip, _, reads⟩ := FoldedSourceDirectionLabel.exists_label
  obtain ⟨axK, axLip⟩ := scaledReg.contDiffOn.exists_lipschitzOnWith (by simp) (convex_closedBall ..) compactSet
  obtain ⟨inK, inLip⟩ := inReg.contDiffOn.exists_lipschitzOnWith (by simp) (convex_closedBall ..) compactSet
  let args := fun x => (‖scaled x‖, angle (input x))
  have argsLip : LipschitzOnWith _ args compact := (lipschitzWith_one_norm.comp_lipschitzOnWith axLip).prodMk
    (angleLip.comp_lipschitzOnWith inLip)
  let expand : ℝ →L[ℝ] ℝ := scale • ContinuousLinearMap.id ℝ ℝ
  refine ⟨(‖expand‖₊ * (constant * max (1 * axK) (2 * inK)) : NNReal), ?_⟩
  intro idx base member
  obtain ⟨field, fieldLip, agree⟩ := (constants idx).extend_real
  have estimate := expand.lipschitzWith.comp_lipschitzOnWith (fieldLip.comp_lipschitzOnWith argsLip)
  have eqOn : EqOn (expand ∘ field ∘ args) (graphHeight axis input (lifts idx)) compact := by
    intro x inside
    have size : ‖scaled x‖ = √param * ‖axis x‖ := by simp [scaled, norm_smul, abs_of_nonneg (Real.sqrt_nonneg param)]
    have hr : ‖scaled x‖ ∈ Icc 0 top := ⟨norm_nonneg _, (radiusBound (mem_image_of_mem _ inside)).trans (by dsimp [top]; linarith [le_abs_self radMax])⟩
    have eqn := extension_reads hp ht (values idx) (lip idx) fieldLip.continuous agree reads (unit x) hr
    rw [size, mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hp).ne'] at eqn
    change scale * field (‖scaled x‖,angle (input x)) = _
    rw [size]
    exact congrArg (fun value => scale * value) eqn.symm
  have near : compact ∈ 𝓝 base := mem_of_superset (isOpen_ball.mem_nhds member) ball_subset_closedBall
  have bound : LipschitzOnWith (‖expand‖₊ * (constant * max (1 * axK) (2 * inK)))
      (graphHeight axis input (lifts idx)) compact := by
    intro left hl right hr
    rw [← eqOn hl, ← eqOn hr]
    exact estimate hl hr
  simpa only [gradient, LinearIsometryEquiv.norm_map] using norm_fderiv_le_of_lipschitzOn (𝕜 := ℝ) near bound

end Cartan.OffBindingUniformHeights
