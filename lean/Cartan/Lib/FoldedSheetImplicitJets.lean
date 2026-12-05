import Cartan.Lib.FoldedSheetJetConvergence

noncomputable section

open Set Filter Function Topology
open scoped ContDiff

namespace Cartan.FoldedSheetImplicitJets

open FoldedSheetJetConvergence

variable {Base : Type} [NormedAddCommGroup Base] [NormedSpace ℝ Base]

def graph (height : Base → ℝ) (point : Base) := (point, height point)

theorem graph_first {height : Base → ℝ} {point : Base} (smooth : ContDiffAt ℝ ∞ height point) (vec : Base) :
    differential (graph height) point vec = (vec, differential height point vec) :=
  DFunLike.congr_fun (((hasFDerivAt_id point).prodMk (smooth.differentiableAt (by simp)).hasFDerivAt).fderiv) vec

theorem graph_second {height : Base → ℝ} {point : Base} (smooth : ContDiffAt ℝ ∞ height point) (left right : Base) :
    hessian (graph height) point left right = (0, hessian height point left right) := by
  let first := ContinuousLinearMap.fst ℝ Base ℝ
  let second := ContinuousLinearMap.snd ℝ Base ℝ
  have reg : ContDiffAt ℝ ∞ (graph height) point := contDiffAt_id.prodMk smooth
  have leftEq := hessian_comp reg first.contDiff.contDiffAt left right
  have rightEq := hessian_comp reg second.contDiff.contDiffAt left right
  have linHess {Dom Cod : Type} [NormedAddCommGroup Dom] [NormedSpace ℝ Dom] [NormedAddCommGroup Cod]
      [NormedSpace ℝ Cod] (lin : Dom →L[ℝ] Cod) (base one two : Dom) : hessian (fun x => lin x) base one two = 0 := by
    unfold hessian
    rw [show fderiv ℝ (fun x => lin x) = (fun _ => lin) from funext fun _ => lin.fderiv]
    simp
  have firstZero : hessian (first ∘ graph height) point left right = 0 := by
    unfold hessian
    change fderiv ℝ (fderiv ℝ (id : Base → Base)) point left right = 0
    rw [show fderiv ℝ (id : Base → Base) = (fun _ => ContinuousLinearMap.id ℝ Base) from funext fun _ => fderiv_id]
    simp
  apply Prod.ext
  · rw [linHess, add_zero, differential, first.fderiv] at leftEq
    exact leftEq.symm.trans firstZero
  · rw [linHess, add_zero, differential, second.fderiv] at rightEq
    exact rightEq.symm

theorem Jets.graph {seq : ℕ → Base → ℝ} {limit : Base → ℝ} {points : ℕ → Base} {point : Base}
    (jet : Jets seq limit points point) (position : Tendsto points atTop (𝓝 point)) :
    Jets (fun index => graph (seq index)) (graph limit) points point := by
  refine ⟨contDiffAt_id.prodMk jet.smooth, jet.eventually_smooth.mono (fun _ hs => contDiffAt_id.prodMk hs),
    position.prodMk_nhds jet.values, ?_, ?_⟩
  · intro vec target hv
    rw [graph_first jet.smooth]
    apply (hv.prodMk_nhds (jet.first hv)).congr'
    filter_upwards [jet.eventually_smooth] with index hs using (graph_first hs _).symm
  · intro left right one two hl hr
    rw [graph_second jet.smooth]
    apply (tendsto_const_nhds.prodMk_nhds (jet.second hl hr)).congr'
    filter_upwards [jet.eventually_smooth] with index hs using (graph_second hs _ _).symm

private theorem decompose (lin : Base × ℝ →L[ℝ] ℝ) (vec : Base) (amount : ℝ) :
    lin (vec, amount) = lin (vec, 0) + amount * lin (0, 1) := by
  rw [← smul_eq_mul, ← map_smul, ← map_add]
  congr 1
  simp

private theorem zero_first {height : Base → ℝ} {eqn : Base × ℝ → ℝ} {point : Base}
    (smooth : ContDiffAt ℝ ∞ height point) (regular : ContDiffAt ℝ ∞ eqn (graph height point))
    (zero : eqn ∘ graph height =ᶠ[𝓝 point] (fun _ => 0)) (vec : Base)
    (transverse : differential eqn (graph height point) (0,1) ≠ 0) :
    differential height point vec = -differential eqn (graph height point) (vec,0) / differential eqn (graph height point) (0,1) := by
  have hd : ContDiffAt ℝ ∞ (graph height) point := contDiffAt_id.prodMk smooth
  have ident := DFunLike.congr_fun (zero.fderiv_eq (𝕜 := ℝ)) vec
  rw [fderiv_comp point (regular.differentiableAt (by simp)) (hd.differentiableAt (by simp)), fderiv_fun_const] at ident
  change differential eqn _ (differential (graph height) point vec) = 0 at ident
  rw [graph_first smooth, decompose] at ident
  exact (eq_div_iff transverse).mpr (by linarith)

private theorem zero_second {height : Base → ℝ} {eqn : Base × ℝ → ℝ} {point : Base}
    (smooth : ContDiffAt ℝ ∞ height point) (regular : ContDiffAt ℝ ∞ eqn (graph height point))
    (zero : eqn ∘ graph height =ᶠ[𝓝 point] (fun _ => 0)) (left right : Base)
    (transverse : differential eqn (graph height point) (0,1) ≠ 0) :
    hessian height point left right = -hessian eqn (graph height point) (left, differential height point left)
      (right, differential height point right) / differential eqn (graph height point) (0,1) := by
  have hd : ContDiffAt ℝ ∞ (graph height) point := contDiffAt_id.prodMk smooth
  have ident : hessian (eqn ∘ graph height) point left right = 0 := by
    unfold hessian
    rw [zero.fderiv.fderiv_eq]
    simp
  rw [hessian_comp hd regular, graph_second smooth, graph_first smooth, graph_first smooth, decompose] at ident
  have z : differential eqn (graph height point) (0,0) = 0 := (differential eqn (graph height point)).map_zero
  rw [z, zero_add] at ident
  exact (eq_div_iff transverse).mpr (by linarith)

theorem smooth_implicit [CompleteSpace Base] {height : Base → ℝ} {point : Base} {eqn : Base × ℝ → ℝ}
    (cont : ContinuousAt height point) (regular : ContDiffAt ℝ ∞ eqn (graph height point))
    (zero : eqn ∘ graph height =ᶠ[𝓝 point] (fun _ => 0))
    (transverse : differential eqn (graph height point) (0,1) ≠ 0) : ContDiffAt ℝ ∞ height point := by
  let part := differential eqn (graph height point) ∘L ContinuousLinearMap.inr ℝ Base ℝ
  have along : HasFDerivAt (fun amount => eqn (point, amount)) part (height point) :=
    (regular.differentiableAt (by simp)).hasFDerivAt.comp (f := fun a : ℝ => (point, a)) (height point) (hasFDerivAt_prodMk_right ..)
  have nz : deriv (fun amount => eqn (point, amount)) (height point) ≠ 0 := by rw [along.hasDerivAt.deriv]; exact transverse
  have inv : part.IsInvertible := ⟨_, (along.differentiableAt.hasDerivAt.hasFDerivAt_equiv nz).unique along⟩
  have graphCont : ContinuousAt (graph height) point := continuousAt_id.prodMk cont
  apply (regular.contDiffAt_implicitFunction (by simp) inv).congr_of_eventuallyEq
  filter_upwards [graphCont.tendsto.eventually (regular.eventually_apply_eq_iff_implicitFunction (by simp) inv), zero]
    with other unique value using (unique.mp (value.trans zero.self_of_nhds.symm)).symm

theorem implicit_jets {heights : ℕ → Base → ℝ} {height : Base → ℝ} {point : Base}
    {equations : ℕ → Base × ℝ → ℝ} {eqn : Base × ℝ → ℝ}
    (regular : ∀ᶠ index in atTop, ContDiffAt ℝ ∞ (heights index) point) (smooth : ContDiffAt ℝ ∞ height point)
    (value : Tendsto (fun index => heights index point) atTop (𝓝 (height point)))
    (jets : Jets equations eqn (fun index => graph (heights index) point) (graph height point))
    (zero : eqn ∘ graph height =ᶠ[𝓝 point] (fun _ => 0))
    (zeros : ∀ᶠ index in atTop, equations index ∘ graph (heights index) =ᶠ[𝓝 point] (fun _ => 0))
    (transverse : differential eqn (graph height point) (0,1) ≠ 0) :
    Jets heights height (fun _ => point) point := by
  have vert := jets.first (tendsto_const_nhds (x := ((0 : Base), (1 : ℝ))))
  have nz := vert.eventually_ne transverse
  have first {vec : ℕ → Base} {target : Base} (hv : Tendsto vec atTop (𝓝 target)) :
      Tendsto (fun index => differential (heights index) point (vec index)) atTop (𝓝 (differential height point target)) := by
    rw [zero_first smooth jets.smooth zero target transverse]
    apply ((jets.first (hv.prodMk_nhds (tendsto_const_nhds (x := (0 : ℝ))))).neg.div vert transverse).congr'
    filter_upwards [regular, jets.eventually_smooth, zeros, nz] with index hi ho hz hn using (zero_first hi ho hz _ hn).symm
  refine ⟨smooth, regular, value, fun hv => first hv, ?_⟩
  intro left right one two hl hr
  rw [zero_second smooth jets.smooth zero one two transverse]
  apply ((jets.second (hl.prodMk_nhds (first hl)) (hr.prodMk_nhds (first hr))).neg.div vert transverse).congr'
  filter_upwards [regular, jets.eventually_smooth, zeros, nz] with index hi ho hz hn using (zero_second hi ho hz _ _ hn).symm

end Cartan.FoldedSheetImplicitJets
