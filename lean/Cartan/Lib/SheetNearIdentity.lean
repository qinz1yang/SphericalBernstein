import Cartan.Lib.SheetInverseConvergence
import Cartan.Lib.SheetLocalJetLimits
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section

open Filter Set Topology Metric
open scoped ContDiff NNReal

namespace Cartan.SheetJetConvergence

variable {Index Base : Type*} [NormedAddCommGroup Base] [NormedSpace ℝ Base]
  [Nontrivial Base] [ProperSpace Base] {along : Filter Index}

theorem inverse_on_inner_ball {family : Index → Base → Base} {center : Base} {radius : ℝ}
    (positive : 0 < radius) (converges : ∀ point ∈ closedBall center radius,
      ConvergesAt along family id point) :
    ∃ back : Index → Base → Base,
      (∀ᶠ index in along, ∀ query ∈ ball center radius, back index (family index query) = query) ∧
      (∀ᶠ index in along, ∀ query ∈ ball center (radius / 8),
        back index query ∈ ball center radius ∧ family index (back index query) = query) ∧
      ∀ query ∈ ball center (radius / 8), ConvergesAt along back id query := by
  classical
  let linear := ContinuousLinearEquiv.refl ℝ Base
  let half : ℝ≥0 := 1 / 2
  have linearNorm : ‖(linear.symm : Base →L[ℝ] Base)‖₊ = 1 := ContinuousLinearMap.nnnorm_id
  have small : Subsingleton Base ∨ half < ‖(linear.symm : Base →L[ℝ] Base)‖₊⁻¹ :=
    Or.inr (by rw [linearNorm]; norm_num [half])
  have good : ∀ᶠ index in along, ∀ base ∈ closedBall center radius,
      ContDiffAt ℝ ∞ (family index) base ∧ (fderiv ℝ (family index) base).IsInvertible ∧
      ‖fderiv ℝ (family index) base - (linear : Base →L[ℝ] Base)‖ < 1 / 2 := by
    apply eventually_on_compact (isCompact_closedBall _ _)
    intro base member
    have conv := converges base member
    have rate := (conv.jets 1).fderiv.values
    rw [fderiv_id] at rate
    have near := Metric.tendsto_nhds.mp rate (1/2) (by norm_num)
    simp only [dist_eq_norm] at near
    have invert : ((linear : Base →L[ℝ] Base)).IsInvertible := ⟨linear, rfl⟩
    exact conv.smooth.and ((rate.eventually invert.eventually_nhds).and near)
  let approx := fun index => ApproximatesLinearOn (family index) (linear : Base →L[ℝ] Base)
    (ball center radius) half
  have approximate : ∀ᶠ index in along, approx index := by
    filter_upwards [good] with index bound
    intro left hl right hr
    exact Convex.norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ)
      (fun base hb => (bound base (ball_subset_closedBall hb)).1.differentiableAt (by simp))
      (fun base hb => (bound base (ball_subset_closedBall hb)).2.2.le) (convex_ball center radius) hr hl
  let maps := fun index => if valid : approx index then
    valid.toOpenPartialHomeomorph (family index) (ball center radius) small isOpen_ball
    else OpenPartialHomeomorph.refl Base
  have mapData : ∀ᶠ index in along, (⇑(maps index) = family index) ∧
      (maps index).source = ball center radius ∧ ball center (radius / 8) ⊆ (maps index).target ∧
      ∀ left ∈ ball center radius, ∀ right ∈ ball center radius,
        dist left right ≤ 2 * dist (family index left) (family index right) := by
    have conv := (converges center (mem_closedBall_self positive.le)).values.comp
      (tendsto_id.prodMk (tendsto_const_nhds (x := center)))
    have near := Metric.tendsto_nhds.mp conv (radius / 8) (by positivity)
    filter_upwards [approximate, near] with index approxIndex centerClose
    dsimp only [maps]
    rw [dite_eq_left approxIndex]
    refine ⟨rfl, rfl, ?_, ?_⟩
    · have covers := approxIndex.closedBall_subset_target small isOpen_ball (b := center)
        (show 0 ≤ radius / 2 by positivity) (closedBall_subset_ball (by linarith))
      apply Subset.trans _ covers
      intro query member
      rw [mem_closedBall, linearNorm]
      change dist (family index center) center < radius / 8 at centerClose
      have bound := (dist_triangle_right query (family index center) center).trans_lt
        (add_lt_add (mem_ball.mp member) centerClose)
      norm_num [half]; linarith
    · intro left hl right hr
      have bound := antilipschitzWith_iff_le_mul_dist.mp (approxIndex.antilipschitz small)
        ⟨left, hl⟩ ⟨right, hr⟩
      norm_num [linearNorm, half, Set.domRestrict, NNReal.coe_sub (by norm_num : (1/2 : ℝ≥0) ≤ 1)] at bound
      exact bound
  let back := fun index => ⇑(maps index).symm
  refine ⟨back, ?_, ?_, ?_⟩
  · filter_upwards [mapData] with index data query member
    rw [← data.1]
    exact (maps index).left_inv (data.2.1.symm ▸ member)
  · filter_upwards [mapData] with index data query member
    refine ⟨data.2.1 ▸ (maps index).map_target (data.2.2.1 member), ?_⟩
    rw [← data.1]
    exact (maps index).right_inv (data.2.2.1 member)
  · intro query inside
    have inSource : query ∈ ball center radius := ball_subset_ball (by linarith) inside
    have conv := converges query (ball_subset_closedBall inSource)
    have near : ∀ᶠ sample : Index × Base in along ×ˢ 𝓝 query, sample.2 ∈ ball center (radius/8) :=
      tendsto_snd.eventually (isOpen_ball.mem_nhds inside)
    have late := (tendsto_fst (g := 𝓝 query)).eventually mapData
    have target := (near.and late).mono fun sample data => data.2.2.2.1 data.1
    have nearQuery : Tendsto (fun sample : Index × Base => family sample.1 query)
        (along ×ˢ 𝓝 query) (𝓝 query) := conv.values.comp (tendsto_fst.prodMk (tendsto_const_nhds (x := query)))
    have values : Tendsto (fun sample : Index × Base => back sample.1 sample.2)
        (along ×ˢ 𝓝 query) (𝓝 query) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero' (.of_forall fun _ => dist_nonneg)
        (g := fun sample : Index × Base => 2 * dist sample.2 (family sample.1 query)) ?_ ?_
      · filter_upwards [late, target] with sample data mem
        have preimage := (maps sample.1).map_target mem
        rw [data.2.1] at preimage
        have bound := data.2.2.2 _ preimage query inSource
        rw [← data.1, (maps sample.1).right_inv mem, data.1] at bound
        exact bound
      · simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul (tendsto_snd.dist nearQuery)
    have recover := tendsto_fst.prodMk values
    have regular := recover.eventually conv.smooth
    have rate := ((conv.jets 1).reindex recover).fderiv.values
    rw [fderiv_id] at rate
    have inv : (ContinuousLinearMap.id ℝ Base).IsInvertible := ⟨linear, rfl⟩
    have invert := rate.eventually inv.eventually_nhds
    refine ⟨contDiffAt_id, ?_, fun order => ?_⟩
    · filter_upwards [late, target, regular, invert] with sample data mem smooth invRate
      obtain ⟨equiv, heq⟩ := invRate
      apply (maps sample.1).contDiffAt_symm (f₀' := equiv) mem
      · rw [data.1, heq]
        exact (smooth.differentiableAt (by simp)).hasFDerivAt
      · rwa [data.1]
    · apply jetsThrough_local_inverses (limit := OpenPartialHomeomorph.refl Base)
        (changes := fun sample : Index × Base => maps sample.1) (samples := Prod.snd)
        (by trivial) contDiffAt_id (by simpa using inv) _ values _ order
      · filter_upwards [late, target, regular] with sample data mem smooth
        exact ⟨mem, data.1.symm ▸ smooth⟩
      · intro degree
        apply ((conv.jets degree).reindex recover).congr_germs _ (.refl _ _)
        exact late.mono fun _ data => Filter.EventuallyEq.of_eq data.1.symm

end Cartan.SheetJetConvergence
