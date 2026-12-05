import Cartan.Lib.PhysicalJetLinearization
import Cartan.Lib.EllipticInteriorRegularity

noncomputable section

open Set Metric InnerProductSpace
open scoped Topology

namespace Cartan.SchauderCompactJetPullback

open DivergenceJets EllipticRegularity

variable {dim : ℕ} {exponent bound : ℝ} {graph : Space dim → ℝ}

def jetBox (dim : ℕ) (height slope : ℝ) : Set (Jet dim) :=
  closedBall 0 2 ×ˢ Icc (-height) height ×ˢ closedBall 0 slope

theorem compact_jetBox (height slope : ℝ) : IsCompact (jetBox dim height slope) :=
  (isCompact_closedBall ..).prod (isCompact_Icc.prod (isCompact_closedBall ..))

theorem firstJet_mem {height : ℝ} (control : HolderJetBound (ball 0 2) 1 exponent bound graph)
    (strip : ∀ point ∈ ball (0 : Space dim) 2, |graph point| ≤ height)
    {point : Space dim} (member : point ∈ ball 0 2) : firstJet graph point ∈ jetBox dim height bound := by
  refine ⟨ball_subset_closedBall member, abs_le.mp (strip point member), ?_⟩
  simpa only [firstJet, mem_closedBall, dist_zero_right, norm_iteratedFDeriv_one, norm_fderiv_eq_norm_gradient]
    using control.bounded 1 le_rfl point member

private theorem gradient_sub_bound (control : HolderJetBound (ball 0 2) 1 exponent bound graph)
    {left right : Space dim} (hl : left ∈ ball 0 2) (hr : right ∈ ball 0 2) :
    ‖gradient graph left - gradient graph right‖ ≤ bound * ‖left - right‖ ^ exponent := by
  have diff : ‖gradient graph left - gradient graph right‖ = ‖fderiv ℝ graph left - fderiv ℝ graph right‖ := by
    change ‖(toDual ℝ (Space dim)).symm _ - (toDual ℝ (Space dim)).symm _‖ = _
    rw [← map_sub, LinearIsometryEquiv.norm_map]
  rw [diff]
  have iter (point : Space dim) : iteratedFDeriv ℝ 1 graph point =
      (continuousMultilinearCurryFin1 ℝ (Space dim) ℝ).symm (fderiv ℝ graph point) := by
    ext args
    simp
  simpa only [iter, ← map_sub, LinearIsometryEquiv.norm_map] using control.holder left hl right hr

theorem trace_dist_bound (control : HolderJetBound (ball 0 2) 1 exponent bound graph)
    (positive : 0 < exponent) (power : exponent ≤ 1) (nonnegative : 0 ≤ bound)
    {left right : Space dim} (hl : left ∈ ball 0 2) (hr : right ∈ ball 0 2) :
    dist (firstJet graph left) (firstJet graph right) ≤
      (4 * max 1 bound) * ‖left - right‖ ^ exponent := by
  have dBound : ‖left - right‖ ≤ 4 := by
    have := norm_sub_le left right
    simp only [mem_ball, dist_zero_right] at hl hr
    linarith
  have dPow : ‖left - right‖ ≤ 4 * ‖left - right‖ ^ exponent := by
    by_cases small : ‖left - right‖ ≤ 1
    · linarith [Real.self_le_rpow_of_le_one (norm_nonneg (left-right)) small power,
        Real.rpow_nonneg (norm_nonneg (left-right)) exponent]
    · linarith [Real.one_le_rpow (le_of_not_ge small) positive.le]
  have slopeBound (point : Space dim) (hm : point ∈ ball 0 2) : ‖fderiv ℝ graph point‖ ≤ bound := by
    simpa only [norm_iteratedFDeriv_one] using control.bounded 1 le_rfl point hm
  have valueBound := (convex_ball (0 : Space dim) (2 : ℝ)).norm_image_sub_le_of_norm_fderiv_le
    (fun point hm => (control.regular.contDiffAt (isOpen_ball.mem_nhds hm)).differentiableAt (by decide))
    slopeBound hr hl
  have mulBound : bound * ‖left - right‖ ≤ (4 * max 1 bound) * ‖left - right‖ ^ exponent := by
    calc
      _ ≤ bound * (4 * ‖left - right‖ ^ exponent) := mul_le_mul_of_nonneg_left dPow nonnegative
      _ ≤ _ := by
        nlinarith [mul_le_mul_of_nonneg_right (le_max_right 1 bound) (Real.rpow_nonneg (norm_nonneg (left - right)) exponent)]
  simp only [firstJet, dist_eq_norm, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, max_le_iff]
  refine ⟨dPow.trans ?_, valueBound.trans mulBound, (gradient_sub_bound control hl hr).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (by linarith [le_max_left 1 bound] : 4 ≤ 4 * max 1 bound)
      (Real.rpow_nonneg (norm_nonneg _) _)
  · exact mul_le_mul_of_nonneg_right (by linarith [le_max_right 1 bound, le_max_left 1 bound] : bound ≤ 4 * max 1 bound)
      (Real.rpow_nonneg (norm_nonneg _) _)

variable {Target : Type*} [NormedAddCommGroup Target] [NormedSpace ℝ Target]

theorem uniform_pullback (func : ℝ × Jet dim → Target) (height : ℝ)
    (regular : ∀ pair ∈ Icc (0 : ℝ) 1 ×ˢ jetBox dim height bound, ContDiffAt ℝ 1 func pair)
    (positive : 0 < exponent) (power : exponent ≤ 1) (nonnegative : 0 ≤ bound) :
    ∃ cap : ℝ, 0 ≤ cap ∧ ∀ (time : Icc (0 : ℝ) 1) (graph : Space dim → ℝ),
      HolderJetBound (ball 0 2) 1 exponent bound graph →
      (∀ point ∈ ball (0 : Space dim) 2, |graph point| ≤ height) →
      HolderJetBound (ball 0 2) 0 exponent cap (fun point => func (time, firstJet graph point)) := by
  let domain := Icc (0 : ℝ) 1 ×ˢ jetBox dim height bound
  have compact : IsCompact domain := isCompact_Icc.prod (compact_jetBox ..)
  have loc : LocallyLipschitzOn domain func := by
    intro pair hm
    obtain ⟨constant, region, near, lip⟩ := (regular pair hm).exists_lipschitzOnWith
    exact ⟨constant, region, mem_nhdsWithin_of_mem_nhds near, lip⟩
  obtain ⟨constant, lip⟩ := loc.exists_lipschitzOnWith_of_compact compact
  obtain ⟨size, supBound⟩ := compact.exists_bound_of_continuousOn (f := func) (fun pair hm =>
    (regular pair hm).continuousAt.continuousWithinAt)
  let cap := max size ((constant : ℝ) * (4 * max 1 bound))
  have cpos : 0 ≤ (constant : ℝ) * (4 * max 1 bound) := by positivity
  refine ⟨cap, cpos.trans (le_max_right ..), ?_⟩
  intro time graph control strip
  have member {point} (hm : point ∈ ball (0 : Space dim) 2) : ((time : ℝ), firstJet graph point) ∈ domain :=
    ⟨time.property, firstJet_mem control strip hm⟩
  have continuity : ContinuousOn (fun point => func (time, firstJet graph point)) (ball 0 2) := by
    intro point hm
    have jetReg := contDiffAt_firstJet (order := 0) (control.regular.contDiffAt (isOpen_ball.mem_nhds hm))
    have pairReg : ContinuousAt (fun pos => ((time : ℝ), firstJet graph pos)) point :=
      continuousAt_const.prodMk jetReg.continuousAt
    exact ((regular _ (member hm)).continuousAt.comp (f := fun pos => ((time : ℝ), firstJet graph pos)) pairReg).continuousWithinAt
  refine ⟨contDiffOn_zero.mpr continuity, ?_, ?_⟩
  · intro order ho point hm
    obtain rfl : order = 0 := Nat.eq_zero_of_le_zero ho
    rw [norm_iteratedFDeriv_zero]
    exact (supBound _ (member hm)).trans (le_max_left ..)
  · intro left hl right hr
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, ← map_sub, LinearIsometryEquiv.norm_map]
    have d := lip.dist_le_mul _ (member hl) _ (member hr)
    rw [Prod.dist_eq, dist_self, max_eq_right (dist_nonneg), dist_eq_norm] at d
    calc
      _ ≤ _ := d
      _ ≤ (constant : ℝ) * ((4 * max 1 bound) * ‖left - right‖ ^ exponent) :=
        mul_le_mul_of_nonneg_left (trace_dist_bound control positive power nonnegative hl hr) constant.coe_nonneg
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg (norm_nonneg _) _)

end Cartan.SchauderCompactJetPullback
