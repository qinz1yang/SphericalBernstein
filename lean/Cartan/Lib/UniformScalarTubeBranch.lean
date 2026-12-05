import Cartan.Lib.LocalScalarJetPullback
import Cartan.Lib.ScalarImplicitGraphHessian
import Cartan.Lib.ScalarMonotoneDiskBranch

noncomputable section

open Set Filter Topology Metric
open scoped ContDiff

namespace Cartan.UniformScalarTubeBranch

open ScalarImplicitGraphHessian ScalarMonotoneDiskBranch

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [CompleteSpace E] in
private theorem brackets {field : E × ℝ → ℝ} {base : E} {cap : ℝ} (pos : 0 < cap)
    (reg : ∀ time ∈ Icc (-cap) cap, DifferentiableAt ℝ field (base,time))
    (slope : ∀ time ∈ Icc (-cap) cap, 1/2 ≤ vertical field (base,time))
    (middle : |field (base,0)| < cap/2) : field (base,-cap) < 0 ∧ 0 < field (base,cap) := by
  let line := fun time => field (base,time)
  have slopes (time : ℝ) (ht : time ∈ Icc (-cap) cap) := vertical_deriv (reg _ ht)
  have estimate := (convex_Icc (-cap) cap).mul_sub_le_image_sub_of_le_deriv (f := line)
    (fun time ht => (slopes time ht).continuousAt.continuousWithinAt)
    (fun time ht => (slopes time (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (C := 1/2) (fun time ht => by
      change 1/2 ≤ deriv (fun val => field (base,val)) time
      rw [(slopes time (interior_subset ht)).deriv]
      exact slope time (interior_subset ht))
  have iz : (0 : ℝ) ∈ Icc (-cap) cap := ⟨by linarith, pos.le⟩
  have order : -cap ≤ cap := iz.1.trans iz.2
  have upper := estimate 0 iz cap (right_mem_Icc.mpr order) iz.2
  have lower := estimate (-cap) (left_mem_Icc.mpr order) 0 iz iz.1
  dsimp [line] at upper lower
  obtain ⟨lo, hi⟩ := abs_lt.mp middle
  constructor <;> linarith

theorem common_branch {height : E × ℝ → ℝ} {foot : E × ℝ → F} {carrier : Set F} {region : Set (E × ℝ)}
    (zero : height 0 = 0) (normalized : vertical height 0 = 1)
    (near : ∀ᶠ site in 𝓝 (0 : E × ℝ), ContDiffAt ℝ ∞ height site ∧ ContDiffAt ℝ ∞ foot site ∧
      foot site ∈ carrier ∧ site ∈ region) :
    ∃ width > (0 : ℝ), ∃ cap > (0 : ℝ), ∃ bound > (0 : ℝ), ∃ radius > (0 : ℝ),
      (∀ base ∈ ball (0 : E) width, ∀ time ∈ Icc (-cap) cap, (base,time) ∈ region) ∧
      ∀ field : F → ℝ, ContDiff ℝ ∞ field → (∀ degree ≤ 2, ∀ pos ∈ carrier, ‖iteratedFDeriv ℝ degree field pos‖ < radius) →
      ∃ graph : E → ℝ, ∀ base ∈ ball 0 width, ContDiffAt ℝ ∞ graph base ∧ graph base ∈ Ioo (-cap) cap ∧
        ‖iteratedFDeriv ℝ 2 graph base‖ ≤ bound ∧
        ∀ time ∈ Icc (-cap) cap, height (base,time) = field (foot (base,time)) ↔ time = graph base := by
  obtain ⟨gain, gainPos, pull⟩ := LocalScalarJetPullback.pullback (near.mono fun _ hit => hit.2.1)
  have origin := near.self_of_nhds.1
  obtain ⟨size, sizeOne, jets⟩ := LocalScalarJetPullback.bounded_jets origin
  have slopeCont : ContinuousAt (vertical height) 0 :=
    (origin.fderiv_right (m := 0) (by simp)).continuousAt.clm_apply continuousAt_const
  have positiveNear : ∀ᶠ site in 𝓝 (0 : E × ℝ), 3/4 < vertical height site :=
    slopeCont.eventually (lt_mem_nhds (by rw [normalized]; norm_num))
  obtain ⟨outer, outerPos, controls⟩ := Metric.mem_nhds_iff.mp (((near.and pull).and jets).and positiveNear)
  let cap := outer/2
  have capPos : 0 < cap := by dsimp [cap]; positivity
  have smallAtZero : ∀ᶠ base in 𝓝 (0 : E), |height (base,0)| < cap/8 := by
    have cont := origin.continuousAt.comp (f := fun base : E => (base,(0 : ℝ))) (x := 0)
      (continuousAt_id.prodMk continuousAt_const)
    exact cont.abs.eventually (gt_mem_nhds (by change |height 0| < cap/8; rw [zero, abs_zero]; positivity))
  obtain ⟨innerWidth, innerPos, innerControl⟩ := Metric.mem_nhds_iff.mp smallAtZero
  let width := min innerWidth cap
  let radius := min (cap/8) ((1/4)/gain)
  let sizeBound := size + 1
  have sizePos : 0 < sizeBound := by dsimp [sizeBound]; linarith
  have radiusPos : 0 < radius := lt_min (by positivity) (by positivity)
  have gainSmall : gain * radius ≤ 1/4 := by
    rw [mul_comm]; exact (le_div_iff₀ gainPos).mp (min_le_right ..)
  have outerMem (base : E) (hbase : base ∈ ball 0 width) (time : ℝ) (inside : time ∈ Icc (-cap) cap) :
      (base,time) ∈ ball (0 : E × ℝ) outer := by
    rw [mem_ball_zero_iff] at hbase ⊢
    rw [Prod.norm_def, max_lt_iff, Real.norm_eq_abs]
    have short : cap < outer := by dsimp [cap]; linarith
    exact ⟨(hbase.trans_le (min_le_right ..)).trans short, (abs_le.mpr inside).trans_lt short⟩
  have widthPos : 0 < width := lt_min innerPos capPos
  refine ⟨width, widthPos, cap, capPos, 2 * sizeBound * (1 + 2 * sizeBound) ^ 2, by positivity,
    radius, radiusPos, fun base hbase time inside => (controls (outerMem base hbase time inside)).1.1.1.2.2.2, ?_⟩
  intro field smooth small
  let residual := height - (field ∘ foot)
  have estimates (base : E) (hbase : base ∈ ball 0 width) (time : ℝ) (inside : time ∈ Icc (-cap) cap) :
      ContDiffAt ℝ ∞ residual (base,time) ∧ 1/2 ≤ vertical residual (base,time) ∧
      ‖fderiv ℝ residual (base,time)‖ ≤ sizeBound ∧ ‖iteratedFDeriv ℝ 2 residual (base,time)‖ ≤ sizeBound := by
    obtain ⟨⟨⟨⟨heightReg, footReg, member, _⟩, compEst⟩, first, second⟩, rise⟩ := controls (outerMem base hbase time inside)
    have compReg := smooth.contDiffAt.comp (base,time) footReg
    obtain ⟨grad, hess⟩ := compEst field smooth radius (fun degree le => (small degree le _ member).le)
    have derivEq : fderiv ℝ residual (base,time) = fderiv ℝ height (base,time) - fderiv ℝ (field ∘ foot) (base,time) :=
      ((heightReg.differentiableAt (by simp)).hasFDerivAt.sub (compReg.differentiableAt (by simp)).hasFDerivAt).fderiv
    have hessEq : iteratedFDeriv ℝ 2 residual (base,time) = _ :=
      iteratedFDeriv_sub_apply (heightReg.of_le (by simp) : ContDiffAt ℝ 2 height (base,time)) (compReg.of_le (by simp))
    have perturb := (fderiv ℝ (field ∘ foot) (base,time)).le_opNorm ((0,1) : E × ℝ)
    rw [Prod.norm_def, norm_zero, norm_one, max_eq_right zero_le_one, mul_one, Real.norm_eq_abs] at perturb
    rw [norm_iteratedFDeriv_one] at first
    refine ⟨heightReg.sub compReg, ?_, ?_, ?_⟩
    · unfold vertical at rise ⊢
      rw [derivEq, sub_apply]
      linarith only [rise, le_abs_self (fderiv ℝ (field ∘ foot) (base,time) (0,1)), perturb, grad, gainSmall]
    · rw [derivEq]; dsimp [sizeBound]; linarith only [norm_sub_le (fderiv ℝ height (base,time)) (fderiv ℝ (field ∘ foot) (base,time)), first, grad, gainSmall]
    · rw [hessEq]; dsimp [sizeBound]; linarith only [norm_sub_le (iteratedFDeriv ℝ 2 height (base,time)) (iteratedFDeriv ℝ 2 (field ∘ foot) (base,time)), second, hess, gainSmall]
  have bracket (base : E) (hbase : base ∈ ball 0 width) : residual (base,-cap) < 0 ∧ 0 < residual (base,cap) := by
    apply brackets capPos (fun time inside => (estimates base hbase time inside).1.differentiableAt (by simp))
      (fun time inside => (estimates base hbase time inside).2.1)
    have within := (controls (outerMem base hbase 0 ⟨by linarith, capPos.le⟩)).1.1.1.2.2.1
    have smallHeight := innerControl (ball_subset_ball (min_le_left ..) hbase)
    have smallValue := small 0 (by decide) _ within
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at smallValue
    change |height (base,0)| < cap/8 at smallHeight
    change |height (base,0) - field (foot (base,0))| < cap/2
    linarith only [abs_sub (height (base,0)) (field (foot (base,0))), smallValue, smallHeight,
      show radius ≤ cap/8 from min_le_left .., capPos]
  obtain ⟨graph, rules⟩ := branch_on isOpen_ball capPos (fun base hb time ht => (estimates base hb time ht).1)
    (fun base hb time ht => lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2) (estimates base hb time ht).2.1) bracket
  refine ⟨graph, ?_⟩
  intro base hbase
  obtain ⟨graphReg, interiorRoot, rule⟩ := rules base hbase
  have zeroNear : (fun arg => residual (arg,graph arg)) =ᶠ[𝓝 base] fun _ => 0 := by
    filter_upwards [isOpen_ball.mem_nhds hbase] with arg harg
    exact ((rules arg harg).2.2 _ (Ioo_subset_Icc_self (rules arg harg).2.1)).mpr rfl
  obtain ⟨sr, rise, first, second⟩ := estimates base hbase _ (Ioo_subset_Icc_self interiorRoot)
  refine ⟨graphReg, interiorRoot, hessian_bound (sr.of_le (by simp)) (graphReg.of_le (by simp)) zeroNear rise first second, ?_⟩
  intro time inside
  exact sub_eq_zero.symm.trans (rule time inside)

end Cartan.UniformScalarTubeBranch
