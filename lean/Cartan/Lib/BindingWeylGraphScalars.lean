import Cartan.Lib.BindingWeylSignedJets

noncomputable section

open Set Filter Metric
open scoped ContDiff Topology

namespace Cartan.BindingWeylGraphScalars

open BindingDiagonalTrace BindingWeylGenerators BindingWeylSignedJets

theorem extend_scalar {radius : ℝ} (positive : 0 < radius) (odd : Bool) (field : Disk → ℝ)
    (smooth : ContDiffOn ℝ ∞ field (ball 0 radius))
    (symm : ∀ point, ‖point‖ < radius → ∀ perm, field (permute perm point) = field point)
    (neg : ∀ point, ‖point‖ < radius → field (-point) = sign odd * field point) :
    ∃ extension : Scalar odd, ∀ point, ‖point‖ < radius / 4 → extension point = field point := by
  let den := (radius / 2) ^ 2 - (radius / 4) ^ 2
  have hd : 0 < den := by dsimp [den]; nlinarith [sq_pos_of_pos positive]
  let cutoff := fun point : Disk => Real.smoothTransition (((radius / 2) ^ 2 - ‖point‖ ^ 2) / den)
  have hcut : ContDiff ℝ ∞ cutoff := Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _)
  have zero (point : Disk) (large : radius / 2 ≤ ‖point‖) : cutoff point = 0 := by
    apply Real.smoothTransition.zero_of_nonpos
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by gcongr)) hd.le
  have one (point : Disk) (small : ‖point‖ < radius / 4) : cutoff point = 1 := by
    apply Real.smoothTransition.one_of_one_le
    rw [le_div_iff₀ hd, one_mul]; dsimp [den]; gcongr
  let extension := fun point => cutoff point * field point
  have sm : ContDiff ℝ ∞ extension := by
    apply contDiff_iff_contDiffAt.mpr; intro point
    by_cases small : ‖point‖ < radius
    · exact hcut.contDiffAt.mul ((smooth.contDiffAt (isOpen_ball.mem_nhds (by simpa using small))))
    · have outside : radius / 2 < ‖point‖ := by linarith [not_lt.mp small]
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [(continuous_norm.tendsto point).eventually (lt_mem_nhds outside)] with arg ha
      simp [extension, zero arg (le_of_lt ha)]
  refine ⟨⟨extension, sm, ?_, ?_⟩, ?_⟩
  · intro perm point
    by_cases small : ‖point‖ < radius
    · simp [extension, cutoff, norm_permute, symm point small]
    · have hl : radius / 2 ≤ ‖point‖ := by linarith [not_lt.mp small]
      simp [extension, zero point hl, zero (permute perm point) (by rwa [norm_permute])]
  · intro point
    by_cases small : ‖point‖ < radius
    · simp [extension, cutoff, neg point small]; ring
    · have hl : radius / 2 ≤ ‖point‖ := by linarith [not_lt.mp small]
      simp [extension, zero point hl, zero _ (by rwa [norm_neg])]
  · intro point small; change cutoff point * field point = _; rw [one point small, one_mul]

theorem graph_scalars {radius : ℝ} {height : Disk → ℝ} (positive : 0 < radius)
    (signed : SignedScalar radius height) :
    ∃ width > (0 : ℝ), ∃ axial : Scalar false, ∃ graphHeight : Scalar true,
      ∀ point, ‖point‖ < width → axial point = √(1 - ‖point‖ ^ 2 - height point ^ 2) ∧ graphHeight point = height point := by
  have atZero : ‖(0 : Disk)‖ < radius := by simpa
  have hz := (signed.2 0 atZero).2
  rw [neg_zero] at hz
  have zeroHeight : height 0 = 0 := by linarith
  let arg := fun point : Disk => 1 - ‖point‖ ^ 2 - height point ^ 2
  have hcont : ContinuousAt arg 0 :=
    (continuousAt_const.sub (continuous_norm.continuousAt.pow 2)).sub
      ((signed.1.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self positive))).pow 2)
  have hpos : ∀ᶠ point in 𝓝 (0 : Disk), 0 < arg point := hcont.eventually (lt_mem_nhds (by simp [arg, zeroHeight]))
  obtain ⟨outer, posOuter, houter⟩ := Metric.eventually_nhds_iff_ball.mp hpos
  let rad := min radius outer
  have hr : 0 < rad := lt_min positive posOuter
  have sub : ball (0 : Disk) rad ⊆ ball 0 radius := ball_subset_ball (min_le_left ..)
  have inArg {point : Disk} (small : point ∈ ball 0 rad) : 0 < arg point :=
    houter point (ball_subset_ball (min_le_right ..) small)
  have smHeight := signed.1.mono sub
  have smAxial : ContDiffOn ℝ ∞ (fun point => √(arg point)) (ball 0 rad) := by
    apply ((contDiffOn_const.sub (contDiff_norm_sq ℝ).contDiffOn).sub (smHeight.pow 2)).sqrt
    exact fun _ small => (inArg small).ne'
  have orig {point : Disk} (small : ‖point‖ < rad) := signed.2 point (lt_of_lt_of_le small (min_le_left ..))
  obtain ⟨axial, hax⟩ := extend_scalar hr false (fun point => √(arg point)) smAxial
    (fun point small perm => by simp [arg, norm_permute, (orig small).1 perm])
    (fun point small => by simp [arg, (orig small).2, sign])
  obtain ⟨graphHeight, hh⟩ := extend_scalar hr true height smHeight
    (fun _ small => (orig small).1) (fun _ small => by simpa [sign] using (orig small).2)
  exact ⟨rad / 4, by positivity, axial, graphHeight, fun point small => ⟨hax point small, hh point small⟩⟩

end Cartan.BindingWeylGraphScalars
