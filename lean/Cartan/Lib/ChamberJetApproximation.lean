import Cartan.Lib.ChamberFocalProfiles
import Cartan.Lib.CylinderTestJets
import Cartan.Lib.SignedStripClamp
import Cartan.Lib.StripLipschitzConvolution

noncomputable section

open Set Filter Real MeasureTheory Metric ContinuousLinearMap
open scoped Topology ContDiff Convolution NNReal
open Cartan.CylinderTestJets Cartan.ChamberFocalProfiles

namespace Cartan.ChamberJetApproximation

private def radius (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private theorem radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity

private theorem radius_le (n : ℕ) : radius n ≤ 1 := by
  unfold radius; exact div_le_self zero_le_one (by linarith [Nat.cast_nonneg (α := ℝ) n])

private def kernel (n : ℕ) : ContDiffBump (0 : Plane) :=
  ⟨radius n / 2, radius n, half_pos (radius_pos n), half_lt_self (radius_pos n)⟩

private theorem kernel_limit : Tendsto (fun n => (kernel n).rOut) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private abbrev average (n : ℕ) (height : Plane → ℝ) := StripTrial.average (kernel n) height

private def angular (n : ℕ) (z : ℝ) := seam n z * focal n (width - z)

private theorem angular_smooth (n : ℕ) : ContDiff ℝ ∞ (angular n) :=
  (seam_smooth n).mul ((focal_smooth n).comp (contDiff_const.sub contDiff_id))

private theorem angular_abs (n : ℕ) (z : ℝ) : |angular n z| ≤ 1 := by
  rw [angular, seam, abs_mul, abs_of_nonneg (smoothTransition.nonneg _), abs_of_nonneg (focal_bounds ..).1]
  exact mul_le_one₀ (smoothTransition.le_one _) (focal_bounds ..).1 (focal_bounds ..).2

private def smoothed (n : ℕ) (height : Plane → ℝ) (p : Plane) := angular n p.2 * average n height p

private theorem average_smooth {height : Plane → ℝ} {lip : ℝ≥0} (hl : LipschitzWith lip height) (n : ℕ) :
    ContDiff ℝ ∞ (average n height) :=
  (kernel n).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
    (kernel n).contDiff_normed hl.continuous.locallyIntegrable

private theorem smooth_mem {height : Plane → ℝ} {lip : ℝ≥0} (hl : LipschitzWith lip height)
    (compact : HasCompactSupport height) (n : ℕ) :
    ContDiff ℝ ∞ (smoothed n height) ∧ smoothed n height ∈ Folded.chamberTests := by
  have hs : ContDiff ℝ ∞ (smoothed n height) :=
    ((angular_smooth n).comp contDiff_snd).mul (average_smooth hl n)
  have hc : HasCompactSupport (average n height) := (kernel n).hasCompactSupport_normed.convolution _ compact
  refine ⟨hs, Submodule.subset_span ⟨hs, hc.mul_left, ?_⟩⟩
  have inc : Function.support (smoothed n height) ⊆ (univ : Set ℝ) ×ˢ Icc (radius n) (width - innerRadius n) := by
    intro p h
    refine ⟨mem_univ _, ?_, ?_⟩
    · by_contra! bad
      exact h (by simp [smoothed, angular, seam_zero bad.le])
    · by_contra! bad
      exact h (by simp [smoothed, angular, focal_zero (show width - p.2 ≤ innerRadius n by linarith)])
  exact (closure_minimal inc (isClosed_univ.prod isClosed_Icc)).trans
    (Set.prod_mono_right fun z hz => ⟨(radius_pos n).trans_le hz.1,
      hz.2.trans_lt (sub_lt_self _ (innerRadius_pos n))⟩)

private theorem smooth_tail {height : Plane → ℝ} (hc : HasCompactSupport height) :
    ∃ r : ℝ, ∀ n p, r < |p.1| → jet (smoothed n height) p = 0 := by
  obtain ⟨r, hr⟩ := hc.exists_bound_of_continuousOn (f := fun p : Plane => p.1) continuous_fst.continuousOn
  have tail (n : ℕ) (p : Plane) (hp : r + 1 < |p.1|) : smoothed n height p = 0 := by
    suffices average n height p = 0 by simp [smoothed, this]
    apply StripTrial.average_zero; intro q hq
    by_contra h
    have hh := hr _ (subset_tsupport height (show p - q ∈ Function.support height from h))
    have hq' : |q.1| ≤ 1 := (norm_fst_le q).trans (hq.le.trans (radius_le n))
    have := abs_sub_le p.1 (p.1 - q.1) 0
    simp only [Prod.fst_sub, Real.norm_eq_abs] at hh
    rw [sub_sub_cancel, sub_zero, sub_zero] at this
    linarith
  refine ⟨r + 1, fun n p hp => ?_⟩
  have he : smoothed n height =ᶠ[𝓝 p] fun _ => 0 := by
    filter_upwards [(continuous_fst.abs.tendsto p).eventually_const_lt hp] with q hq using tail n q hq
  rw [jet_germ he]; ext i; fin_cases i <;> simp [jet]

private theorem smooth_limit {height : Plane → ℝ} {lip : ℝ≥0} (hl : LipschitzWith lip height) :
    ∀ᵐ p ∂stripMeasure, Tendsto (fun n => jet (smoothed n height) p) atTop (𝓝 (jet height p)) := by
  have hratio : ∀ᶠ n : ℕ in atTop, (kernel n).rOut ≤ 2 * (kernel n).rIn :=
    Eventually.of_forall fun n => by change radius n ≤ 2 * (radius n / 2); linarith
  have hd := ContDiffBump.ae_fderiv_normed_convolution_tendsto_of_lipschitz (μ := volume) kernel_limit hratio hl
  rw [stripMeasure_eq]
  filter_upwards [ae_restrict_of_ae hd, ae_restrict_of_ae (hl.ae_differentiableAt (μ := volume)),
    ae_restrict_mem (MeasurableSet.univ.prod (measurableSet_Ioo (a := (0 : ℝ)) (b := width)))] with p hder hdiff hp
  have hlocal : ∀ᶠ n : ℕ in atTop, smoothed n height =ᶠ[𝓝 p] average n height := by
    filter_upwards [seam_eventually_one hp.2.1, focal_eventually_one (sub_pos.mpr hp.2.2)] with n hs hf
    have hsc := hs.comp_tendsto (continuous_snd.tendsto p)
    have hfc := hf.comp_tendsto ((continuous_const.sub continuous_snd).tendsto p)
    filter_upwards [hsc, hfc] with q hq hr
    change seam n q.2 = 1 at hq
    change focal n (width - q.2) = 1 at hr
    simp [smoothed, angular, hq, hr]
  apply Tendsto.congr' (hlocal.mono fun n hn => (jet_germ hn).symm)
  rw [jet_eq hdiff, tendsto_pi_nhds]
  intro i
  have hs (n : ℕ) : DifferentiableAt ℝ (average n height) p :=
    ((average_smooth hl n).differentiable (by simp)).differentiableAt
  simp_rw [jet_eq (hs _)]
  fin_cases i
  · exact ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume) kernel_limit hl.continuous p
  · exact ((ContinuousLinearMap.apply ℝ ℝ ((1,0) : Plane)).continuous.tendsto _).comp hder
  · exact ((ContinuousLinearMap.apply ℝ ℝ ((0,1) : Plane)).continuous.tendsto _).comp hder

private theorem average_bound {height : Plane → ℝ} {lip : ℝ≥0} (hl : LipschitzWith lip height)
    (hseam : ∀ x, height (x,0) = 0) (p : Plane) (hp : 0 ≤ p.2) (n : ℕ) :
    |average n height p| ≤ lip * (p.2 + radius n) := by
  have hclose : dist (average n height p) (height p) ≤ lip * radius n :=
    (kernel n).dist_normed_convolution_le hl.continuous.aestronglyMeasurable (fun q hq =>
      (hl.dist_le_mul q p).trans (mul_le_mul_of_nonneg_left hq.le lip.coe_nonneg))
  have hh := hl.dist_le_mul p (p.1,0)
  rw [hseam, Real.dist_0_eq_abs] at hh
  have hd : dist p (p.1,0) = p.2 := by simp [Prod.dist_eq, Real.dist_eq, abs_of_nonneg hp, hp]
  rw [hd] at hh
  have := dist_triangle (average n height p) (height p) 0
  rw [Real.dist_0_eq_abs, Real.dist_0_eq_abs] at this
  linarith

private theorem smooth_bound {height : Plane → ℝ} {lip : ℝ≥0} (hl : LipschitzWith lip height)
    (hseam : ∀ x, height (x,0) = 0) :
    ∃ bound : ℝ, 0 ≤ bound ∧ ∀ n p, p ∈ strip →
      ‖jet (smoothed n height) p‖ ≤ bound * angularEnvelope width p.2 := by
  obtain ⟨b, hb, hprof⟩ := profile_deriv_bounds
  let limit := (lip : ℝ) * (width + 1)
  have hlim : 0 ≤ limit := by dsimp [limit]; positivity
  let bound := limit + lip + 3*b*lip + b*limit
  have hbound : 0 ≤ bound := by dsimp [bound]; positivity
  have hbl : 0 ≤ b*limit := mul_nonneg hb hlim
  have hbp : 0 ≤ 3*b*lip := by positivity
  refine ⟨bound, hbound, fun n p hp => ?_⟩
  let gap := width - p.2
  have hg : 0 < gap := sub_pos.mpr hp.2.2
  have henv := angularEnvelope_one_le hp.2.2.le
  have hend : bound ≤ bound * angularEnvelope width p.2 := le_mul_of_one_le_right hbound henv
  have hav := average_bound hl hseam p hp.2.1.le n
  have hav' : |average n height p| ≤ limit := hav.trans (mul_le_mul_of_nonneg_left
    (add_le_add hp.2.2.le (radius_le n)) lip.coe_nonneg)
  have hla := (kernel n).lipschitz_normed_convolution (μ := volume) hl
  have hd := ((average_smooth hl n).differentiable (by simp)).differentiableAt (x := p)
  let dx := fderiv ℝ (average n height) p ((1,0) : Plane)
  let dz := fderiv ℝ (average n height) p ((0,1) : Plane)
  have work (v : Plane) (hv : ‖v‖ = 1) : |fderiv ℝ (average n height) p v| ≤ lip := by
    simpa [hv] using ((fderiv ℝ (average n height) p).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hla) (norm_nonneg v))
  have hx : |dx| ≤ lip := work _ (by simp [Prod.norm_def])
  have hz : |dz| ≤ lip := work _ (by simp [Prod.norm_def])
  have dax : HasDerivAt (fun x => average n height (x,p.2)) dx p.1 :=
    hd.hasFDerivAt.comp_hasDerivAt _ ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
  have daz : HasDerivAt (fun z => average n height (p.1,z)) dz p.2 :=
    hd.hasFDerivAt.comp_hasDerivAt _ ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
  have hse := ((seam_smooth n).differentiable (by simp)).differentiableAt (x := p.2) |>.hasDerivAt
  have hfo := ((focal_smooth n).differentiable (by simp)).differentiableAt (x := gap) |>.hasDerivAt
  have hfo' := hfo.comp p.2 ((hasDerivAt_id p.2).const_sub width)
  have hay := (hse.mul hfo').mul daz
  have hax := dax.const_mul (angular n p.2)
  have ham : |angular n p.2| ≤ 1 := angular_abs n _
  have hsm : |seam n p.2| ≤ 1 := (abs_of_nonneg (smoothTransition.nonneg _)).trans_le (smoothTransition.le_one _)
  have hfm : |focal n gap| ≤ 1 := (abs_of_nonneg (focal_bounds ..).1).trans_le (focal_bounds ..).2
  have hslope := gapSlope_nonneg hg.le
  have hterm1 : |deriv (seam n) p.2| * |focal n gap| * |average n height p| ≤ 3*b*lip := by
    calc
      _ ≤ |deriv (seam n) p.2| * 1 * (lip * (p.2 + radius n)) := by gcongr
      _ = (|deriv (seam n) p.2| * (p.2 + radius n)) * lip := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((hprof n).2 _ hp.2.1.le) lip.coe_nonneg
  have hterm2 : |seam n p.2| * |deriv (focal n) gap| * |average n height p| ≤ b * gapSlope gap * limit := by
    simpa only [one_mul] using mul_le_mul (mul_le_mul hsm ((hprof n).1 _ hg) (abs_nonneg _) zero_le_one)
      hav' (abs_nonneg _) (by positivity)
  apply (pi_norm_le_iff_of_nonneg (hbound.trans hend)).mpr
  intro i; fin_cases i
  · change |angular n p.2 * average n height p| ≤ _
    rw [abs_mul]
    exact ((mul_le_mul ham hav' (abs_nonneg _) zero_le_one).trans_eq (one_mul _)).trans
      ((by dsimp only [bound]; linarith [lip.coe_nonneg] : limit ≤ bound).trans hend)
  · change |deriv (fun x => angular n p.2 * average n height (x,p.2)) p.1| ≤ _
    rw [hax.deriv, abs_mul]
    exact ((mul_le_mul ham hx (abs_nonneg _) zero_le_one).trans_eq (one_mul _)).trans
      ((by dsimp only [bound]; linarith : (lip : ℝ) ≤ bound).trans hend)
  · change |deriv (fun z => (seam n z * focal n (width-z)) * average n height (p.1,z)) p.2| ≤ _
    simp only [Function.comp_def, Pi.mul_def, id_eq, mul_neg_one] at hay
    rw [hay.deriv]
    have hlip : |seam n p.2 * focal n gap| * |dz| ≤ lip :=
      (mul_le_mul ham hz (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    calc
      _ ≤ (|deriv (seam n) p.2| * |focal n gap| + |seam n p.2| * |deriv (focal n) gap|) *
          |average n height p| + |seam n p.2 * focal n gap| * |dz| := by
        apply (abs_add_le ..).trans
        simp only [abs_mul, abs_neg]
        gcongr
        exact (abs_add_le ..).trans_eq (by simp [gap, abs_mul, abs_neg, mul_comm])
      _ ≤ 3*b*lip + b * gapSlope gap * limit + lip := by linarith only [hterm1, hterm2, hlip]
      _ ≤ bound * angularEnvelope width p.2 := by
        change _ ≤ bound * (1 + gapSlope gap)
        have hh : b*limit ≤ bound := by dsimp only [bound]; linarith [lip.coe_nonneg]
        have hh' : 3*b*lip + lip ≤ bound := by dsimp only [bound]; linarith
        nlinarith only [hh', mul_le_mul_of_nonneg_right hh hslope]

theorem exists_approximants (test : MovingWindowForms.lipschitzTests) :
    ∃ (seq : ℕ → Folded.chamberTests) (radius bound : ℝ), 0 ≤ bound ∧
      (∀ n, ContDiff ℝ ∞ (seq n).val) ∧
      (∀ n p, radius < |p.1| → jet (seq n).val p = 0) ∧
      (∀ n p, p ∈ strip → ‖jet (seq n).val p‖ ≤ bound * angularEnvelope width p.2) ∧
      ∀ᵐ p ∂stripMeasure, Tendsto (fun n => jet (seq n).val p) atTop (𝓝 (jet test.val p)) := by
  obtain ⟨⟨lip, hl⟩, hc, hs⟩ := lipschitz_properties test
  obtain ⟨bound, hb, hbound⟩ := smooth_bound hl hs
  obtain ⟨r, hr⟩ := smooth_tail hc
  exact ⟨fun n => ⟨_, (smooth_mem hl hc n).2⟩, r, bound, hb, fun n => (smooth_mem hl hc n).1,
    hr, hbound, smooth_limit hl⟩

end Cartan.ChamberJetApproximation
