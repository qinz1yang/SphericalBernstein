import Cartan.Lib.PhysicalTrialEnergyComparison
import Cartan.Lib.ChamberTrialClipEnergy
import Cartan.Lib.PhysicalTrialCoreFunctions

noncomputable section

open Set Filter MeasureTheory Real
open scoped ContDiff Topology NNReal

namespace Cartan.PhysicalChamberCoreCutoffs

open PhysicalTrialQuadrature PhysicalTrialEnergyComparison PhysicalChamberForms ChamberTrialClipEnergy
open ChamberTrialCutoff

def mask (right : ℝ) (index : ℕ) := clip right index (fun _ => 1)

def cut (index : ℕ) (field : ℝ × ℝ → ℝ) (point : ℝ × ℝ) :=
  mask radialEnd index point.1 * mask angleEnd index point.2 * field point

theorem cut_smooth {field : ℝ × ℝ → ℝ} (smooth : ContDiff ℝ ∞ field) (index : ℕ) :
    ContDiff ℝ ∞ (cut index field) :=
  (((clip_smooth contDiff_const _ _).comp contDiff_fst).mul
    ((clip_smooth contDiff_const _ _).comp contDiff_snd)).mul smooth

theorem cut_mem {field : ℝ × ℝ → ℝ} (smooth : ContDiff ℝ ∞ field) (index : ℕ) :
    cut index field ∈ tests := by
  let gap := exp (-2 * width index)
  let box := Icc gap (radialEnd - gap) ×ˢ Icc gap (angleEnd - gap)
  have compact : IsCompact box := isCompact_Icc.prod isCompact_Icc
  have support : Function.support (cut index field) ⊆ box := by
    intro point member
    have factors := mul_ne_zero_iff.mp ((mul_ne_zero_iff.mp member).1)
    exact ⟨clip_support _ _ _ factors.1, clip_support _ _ _ factors.2⟩
  refine Submodule.subset_span ⟨cut_smooth smooth index,
    HasCompactSupport.of_support_subset_isCompact compact support, (closure_minimal support compact.isClosed).trans ?_⟩
  intro point member
  have positive : 0 < gap := exp_pos _
  exact ⟨⟨positive.trans_le member.1.1, member.1.2.trans_lt (sub_lt_self _ positive)⟩,
    ⟨positive.trans_le member.2.1, member.2.2.trans_lt (sub_lt_self _ positive)⟩⟩

theorem cut_eventually (family : ℕ → ℝ × ℝ → ℝ) {point : ℝ × ℝ}
    (member : point ∈ chamber) : ∀ᶠ index in atTop, cut index (family index) =ᶠ[𝓝 point] family index := by
  filter_upwards [clip_eventually member.1 (fun _ _ => (1 : ℝ)), clip_eventually member.2 (fun _ _ => (1 : ℝ))]
    with index radial angular
  filter_upwards [continuousAt_fst.eventually radial, continuousAt_snd.eventually angular] with arg hr ha
  change mask radialEnd index arg.1 * mask angleEnd index arg.2 * _ = _
  rw [show mask radialEnd index arg.1 = 1 from hr, show mask angleEnd index arg.2 = 1 from ha, one_mul, one_mul]

private theorem mask_mem (right : ℝ) (index : ℕ) (value : ℝ) : mask right index value ∈ Icc 0 1 := by
  change 0 ≤ 1 * wall index value * wall index (right - value) ∧ _
  obtain ⟨lower, upper⟩ := wall_mem index value
  obtain ⟨lower', upper'⟩ := wall_mem index (right - value)
  simpa [mask, clip] using And.intro (mul_nonneg lower lower') (mul_le_one₀ upper lower' upper')

private theorem phase_bounds {beta : ℝ} (dim : ℕ) (member : beta ∈ Ioo 0 radialEnd) :
    0 < sin beta ∧ (sin beta ^ 2 * cos beta ^ (dim - 1)) ∈ Icc 0 1 := by
  change beta ∈ Ioo 0 (π / 2) at member
  have positive := sin_pos_of_pos_of_lt_pi member.1 (show beta < π by linarith [member.2, pi_pos])
  have hn := (cos_pos_of_mem_Ioo (show beta ∈ Ioo (-(π / 2)) (π / 2) from
    ⟨by linarith [member.1, pi_pos], member.2⟩)).le
  exact ⟨positive, mul_nonneg (sq_nonneg _) (pow_nonneg hn _), mul_le_one₀
    (pow_le_one₀ positive.le (sin_le_one _)) (pow_nonneg hn _) (pow_le_one₀ hn (cos_le_one _))⟩

theorem cut_majorant {dim : ℕ} (dim_ge : 2 ≤ dim) (bound : ℝ≥0) :
    ∃ major : ℝ × ℝ → ℝ, Integrable major rectangle ∧ ∀ (field : ℝ × ℝ → ℝ),
      ContDiff ℝ ∞ field → LipschitzWith bound field → (∀ beta, field (beta, 0) = 0) →
      ∀ index point, point ∈ chamber → sourceEnergy dim (cut index field) point ≤ major point := by
  obtain ⟨gain, gainPos, transition⟩ := exists_transition_bound
  let sqBound : ℝ := (bound : ℝ) ^ 2
  let radial := envelope radialEnd gain sqBound sqBound
  let angular := envelope angleEnd gain sqBound (3 * sqBound)
  refine ⟨fun point => radial point.1 + angular point.2 + sqBound,
    (((envelope_integrable (right := radialEnd) (by positivity) gain _ _).comp_fst (segment angleEnd)).add
      ((envelope_integrable (right := angleEnd) (by positivity) gain _ _).comp_snd (segment radialEnd))).add
      (integrable_const _), ?_⟩
  intro field smooth lip seam index point member
  rcases point with ⟨beta, label⟩
  obtain ⟨hb, hl⟩ := member
  have hl1 : label ≤ 1 := by linarith [hl.2, Real.pi_lt_four]
  have lipValue := lip.norm_sub_le (beta, label) (beta, 0)
  simp only [seam, sub_zero, Real.norm_eq_abs, Prod.norm_def, Prod.fst_sub, Prod.snd_sub,
    sub_self, abs_zero, abs_of_nonneg hl.1.le, max_eq_right hl.1.le] at lipValue
  have valueSq : field (beta, label) ^ 2 ≤ sqBound * label ^ 2 := by
    simpa only [sq_abs, mul_pow, sqBound] using pow_le_pow_left₀ (abs_nonneg _) lipValue 2
  have labelSq : label ^ 2 ≤ label := by nlinarith only [mul_nonneg hl.1.le (sub_nonneg.mpr hl1)]
  have sqPos : 0 ≤ sqBound := sq_nonneg _
  have fieldBound := valueSq.trans ((mul_le_mul_of_nonneg_left (labelSq.trans hl1) sqPos).trans_eq (mul_one _))
  obtain ⟨rw0, rw1, rwLeft, rwRight⟩ := radialWeight_bounds dim_ge hb
  obtain ⟨aw0, aw1, _, _⟩ := angle_bounds hl
  have awRight : cos (3 * label) ≤ 3 * (angleEnd - label) := by
    unfold angleEnd
    rw [← sin_pi_div_two_sub]
    linarith [sin_le (show 0 ≤ π / 2 - 3 * label by linarith [hl.2])]
  let rProfile := fun arg => field (arg, label)
  let aProfile := fun arg => field (beta, arg)
  have rLip : LipschitzWith bound rProfile := by
    simpa [rProfile, Function.comp_def] using lip.comp ((LipschitzWith.id.prodMk (LipschitzWith.const label)))
  have aLip : LipschitzWith bound aProfile := by
    simpa [aProfile, Function.comp_def] using lip.comp ((LipschitzWith.const beta).prodMk LipschitzWith.id)
  have sqDeriv {profile : ℝ → ℝ} (bounded : LipschitzWith bound profile) (value : ℝ) :
      deriv profile value ^ 2 ≤ sqBound := by
    simpa only [Real.norm_eq_abs, sq_abs, sqBound] using
      pow_le_pow_left₀ (norm_nonneg _) (norm_deriv_le_of_lipschitz bounded) 2
  have rDiff : DifferentiableAt ℝ rProfile beta :=
    (smooth.differentiable (by decide) _).comp _ (differentiableAt_id.prodMk (differentiableAt_const _))
  have aDiff : DifferentiableAt ℝ aProfile label :=
    (smooth.differentiable (by decide) _).comp _ ((differentiableAt_const _).prodMk differentiableAt_id)
  have radialEnergy : radialWeight dim beta * deriv (clip radialEnd index rProfile) beta ^ 2 ≤ radial beta := by
    apply clip_energy hb rw0 sqPos gainPos transition rDiff
    · exact (mul_le_of_le_one_left (sq_nonneg _) rw1).trans (sqDeriv rLip _)
    · simpa [mul_comm sqBound] using mul_le_mul rwLeft fieldBound (sq_nonneg _) hb.1.le
    · simpa [mul_comm sqBound] using mul_le_mul rwRight fieldBound (sq_nonneg _) (sub_nonneg.mpr hb.2.le)
  have angularEnergy : cos (3 * label) * deriv (clip angleEnd index aProfile) label ^ 2 ≤ angular label := by
    apply clip_energy hl aw0 (show 0 ≤ 3 * sqBound by positivity) gainPos transition aDiff
    · exact (mul_le_of_le_one_left (sq_nonneg _) aw1).trans (sqDeriv aLip _)
    · apply (mul_le_of_le_one_left (sq_nonneg _) aw1).trans
      exact (valueSq.trans (mul_le_mul_of_nonneg_left labelSq sqPos)).trans
        (mul_le_mul_of_nonneg_right (by linarith) hl.1.le)
    · have hh := mul_le_mul awRight fieldBound (sq_nonneg _) (show 0 ≤ 3 * (angleEnd - label) by linarith [hl.2])
      exact hh.trans_eq (by ring)
  have radialJet : jet (cut index field) (beta, label) 0 =
      deriv (clip radialEnd index rProfile) beta * mask angleEnd index label := by
    change deriv (fun arg => cut index field (arg, label)) beta = _
    rw [show (fun arg => cut index field (arg, label)) = fun arg => clip radialEnd index rProfile arg * mask angleEnd index label by
      funext arg; simp [cut, mask, clip, rProfile]; ring, deriv_mul_const_field]
  have angularJet : jet (cut index field) (beta, label) 1 =
      deriv (clip angleEnd index aProfile) label * mask radialEnd index beta := by
    change deriv (fun arg => cut index field (beta, arg)) label = _
    rw [show (fun arg => cut index field (beta, arg)) = fun arg => clip angleEnd index aProfile arg * mask radialEnd index beta by
      funext arg; simp [cut, mask, clip, aProfile]; ring, deriv_mul_const_field]
  obtain ⟨sinPos, phase0, phase1⟩ := phase_bounds dim hb
  have splitEnergy : sourceEnergy dim (cut index field) (beta, label) =
      cos (3 * label) * (radialWeight dim beta * (jet (cut index field) (beta,label) 0) ^ 2) +
      (sin beta ^ 2 * cos beta ^ (dim - 1)) * (cos (3 * label) * (jet (cut index field) (beta,label) 1) ^ 2) +
      (radialWeight dim beta * cos (3 * label)) * cut index field (beta, label) ^ 2 := by
    dsimp only [sourceEnergy, sourceDensity, jetSquare, radialWeight, Prod.fst, Prod.snd]
    field_simp [sinPos.ne']
  rw [splitEnergy, radialJet, angularJet]
  apply add_le_add (add_le_add _ _) _
  · exact (mul_le_of_le_one_left (mul_nonneg rw0 (sq_nonneg _)) aw1).trans
      ((mul_le_mul_of_nonneg_left (clamp_sq _ _ (mask_mem ..)) rw0).trans radialEnergy)
  · exact (mul_le_of_le_one_left (mul_nonneg aw0 (sq_nonneg _)) phase1).trans
      ((mul_le_mul_of_nonneg_left (clamp_sq _ _ (mask_mem ..)) aw0).trans angularEnergy)
  · apply (mul_le_of_le_one_left (sq_nonneg _) (mul_le_one₀ rw1 aw0 aw1)).trans
    rw [show cut index field (beta,label) = (field (beta,label) * mask radialEnd index beta) * mask angleEnd index label by
      dsimp only [cut]; ring]
    exact (clamp_sq _ _ (mask_mem ..)).trans ((clamp_sq _ _ (mask_mem ..)).trans fieldBound)

end Cartan.PhysicalChamberCoreCutoffs
