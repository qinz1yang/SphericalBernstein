import Cartan.Lib.PhysicalSignedMassPairing
import Cartan.Lib.PhysicalGraphSampling
import Cartan.Lib.PhysicalChamberOrbitSigns
import Cartan.Lib.ChamberJetApproximation
import Cartan.Lib.CylinderChamberDensity
import Cartan.Lib.ChamberTrialClipEnergy

noncomputable section

open Set Real Filter MeasureTheory
open scoped Topology ContDiff

namespace Cartan.PhysicalSignedCoreApproximation

open PhysicalSignedTube PhysicalSectionRealization PhysicalDistanceHomotopy PhysicalDistanceMassForms
open PhysicalChamberForms PhysicalSignedMassPairing PhysicalTrialQuadrature PhysicalTrialEnergyComparison
open ChamberFocalProfiles ChamberTrialClipEnergy

variable {dim : ℕ} [NeZero dim] {center : PhysicalCenter} {normal : Vec (dim + 6) → Vec (dim + 6)}

theorem restriction_seam (tube : SignedTube dim center normal) (height : SignedHeight dim center)
    {beta : ℝ} (hb : beta ∈ Icc 0 radialEnd) : restrictHeight dim center height (beta, 0) = 0 := by
  obtain ⟨parametrize, _, image, realizes, _⟩ := tube.parametrization
  let axis := sectionAxis dim
  let point := Folded.meridianPoint axis (physicalPoint center beta 0)
  have foot := realizes beta hb 0 ⟨by linarith [pi_pos], by positivity⟩ 1 axis (sectionAxis_unit dim)
    (sourceFoot dim (beta, 0)) rfl
  rw [action_identity] at foot
  have member : point ∈ Round.inSpace (surface dim center) :=
    ⟨_, image ▸ mem_range_self (sourceFoot dim (beta, 0)), foot⟩
  obtain ⟨rotation, equal⟩ := FoldedReflectionBinding.reflected_meridian axis (physicalPoint center beta 0)
  have mirror := PhysicalGraphSampling.point_neg center beta 0
  rw [neg_zero] at mirror
  rw [← mirror] at equal
  have regular : SignedC2 dim center height.val := height.property
  have odd := regular.reflected point member
  rw [show reflection dim point = act rotation 1 point from equal, regular.rotated _ _ _ member] at odd
  change height.val (Polar.sectionPoint dim (physicalPoint center beta 0)) = 0
  rw [← meridian_eq_section]
  change height.val point = 0
  linarith

theorem strip_model (tube : SignedTube dim center normal) (height : SignedHeight dim center) :
    ∃ trial : MovingWindowForms.lipschitzTests, EqOn trial.val (restrictHeight dim center height) closedChamber := by
  obtain ⟨model, hm, agrees⟩ := restriction_model tube height
  obtain ⟨radius, bound⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact closedChamber).exists_bound_of_continuousOn
    (f := id) continuous_id.continuousOn
  let bump : ContDiffBump (0 : ℝ × ℝ) := ⟨|radius| + 1, |radius| + 2, by positivity, by linarith⟩
  let field := fun p : ℝ × ℝ => bump p * (model p - model (p.1, 0))
  have hc : HasCompactSupport field := bump.hasCompactSupport.mul_right
  have hs : ContDiff ℝ 2 field := bump.contDiff.mul (hm.sub (hm.comp (contDiff_fst.prodMk contDiff_const)))
  refine ⟨⟨field, Submodule.subset_span ⟨ContDiff.lipschitzWith_of_hasCompactSupport hc hs (by decide),
    hc, fun x => by simp [field]⟩⟩, ?_⟩
  intro point hp
  have hone : bump point = 1 := bump.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr
    ((bound point hp).trans (by dsimp [bump]; linarith [le_abs_self radius])))
  have hz := agrees (show (point.1, (0 : ℝ)) ∈ closedChamber from ⟨hp.1, le_rfl, by positivity⟩)
  change field point = _
  simp [field, hone, ← agrees hp, ← hz, restriction_seam tube height hp.1]

def radialClip (index : ℕ) (field : ℝ × ℝ → ℝ) (point : ℝ × ℝ) :=
  clip radialEnd index (fun x => field (x, point.2)) point.1

theorem radialClip_mem (index : ℕ) (test : Folded.chamberTests) : radialClip index test.val ∈ tests := by
  obtain ⟨hs, hc, support⟩ := CylinderChamberDensity.test_properties test
  let factor := fun p : ℝ × ℝ => ChamberTrialCutoff.wall index p.1 * ChamberTrialCutoff.wall index (radialEnd - p.1)
  have equal : radialClip index test.val = test.val * factor := by funext point; dsimp [radialClip, clip, factor]; ring
  have inside := (isClosed_Icc (a := exp (-2 * ChamberTrialCutoff.width index))
    (b := radialEnd - exp (-2 * ChamberTrialCutoff.width index))).preimage (continuous_fst (X := ℝ) (Y := ℝ))
  have supp : tsupport (radialClip index test.val) ⊆ _ := closure_minimal (s := Function.support (radialClip index test.val))
    (fun point hp => clip_support (fun x => test.val (x, point.2)) radialEnd index hp) inside
  rw [equal] at supp ⊢
  have hf : ContDiff ℝ ∞ factor := ((ChamberTrialCutoff.wall_smooth index).comp contDiff_fst).mul
    ((ChamberTrialCutoff.wall_smooth index).comp (contDiff_const.sub contDiff_fst))
  refine Submodule.subset_span ⟨hs.mul hf, hc.mul_right, fun point hp => ⟨?_, (support (tsupport_mul_subset_left hp)).2⟩⟩
  obtain ⟨lo, hi⟩ := supp hp
  exact ⟨(exp_pos _).trans_le lo, hi.trans_lt (sub_lt_self _ (exp_pos _))⟩

theorem radialClip_eventually {point : ℝ × ℝ} (hp : point ∈ chamber) (family : ℕ → ℝ × ℝ → ℝ) :
    ∀ᶠ index in atTop, radialClip index (family index) =ᶠ[𝓝 point] family index := by
  filter_upwards [ChamberTrialCutoff.wall_eventually_one hp.1.1,
    ChamberTrialCutoff.wall_eventually_one (sub_pos.mpr hp.1.2)] with index hlo hhi
  filter_upwards [continuous_fst.continuousAt.eventually hlo,
    (continuous_const.sub continuous_fst).continuousAt.eventually hhi] with p hleft hright
  change ChamberTrialCutoff.wall index (radialEnd - p.1) = 1 at hright
  simp [radialClip, clip, hleft, hright]

theorem clipped_majorant {size : ℕ} (size_ge : 2 ≤ size) {scale : ℝ} (hs : 0 ≤ scale)
    {seq : ℕ → Folded.chamberTests} (bounded : ∀ index p, p ∈ CylinderTestJets.strip →
      ‖CylinderTestJets.jet (seq index).val p‖ ≤ scale * angularEnvelope angleEnd p.2) :
    ∃ major : ℝ × ℝ → ℝ, Integrable major rectangle ∧ ∀ index p, p ∈ chamber →
      sourceEnergy size (radialClip index (seq index).val) p ≤ major p := by
  obtain ⟨bound, hb, hdiff⟩ := ChamberTrialCutoff.exists_transition_bound
  let radial := envelope radialEnd bound 1 1
  let angular := fun z => cos (3*z) * angularEnvelope angleEnd z ^ 2
  have hr : Integrable (fun x => radial x + 2) (segment radialEnd) :=
    (envelope_integrable (right := radialEnd) (by positivity) ..).add (integrable_const _)
  have ha : Integrable angular (segment angleEnd) := integrable_angularEnvelope
  refine ⟨fun p => scale ^ 2 * ((radial p.1 + 2) * angular p.2), (hr.mul_prod ha).const_mul _, ?_⟩
  rintro index ⟨x,z⟩ ⟨hx,hz⟩
  let field := (seq index).val
  let cap := scale * angularEnvelope angleEnd z
  have hcap : 0 ≤ cap := mul_nonneg hs (zero_le_one.trans (angularEnvelope_one_le hz.2.le))
  have hj (slot : Fin 3) : |CylinderTestJets.jet field (x,z) slot| ≤ cap :=
    (norm_le_pi_norm _ slot).trans (bounded index (x,z) ⟨mem_univ _, hz⟩)
  have sqb {v : ℝ} (h : |v| ≤ cap) : v ^ 2 ≤ cap ^ 2 := sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2
  have vbound : field (x,z) ^ 2 ≤ cap ^ 2 := sqb (hj 0)
  have xbound : deriv (fun u => field (u,z)) x ^ 2 ≤ cap ^ 2 := sqb (hj 1)
  have zbound : deriv (fun u => field (x,u)) z ^ 2 ≤ cap ^ 2 := sqb (hj 2)
  have smooth := (CylinderChamberDensity.test_properties (seq index)).1
  have dx : DifferentiableAt ℝ (fun u => field (u,z)) x :=
    (smooth.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) x
  have dz : DifferentiableAt ℝ (fun u => field (x,u)) z :=
    (smooth.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) z
  obtain ⟨wr, wr1, wl, wh⟩ := radialWeight_bounds size_ge hx
  obtain ⟨wa, _, _⟩ := angle_bounds hz
  have clipped := clip_energy hx wr (sq_nonneg cap) hb hdiff dx index
    ((mul_le_of_le_one_left (sq_nonneg _) wr1).trans xbound)
    (show radialWeight size x * field (x,z)^2 ≤ cap^2 * x by
      simpa [mul_comm (cap^2)] using mul_le_mul wl vbound (sq_nonneg _) hx.1.le)
    (show radialWeight size x * field (x,z)^2 ≤ cap^2 * (radialEnd-x) by
      simpa [mul_comm (cap^2)] using mul_le_mul wh vbound (sq_nonneg _) (sub_nonneg.mpr hx.2.le))
  let trial := radialClip index field
  have radialBound : radialWeight size x * (jet trial (x,z) 0)^2 ≤ cap^2 * radial x := by
    apply clipped.trans_eq
    dsimp [radial, envelope]; ring
  have angularBound : (jet trial (x,z) 1)^2 ≤ cap^2 := by
    change deriv (fun u => field (x,u) * _ * _) z ^ 2 ≤ _
    rw [((dz.hasDerivAt.mul_const (ChamberTrialCutoff.wall index x)).mul_const
      (ChamberTrialCutoff.wall index (radialEnd-x))).deriv]
    exact ((clamp_sq _ _ (ChamberTrialCutoff.wall_mem ..)).trans (clamp_sq _ _ (ChamberTrialCutoff.wall_mem ..))).trans zbound
  have vclip : trial (x,z)^2 ≤ cap^2 := ((clamp_sq _ _ (ChamberTrialCutoff.wall_mem ..)).trans
    (clamp_sq _ _ (ChamberTrialCutoff.wall_mem ..))).trans vbound
  have sine := PhysicalChamberOrbitSigns.sin_beta_pos hx
  have cosine := PhysicalChamberOrbitSigns.cos_beta_pos hx
  let reduced := sin x ^ 2 * cos x ^ (size - 1)
  have red : reduced ≤ 1 := mul_le_one₀ (pow_le_one₀ sine.le (sin_le_one _))
    (pow_nonneg cosine.le _) (pow_le_one₀ cosine.le (cos_le_one _))
  have identity : sourceEnergy size trial (x,z) = cos (3*z) *
      (radialWeight size x * (jet trial (x,z) 0)^2 + reduced * (jet trial (x,z) 1)^2 + radialWeight size x * trial (x,z)^2) := by
    dsimp [sourceEnergy, sourceDensity, jetSquare, radialWeight, reduced]
    field_simp [sine.ne']
  change sourceEnergy size trial (x,z) ≤ _
  rw [identity]
  calc
    _ ≤ cos (3*z) * (cap^2 * radial x + cap^2 + cap^2) := by
      apply mul_le_mul_of_nonneg_left _ wa
      exact add_le_add (add_le_add radialBound ((mul_le_of_le_one_left (sq_nonneg _) red).trans angularBound))
        ((mul_le_of_le_one_left (sq_nonneg _) wr1).trans vclip)
    _ = _ := by dsimp [cap, angular]; ring

theorem exists_core (dim_ge : 2 ≤ dim) (tube : SignedTube dim center normal) (height : SignedHeight dim center) :
    ∃ (seq : ℕ → tests) (major : ℝ × ℝ → ℝ), Integrable major rectangle ∧
      (∀ index p, p ∈ chamber → sourceEnergy dim (seq index).val p ≤ major p) ∧
      ∀ᵐ p ∂rectangle, Tendsto (fun index => CylinderTestJets.jet (seq index).val p) atTop
        (𝓝 (CylinderTestJets.jet (restrictHeight dim center height) p)) := by
  obtain ⟨trial, agrees⟩ := strip_model tube height
  obtain ⟨seq, _, scale, hs, _, _, bound, conv⟩ := ChamberJetApproximation.exists_approximants trial
  obtain ⟨major, hi, hmajor⟩ := clipped_majorant dim_ge hs bound
  refine ⟨fun index => ⟨_, radialClip_mem index (seq index)⟩, major, hi, hmajor, ?_⟩
  have leStrip : rectangle ≤ CylinderTestJets.stripMeasure := by
    rw [rectangle_eq, CylinderTestJets.stripMeasure_eq]
    exact Measure.restrict_mono (Set.prod_mono_left (subset_univ _)) le_rfl
  filter_upwards [ae_mono leStrip conv, ae_interior] with p hconv hp
  have germ : trial.val =ᶠ[𝓝 p] restrictHeight dim center height := by
    filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp] with q hq using agrees (chamber_subset_closed hq)
  rw [← CylinderTestJets.jet_germ germ]
  exact hconv.congr' <| (radialClip_eventually hp (fun n => (seq n).val)).mono fun n hn =>
    (CylinderTestJets.jet_germ hn).symm

end Cartan.PhysicalSignedCoreApproximation
