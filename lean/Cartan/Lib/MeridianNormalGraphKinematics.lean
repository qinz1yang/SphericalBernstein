import Cartan.Lib.MeridianResidualReparametrization
import Cartan.Lib.NormalTubeAmbient
import Cartan.Lib.RoundNormalPatchShell

noncomputable section

open Set Filter Function Topology
open scoped ContDiff InnerProductSpace Matrix

namespace Cartan.MeridianNormalGraphKinematics

open Round Angular MeridianResidualTwoJet MeridianResidualReparametrization BindingOrientedGraphTrace
open BindingTraceCoordinateJets

set_option maxHeartbeats 1000000

def normalMotion (chart : Vec 2 → Vec 4) (speed : Vec 2 → ℝ) (arg : Parameter 2) :=
  normalPoint (chart arg.2) (chartNormal chart arg.2) (arg.1 * speed arg.2)

theorem angle_rate {amb : ℕ} (point normal : Vec amb) (speed : ℝ) :
    HasDerivAt (fun time : ℝ => normalPoint point normal (time * speed)) (speed • normal) 0 := by
  have angle := hasDerivAt_mul_const speed (x := (0 : ℝ))
  simpa [normalPoint, Pi.add_def] using ((angle.cos.smul_const point).add (angle.sin.smul_const normal))

theorem chartNormal_slices {chart : Vec 2 → Vec 4} {base : Vec 2} (smooth : ContDiffAt ℝ ∞ chart base) :
    compactNormal (slices chart) (base 0) (base 1) = chartNormal chart base := by
  simp only [compactNormal, chartNormal, BindingTraceCofactorChange.raw, slices, pair_eta,
    slice_first (smooth.differentiableAt (by simp))]

theorem raw_ne {chart : Vec 2 → Vec 4} {base : Vec 2} (unit : ‖chartNormal chart base‖ = 1) :
    FoldedMeridianCofactor.areaNormal (chart base) (first chart base 0) (first chart base 1) ≠ 0 := by
  intro zero
  change ‖direction (FoldedMeridianCofactor.areaNormal _ _ _)‖ = 1 at unit
  simp [zero, direction] at unit

theorem normal_reg {chart : Vec 2 → Vec 4} {base : Vec 2} (smooth : ContDiffAt ℝ ∞ chart base)
    (unit : ‖chartNormal chart base‖ = 1) : ContDiffAt ℝ ∞ (chartNormal chart) base :=
  FoldedRoundSectionRegularity.direction_smooth (FoldedMeridianCofactor.area_smooth smooth
    ((smooth.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := axis 0)))
    ((smooth.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := axis 1)))) (raw_ne unit)

theorem perps (chart : Vec 2 → Vec 4) (base : Vec 2) :
    ⟪chart base, chartNormal chart base⟫_ℝ = 0 ∧ ∀ idx, ⟪first chart base idx, chartNormal chart base⟫_ℝ = 0 := by
  obtain ⟨radial,left,right⟩ := FoldedMeridianCofactor.area_perps (chart base) (first chart base 0) (first chart base 1)
  change ⟪_, ‖_‖⁻¹ • FoldedMeridianCofactor.areaNormal _ _ _⟫_ℝ = 0 ∧ _
  constructor
  · rw [real_inner_smul_right, real_inner_comm, radial, mul_zero]
  · intro idx
    change ⟪_, ‖_‖⁻¹ • FoldedMeridianCofactor.areaNormal _ _ _⟫_ℝ = 0
    rw [real_inner_smul_right, real_inner_comm]
    fin_cases idx <;> simp [left, right]

theorem normal_transfer {dim : ℕ} {actual : Parameter 2 → Vec 4} {chart : Vec 2 → Vec 4}
    {speed : Vec 2 → ℝ} {load : Vec 4 → ℝ} {domain : Set (Vec 2)} (opened : IsOpen domain)
    (regular : ∀ amp : ℝ, ∀ site ∈ domain, ContDiffAt ℝ ∞ actual (amp,site))
    (sphere : ∀ amp : ℝ, ∀ site ∈ domain, ‖actual (amp,site)‖ = 1)
    (atZero : slice actual 0 = chart) (rank : ∀ site ∈ domain, Injective (fderiv ℝ chart site))
    (unit : ∀ site ∈ domain, ‖chartNormal chart site‖ = 1)
    (represented : ∀ site ∈ domain, ⟪velocity actual (0,site), chartNormal chart site⟫_ℝ = speed site)
    (stationary : ∀ site ∈ domain, residual dim load chart site = 0) {base : Vec 2} (inside : base ∈ domain)
    (loadReg : DifferentiableAt ℝ load (chart base)) (gaps : ∀ idx, gap (chart base).ofLp idx ≠ 0)
    (axial : chart base 2 ≠ 0) {rate : ℝ}
    (normalRate : HasDerivAt (fun time => residual dim load (slice (normalMotion chart speed) time) base) rate 0) :
    HasDerivAt (fun time => residual dim load (slice actual time) base) rate 0 := by
  let field := slice (velocity actual) 0
  let drift := fun site => AngularResidualTraceRules.coordinates chart site (field site)
  have chartReg {site} (hs : site ∈ domain) : ContDiffAt ℝ ∞ chart site :=
    atZero ▸ (regular 0 site hs).comp (g := actual) site (contDiffAt_const.prodMk contDiffAt_id)
  have familyReg {site} (hs : site ∈ domain) : ∀ᶠ arg in 𝓝 ((0 : ℝ),site), ContDiffAt ℝ ∞ actual arg :=
    (continuous_snd.continuousAt (x := ((0:ℝ),site)).tendsto.eventually (opened.mem_nhds hs : ∀ᶠ loc in 𝓝 site, loc ∈ domain)).mono
      fun arg hit => regular arg.1 arg.2 hit
  have fieldReg {site} (hs : site ∈ domain) : ContDiffAt ℝ ∞ field site := velocity_smooth (familyReg hs)
  have speedReg {site} (hs : site ∈ domain) : ContDiffAt ℝ ∞ speed site :=
    ((fieldReg hs).inner ℝ (normal_reg (chartReg hs) (unit site hs))).congr_of_eventuallyEq
      (eventually_of_mem (opened.mem_nhds hs) fun pos hp => (represented pos hp).symm)
  have driftReg {site} (hs : site ∈ domain) : ContDiffAt ℝ ∞ drift site := by
    let tangent := fun idx : Fin 2 => (fun pos => first chart pos idx)
    have ts (idx) : ContDiffAt ℝ ∞ (tangent idx) site := ((chartReg hs).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
    apply (contDiffAt_piLp 2).mpr
    intro row
    change ContDiffAt ℝ ∞ (fun pos => ∑ col, (metric chart pos)⁻¹ row col * ⟪first chart pos col, field pos⟫_ℝ) site
    apply ContDiffAt.sum; intro col _
    exact (contDiffAt_coordinateInv (field := metric chart) (fun first last => (ts first).inner ℝ (ts last))
      (metric_det_pos (rank site hs)).ne' row col).mul ((ts col).inner ℝ (fieldReg hs))
  have sphereChart {site} (hs : site ∈ domain) : ‖chart site‖ = 1 := by rw [← atZero]; exact sphere 0 site hs
  have driftVelocity {site} (hs : site ∈ domain) : field site =
      speed site • chartNormal chart site + fderiv ℝ chart site (drift site) := by
    have tangent : LinearIndependent ℝ (first chart site) := Matrix.linearIndependent_of_det_gram_ne_zero (metric_det_pos (rank site hs)).ne'
    have radial : ⟪field site, chart site⟫_ℝ = 0 := by
      have diff : DifferentiableAt ℝ (fun time : ℝ => actual (time,site)) 0 :=
        ((regular 0 site hs).differentiableAt (by simp)).comp (g := actual) (0 : ℝ) (differentiableAt_id.prodMk (differentiableAt_const site))
      have fixed : (fun time => ⟪actual (time,site), actual (time,site)⟫_ℝ) = fun _ => (1 : ℝ) :=
        funext fun t => by rw [real_inner_self_eq_norm_sq, sphere t site hs, one_pow]
      have zero := (diff.hasDerivAt.inner ℝ diff.hasDerivAt).unique ((hasDerivAt_const (0:ℝ) (1:ℝ)).congr_of_eventuallyEq (EventuallyEq.of_eq fixed))
      change ⟪actual (0,site), field site⟫_ℝ + ⟪field site, actual (0,site)⟫_ℝ = 0 at zero
      rw [real_inner_comm (actual (0,site))] at zero
      rw [← atZero]; change ⟪field site, actual (0,site)⟫_ℝ = 0
      linarith only [zero, real_inner_comm (field site) (actual (0,site))]
    have tangentPartEq := FrameTangentProjection.tangentPart_eq (chart := chart) (base := site) (chart site) (chartNormal chart site) (field site)
      tangent (by rw [real_inner_self_eq_norm_sq, sphereChart hs, one_pow]) (by rw [real_inner_self_eq_norm_sq, unit site hs, one_pow])
      (perps chart site).1 (fun idx => tangent_orthogonal_to_radius ((chartReg hs).differentiableAt (by simp))
        (eventually_of_mem (opened.mem_nhds hs) fun _ => sphereChart) (axis idx)) (perps chart site).2
    rw [AngularResidualTraceRules.synthesis, tangentPartEq, FrameTangentProjection.project, radial, zero_smul, sub_zero,
      show ⟪field site, chartNormal chart site⟫_ℝ = speed site from represented site hs]
    abel
  have near := opened.mem_nhds inside
  have motionReg {arg : Parameter 2} (hit : arg.2 ∈ domain) : ContDiffAt ℝ ∞ (normalMotion chart speed) arg :=
    NormalTube.contDiffAt_normalPoint ((chartReg hit).comp arg contDiffAt_snd)
      ((normal_reg (chartReg hit) (unit arg.2 hit)).comp arg contDiffAt_snd) (contDiffAt_fst.mul ((speedReg hit).comp arg contDiffAt_snd))
  apply transfer (drift := drift) (chart := chart) (reference := normalMotion chart speed) (familyReg inside)
    ((continuous_snd.continuousAt (x := ((0:ℝ),base)).tendsto.eventually (show ∀ᶠ loc in 𝓝 base, loc ∈ domain from near)).mono fun _ => motionReg)
    (eventually_of_mem near fun _ => chartReg) (eventually_of_mem near fun _ => driftReg) loadReg (EventuallyEq.of_eq atZero)
    (Eventually.of_forall fun site => by simp [normalMotion, slice, normalPoint]) _ (eventually_of_mem near stationary)
    (raw_ne (unit base inside)) (metric_det_pos (rank base inside)).ne' gaps axial normalRate
  filter_upwards [near] with site hit
  have value := (angle_rate (chart site) (chartNormal chart site) (speed site)).deriv
  exact (driftVelocity hit).trans (congrArg (· + fderiv ℝ chart site (drift site)) value.symm)

end Cartan.MeridianNormalGraphKinematics
