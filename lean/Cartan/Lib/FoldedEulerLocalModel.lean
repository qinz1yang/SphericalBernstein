import Cartan.Lib.FoldedGraphWindowCalibration
import Cartan.Lib.MeridianSphericalEulerSpeed
import Cartan.Lib.MeridianTraceSpeedChange

noncomputable section

open Set Function Filter Real
open scoped ContDiff Topology InnerProductSpace

namespace Cartan.FoldedEulerLocalModel

open Folded FoldedCenterPreparation SharpContinuation FoldedLogMeridianModel
open FoldedGraphWindowCalibration PlaneParametricEulerEquation

set_option maxHeartbeats 1000000

attribute [local irreducible] Folded.roundSection Folded.sectionBeta Folded.sectionSlice Folded.physicalAngularGraph

theorem bounded_germ {height : Field ℝ} (smooth : ChamberSmooth height) {site : Plane} (inside : site ∈ strip)
    (small : |uncurry height site| ≤ 1 / 2 ^ 23) :
    ∃ clipped : Field ℝ, ChamberSmooth clipped ∧ (∀ time label, |clipped time label| ≤ 1 / 2 ^ 18) ∧
      uncurry height =ᶠ[𝓝 site] uncurry clipped := by
  let bump : ContDiffBump (0 : ℝ) := ⟨1 / 2 ^ 20, 1 / 2 ^ 18, by norm_num, by norm_num⟩
  let clipped : Field ℝ := fun time label => bump (height time label) * height time label
  refine ⟨clipped, ((bump.contDiff.comp_contDiffOn smooth).mul smooth), ?_, ?_⟩
  · intro time label
    change |bump _ * _| ≤ _
    by_cases bound : |height time label| ≤ 1 / 2 ^ 18
    · rw [abs_mul, abs_of_nonneg bump.nonneg]
      exact (mul_le_of_le_one_left (abs_nonneg _) bump.le_one).trans bound
    · have zero := bump.zero_of_le_dist (x := height time label) (by simpa [Real.dist_eq, bump] using (le_of_not_ge bound))
      rw [zero, zero_mul, abs_zero]; norm_num
  · have hood := (isOpen_univ.prod isOpen_Ioo).mem_nhds inside
    have ball : uncurry height site ∈ Metric.ball 0 bump.rIn := by
      change dist _ (0 : ℝ) < (1 / 2 ^ 20 : ℝ)
      simpa [Real.dist_eq] using small.trans_lt (by norm_num : (1 / 2 ^ 23 : ℝ) < 1 / 2 ^ 20)
    filter_upwards [(smooth.contDiffAt hood).continuousAt.tendsto.eventually (bump.eventuallyEq_one_of_mem_ball ball)] with loc one
    change _ = bump (uncurry height loc) * uncurry height loc
    rw [show bump (uncurry height loc) = 1 from one, one_mul]

theorem regularity {data : MovingData} {param : ℝ} (hp : 0 < param) (tube : BufferedTube data param)
    {rows : BandRows} (regular : ∀ band, ContDiff ℝ ∞ (rows band)) (buffer : SectionBuffer (roundSection data rows))
    {height : Field ℝ} (smooth : ChamberSmooth height) {site : Plane} (inside : site ∈ strip)
    (small : |uncurry height site| ≤ 1 / 2 ^ 23) :
    let mer := model param (roundSection data rows) height
    ContDiffAt ℝ ∞ (uncurry mer) site ∧ (∀ᶠ loc in 𝓝 site, ‖uncurry mer loc‖ = 1) ∧
      (∀ᶠ loc in 𝓝 site, LinearIndependent ℝ (fun index : Fin 2 => tangent (uncurry mer) index loc)) ∧
      0 < uncurry mer site 2 ∧ ∀ index, 0 < gap (uncurry mer site).ofLp index := by
  obtain ⟨clip,cs,cb,eqn⟩ := bounded_germ smooth inside small
  let orig := model param (roundSection data rows) height
  let clipped := model param (roundSection data rows) clip
  have agree : uncurry orig =ᶠ[𝓝 site] uncurry clipped := by
    filter_upwards [eqn] with loc same
    exact congrArg (fun amount => FoldedLogMeridianModel.insert (FoldedLogMeridianWeights.radius param loc.1 •
      parallelSlice (sectionSlice (roundSection data rows)) loc.1 loc.2 amount, FoldedLogMeridianWeights.axis param loc.1)) same
  have dataAt (loc : Plane) (hx : loc ∈ strip) := model_regular hp tube regular buffer cs (fun time label _ => cb time label) hx
  have here := dataAt site inside
  dsimp only
  have hood := (isOpen_univ.prod isOpen_Ioo).mem_nhds inside
  refine ⟨here.1.congr_of_eventuallyEq agree, ?_, ?_, ?_⟩
  · filter_upwards [hood, agree] with loc hx same
    exact same ▸ (dataAt loc hx).2.1
  · filter_upwards [hood, eventually_eventually_nhds.mpr agree] with loc hx localEq
    have hc := dataAt loc hx
    change LinearIndependent ℝ (fun index : Fin 2 => fderiv ℝ (uncurry orig) loc (PlaneParametricEulerEquation.axis index))
    change uncurry orig =ᶠ[𝓝 loc] uncurry clipped at localEq
    rw [localEq.fderiv_eq]
    simpa only [PhysicalChamberJets.axis_eq_fderiv (hc.1.differentiableAt (by simp))] using hc.2.2.1
  · change 0 < uncurry orig site 2 ∧ _
    rw [agree.self_of_nhds]
    exact here.2.2.2

theorem trace_transfer (dim : ℕ) {data : MovingData} {param : ℝ} (hp : 0 < param) (tube : BufferedTube data param)
    {rows : BandRows} (cap : SmoothCapRows (fittedRows data param) rows) (buffer : SectionBuffer (roundSection data rows))
    (height : Field ℝ) {site : Plane} (inside : site ∈ strip)
    (modelSmooth : ContDiffAt ℝ ∞ (uncurry (model param (roundSection data rows) height)) site) (velocity : Vec 4) :
    let sectionMap := roundSection data rows
    let beta := sectionBeta sectionMap site.1 site.2
    let physical := physicalAngularGraph param sectionMap height
    let logGraph := model param sectionMap height
    ⟪velocity, compactNormal logGraph site.1 site.2⟫_ℝ * (physicalGeometry dim logGraph site.1 site.2).trace =
      ⟪velocity, compactNormal physical beta site.2⟫_ℝ * (physicalGeometry dim physical beta site.2).trace := by
  let sectionMap := roundSection data rows
  let physical := physicalAngularGraph param sectionMap height
  let logGraph := model param sectionMap height
  let pull := fun loc : Plane => (sectionBeta sectionMap loc.1 loc.2,loc.2)
  let push := FoldedEndpointGraphChart.coordinates sectionMap
  have hood := (isOpen_univ.prod isOpen_Ioo).mem_nhds inside
  have recover : push ∘ pull =ᶠ[𝓝 site] id := by
    filter_upwards [hood] with loc hx
    obtain ⟨_,pos,square⟩ := FoldedSquareInverse.sectionBeta_facts buffer loc.1 (valid_label hx)
    exact Prod.ext (log_of_level pos square) rfl
  have agree : uncurry logGraph =ᶠ[𝓝 site] uncurry physical ∘ pull := by
    filter_upwards [hood] with loc hx
    change model param (roundSection data rows) height loc.1 loc.2 = physicalAngularGraph param (roundSection data rows) height (sectionBeta (roundSection data rows) loc.1 loc.2) loc.2
    exact (model_eq_sample (data := data) (rows := rows) (label := loc.2) hp tube buffer height loc.1 (valid_label (site := loc) hx)).2
  have hb := (FoldedSquareInverse.sectionBeta_facts buffer site.1 (valid_label inside)).1
  have localPull : ContDiffAt ℝ 2 pull site :=
    ((FoldedInteriorAngularChart.beta_smooth_at data tube rows cap buffer site.1 site.2 inside.2).prodMk contDiffAt_snd).of_le (by simp)
  have localPush : ContDiffAt ℝ ∞ push (pull site) :=
    (FoldedEndpointGraphChart.chart_smooth hp tube (fun band => (cap band).1) buffer (site := pull site) hb (valid_label inside) 0).1
  have sourceHood : (Ioo (0:ℝ) (π/2) ×ˢ Ioo (0:ℝ) (π/6)) ∈ 𝓝 (pull site) := (isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hb,inside.2⟩
  have sourceEq : uncurry physical =ᶠ[𝓝 (pull site)] uncurry logGraph ∘ push := by
    filter_upwards [sourceHood] with loc hx
    exact sample_eq hp tube buffer height hx.1 (valid_label (show loc ∈ strip from ⟨trivial,hx.2⟩))
  have atBase : push (pull site) = site := recover.self_of_nhds
  have physicalSmooth : ContDiffAt ℝ 2 (uncurry physical) (pull site) :=
    (((atBase.symm ▸ modelSmooth).comp (pull site) localPush).congr_of_eventuallyEq sourceEq).of_le (by simp)
  exact MeridianTraceSpeedChange.field_change dim agree localPull physicalSmooth (localPush.differentiableAt (by simp)) recover velocity

end Cartan.FoldedEulerLocalModel
