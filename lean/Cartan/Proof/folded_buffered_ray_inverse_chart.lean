import Cartan.Spec.folded_buffered_ray_inverse_chart
import Cartan.Lib.FoldedEndpointAngularFrame
import Cartan.Lib.FoldedInteriorAngularChart
import Cartan.Lib.FoldedSignedParallelCoordinates
import Cartan.Lib.BindingRadiusDifferential
import Cartan.Lib.BoundarylessFullRankImmersion
import Cartan.Lib.BoundarylessImmersionLocalEquivalence
import Cartan.Lib.InjectiveLocalDiffeomorphImage

noncomputable section

open Set Filter Function Manifold
open scoped ContDiff Topology Manifold

namespace Cartan.Proof

open Folded FoldedCenterPreparation FoldedTestMeridian FoldedEndpointAngularFrame
open FoldedBindingCollar FoldedSignedParallelCoordinates

private def readPolar (param : ℝ) (point : Vec 3) : ℝ × Vec 3 :=
  (Real.log (param / ‖point‖ ^ 2 - param) / 2, ‖point‖⁻¹ • point)

private theorem radialArgument {param : ℝ} (positive : 0 < param) (time : ℝ) :
    param / radiusAt param time ^ 2 - param = Real.exp (2 * time) := by
  rw [BindingRadiusDifferential.radius_sq positive]
  field_simp [positive.ne', show param + Real.exp (2 * time) ≠ 0 by positivity]
  ring

private theorem polar_at_ray {param time : ℝ} (positive : 0 < param) {point : Vec 3}
    (unit : ‖point‖ = 1) :
    readPolar param (radiusAt param time • point) = (time, point) ∧
      ContDiffAt ℝ ∞ (readPolar param) (radiusAt param time • point) := by
  have radPos := BindingRadiusDifferential.radius_pos positive time
  have length : ‖radiusAt param time • point‖ = radiusAt param time := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos radPos, unit, mul_one]
  have nonzero : ‖radiusAt param time • point‖ ≠ 0 := length.trans_ne radPos.ne'
  have argument : param / ‖radiusAt param time • point‖ ^ 2 - param ≠ 0 := by
    rw [length, radialArgument positive]; exact (Real.exp_pos _).ne'
  constructor
  · simp only [readPolar, length, radialArgument positive, Real.log_exp, inv_smul_smul₀ radPos.ne']
    congr 1
    ring
  · have ns : ContDiffAt ℝ ∞ (fun vec : Vec 3 => ‖vec‖) (radiusAt param time • point) :=
      contDiffAt_id.norm ℝ (norm_ne_zero_iff.mp nonzero)
    have hs := (contDiffAt_const (c := param)).div (ns.pow 2) (pow_ne_zero 2 nonzero)
    exact (((hs.sub contDiffAt_const).log argument).div_const 2).prodMk ((ns.inv nonzero).smul contDiffAt_id)

private theorem testRaySmooth {moving : MovingData} {param : ℝ} (positive : 0 < param)
    (tube : BufferedTube moving param) {rows : BandRows} (regular : ∀ band, ContDiff ℝ ∞ (rows band))
    (buffer : SectionBuffer (roundSection moving rows)) (site : Site) (label : site.1.2 ∈ SharpContinuation.labels) :
    ContDiffAt ℝ ∞ (ray param (roundSection moving rows)) site := by
  have position := (log_slice tube regular buffer site.1.1 label).1.comp (f := Prod.fst) site contDiffAt_fst
  have normal := (log_normal tube regular buffer site.1.1 label).1.comp (f := Prod.fst) site contDiffAt_fst
  have radial : ContDiffAt ℝ ∞ (fun arg : Site => radiusAt param arg.1.1) site := by
    unfold radiusAt; fun_prop (disch := positivity)
  exact radial.smul ((contDiffAt_snd.cos.smul position).add (contDiffAt_snd.sin.smul normal))

private theorem testRayRank {moving : MovingData} {param : ℝ} (positive : 0 < param)
    (tube : BufferedTube moving param) {rows : BandRows} (regular : ∀ band, ContDiff ℝ ∞ (rows band))
    (buffer : SectionBuffer (roundSection moving rows)) (site : Site) (member : site ∈ openTube) :
    Injective (fderiv ℝ (ray param (roundSection moving rows)) site) := by
  let points := sectionSlice (roundSection moving rows)
  let mapping := ray param (roundSection moving rows)
  let assoc := ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ
  have label : site.1.2 ∈ SharpContinuation.labels := Ioo_subset_Icc_self member.1.2
  have nearUnit : ∀ᶠ pos in 𝓝 site.1.2, ‖points site.1.1 pos‖ = 1 := by
    filter_upwards [isOpen_Ioo.mem_nhds member.1.2] with pos inside
    exact (log_slice tube regular buffer site.1.1 (Ioo_subset_Icc_self inside)).2
  obtain ⟨lower, lowerPos, bound⟩ := FoldedInteriorAngularChart.stretch_at_time buffer
  have speed := (bound site.1.1 site.1.2 site.2 label (abs_le.mpr (Ioo_subset_Icc_self member.2))).1
  have chartRank : Injective (fderiv ℝ (chart points) (assoc site)) :=
    chart_injective_derivative site.1.1 site.1.2 site.2 (log_slice tube regular buffer site.1.1 label).1
      nearUnit (log_immersed buffer site.1.1 label) (norm_pos_iff.mp (lowerPos.trans_le speed))
  have polar (arg : Site) (valid : arg.1.2 ∈ SharpContinuation.labels) :=
    polar_at_ray (time := arg.1.1) positive (parallel_unit tube regular buffer arg.1.1 valid arg.2)
  have tubeOpen : IsOpen openTube := (isOpen_univ.prod isOpen_Ioo).prod isOpen_Ioo
  have agree : readPolar param ∘ mapping =ᶠ[𝓝 site] chart points ∘ assoc := by
    filter_upwards [tubeOpen.mem_nhds member] with arg valid
    exact (polar arg (Ioo_subset_Icc_self valid.1.2)).1
  have combined : Injective (fderiv ℝ (readPolar param ∘ mapping) site) := by
    rw [agree.fderiv_eq, assoc.comp_right_fderiv]
    exact chartRank.comp assoc.injective
  rw [fderiv_comp site ((polar site label).2.differentiableAt (by simp))
    ((testRaySmooth positive tube regular buffer site label).differentiableAt (by simp))] at combined
  exact fun _ _ equal => combined (congrArg (fderiv ℝ (readPolar param) (mapping site)) equal)

theorem folded_buffered_ray_inverse_chart : Cartan.Spec.folded_buffered_ray_inverse_chart := by
  intro moving param positive tube rows regular sectionMap buffer rayMap injected
  let mapping := ray param (roundSection moving rows)
  have smooth (site : Site) (inside : site.1.2 ∈ Ioo (-(Real.pi / 6)) (Real.pi / 6)) :
      ContDiffAt ℝ ∞ mapping site := testRaySmooth positive tube regular buffer site (Ioo_subset_Icc_self inside)
  have tubeOpen : IsOpen openTube := (isOpen_univ.prod isOpen_Ioo).prod isOpen_Ioo
  have subset : openTube ⊆ closedTube := by
    intro site mem
    exact ⟨⟨mem.1.1, Ioo_subset_Icc_self mem.1.2⟩, Ioo_subset_Icc_self mem.2⟩
  have unique : InjOn mapping openTube := injected.mono subset
  have regularOn : ContDiffOn ℝ ∞ mapping openTube := fun site mem => (smooth site mem.1.2).contDiffWithinAt
  have charts (site : Site) (mem : site ∈ openTube) :
      IsLocalDiffeomorphAt 𝓘(ℝ, Site) 𝓘(ℝ, Vec 3) ∞ mapping site := by
    apply BoundarylessImmersionLocalEquivalence.isLocalDiffeomorphAt_of_isImmersionAt_of_finrank_eq
    · simp [Site, Vec, Module.finrank_prod]
    exact BoundarylessFullRankImmersion.isImmersionAt_of_injective_hasFDerivAt (by simp) tubeOpen mem regularOn
      ((smooth site mem.1.2).differentiableAt (by simp)).hasFDerivAt (testRayRank positive tube regular buffer site mem)
  obtain ⟨imageOpen, inverseSmooth⟩ := InjectiveLocalDiffeomorphImage.open_image_and_smooth_inverse tubeOpen unique charts
  exact ⟨smooth, imageOpen, invFunOn mapping openTube, unique.leftInvOn_invFunOn, inverseSmooth.contDiffOn⟩

end Cartan.Proof
