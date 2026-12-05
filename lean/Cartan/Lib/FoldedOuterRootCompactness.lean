import Cartan.Lib.FoldedOuterRootSites
import Cartan.Lib.FoldedContactFrameCalculus
import Cartan.Lib.OuterRootTubeCoordinates

noncomputable section

open Set Filter Function Topology
open scoped ContDiff

namespace Cartan.FoldedOuterRootCompactness

open Folded SharpContinuation FoldedCenterPreparation FoldedOuterMeridian FoldedOuterRootSites
open OuterRootTubeCoordinates FoldedContactFrameCalculus FoldedGateNormalChart

variable {dim : ℕ} {moving : MovingData} {rows : BandRows} {axis : Vec dim}
  {cut : ℝ} {base : Set (Sphere (dim + 5))} {height : Field ℝ} {normal : Vec (dim + 6) → Vec (dim + 6)}

def logSite (site : Site) : Site := (Real.log site.1, site.2)

theorem log_expSite (site : Site) : logSite (expSite site) = site := by simp [logSite, expSite]

theorem exp_logSite {site : Site} (positive : 0 < site.1) : expSite (logSite site) = site := by
  simp [logSite, expSite, Real.exp_log positive]

theorem expSite_smooth : ContDiff ℝ ∞ expSite := by unfold expSite; fun_prop

theorem logSite_smooth (site : Site) : ContDiffAt ℝ ∞ logSite (expSite site) :=
  (contDiffAt_fst.log (Real.exp_pos site.1).ne').prodMk contDiffAt_snd

theorem chamber_near (positive : 0 < parameter dim) {site : Site}
    (inside : site ∈ logZone dim cut ×ˢ Ioo (0 : ℝ) (Real.pi / 6)) :
    ∀ᶠ other in 𝓝 (expSite site), 0 < other.1 ∧ logSite other ∈ logZone dim cut ×ˢ labels := by
  have zoneOpen : IsOpen (logZone dim cut) := isOpen_Ioi.preimage (continuous_iff_continuousAt.mpr fun time =>
    (BindingCollarRadiusCalculus.radius_hasDerivAt positive time).continuousAt)
  have interior : site.2 ∈ Ioo (-(Real.pi / 6)) (Real.pi / 6) := ⟨by linarith [inside.2.1, Real.pi_pos], inside.2.2⟩
  have near := (logSite_smooth site).continuousAt.eventually_mem
    ((zoneOpen.prod isOpen_Ioo).mem_nhds (log_expSite site ▸ (show site ∈ logZone dim cut ×ˢ Ioo (-(Real.pi / 6)) (Real.pi / 6) from ⟨inside.1, interior⟩)))
  have rad : ∀ᶠ other in 𝓝 (expSite site), 0 < other.1 := continuousAt_fst.eventually_const_lt (Real.exp_pos site.1)
  exact (rad.and near).mono
    fun _ both => ⟨both.1, both.2.1, Ioo_subset_Icc_self both.2.2⟩

theorem read_continuousAt {field : Field ℝ} (positive : 0 < parameter dim) {site : Site}
    (inside : site ∈ logZone dim cut ×ˢ Ioo (0 : ℝ) (Real.pi / 6))
    (continuous : ContinuousOn (uncurry field) (logZone dim cut ×ˢ labels)) :
    ContinuousAt (uncurry field ∘ logSite) (expSite site) := by
  have near := chamber_near positive inside
  have member : site ∈ logZone dim cut ×ˢ labels := log_expSite site ▸ near.self_of_nhds.2
  have tends : Tendsto logSite (𝓝 (expSite site)) (𝓝[logZone dim cut ×ˢ labels] site) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa only [log_expSite] using (logSite_smooth site).continuousAt.tendsto, near.mono fun _ h => h.2⟩
  change Tendsto _ _ (𝓝 (uncurry field (logSite (expSite site))))
  rw [log_expSite]
  exact Tendsto.comp (continuous site member) tends

theorem compact_sites (positive : 0 < parameter dim) (cutPos : 0 < cut) (tube : BufferedTube moving (parameter dim))
    (caps : SmoothCapRows (fittedRows moving (parameter dim)) rows) (buffer : SectionBuffer (roundSection moving rows))
    (unit : ‖axis‖ = 1) (presented : FoldedShortAngularCover.Presentation dim (roundSection moving rows) base height)
    (closed : IsClosed (Round.inSpace base)) : ∃ carrier : Set Input, IsCompact carrier ∧
      (∀ arg ∈ carrier, arg.1.2 ∈ labels ∧ chart moving rows (parameter dim) axis arg ∈ Round.inSpace base) ∧
      ∀ site ∈ logZone dim cut ×ˢ labels, (expSite site, uncurry height site) ∈ carrier := by
  obtain ⟨start, tail⟩ := BindingDecayPolarEstimates.radius_tail positive cutPos
  let box : Set Input := (Icc 0 (Real.exp start) ×ˢ labels) ×ˢ Icc (-(1 / 2^23)) (1 / 2^23)
  have compact : IsCompact box := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  let place := chart moving rows (parameter dim) axis
  have smooth : ContinuousOn place box := fun arg hv => (chart_smooth positive tube caps buffer unit arg hv.1.2).continuousAt.continuousWithinAt
  obtain ⟨other, isClosed, equal⟩ := continuousOn_iff_isClosed.mp smooth _ closed
  refine ⟨place ⁻¹' Round.inSpace base ∩ box, equal.symm ▸ compact.inter_left isClosed,
    fun _ hv => ⟨hv.2.1.2, hv.1⟩, ?_⟩
  intro site member
  have upper : site.1 ≤ start := le_of_not_gt fun above => (tail _ above.le).not_ge (show cut < FoldedBindingCollar.radiusAt (parameter dim) site.1 from member.1).le
  exact ⟨chart_mem_base positive tube caps buffer unit presented site member.2,
    ⟨⟨(Real.exp_pos _).le, Real.exp_le_exp.mpr upper⟩, member.2⟩, abs_le.mp (presented.jet.1 _ _ member.2)⟩

theorem transverse_differential (positive : 0 < parameter dim) (tube : BufferedTube moving (parameter dim))
    (caps : SmoothCapRows (fittedRows moving (parameter dim)) rows) (buffer : SectionBuffer (roundSection moving rows))
    (unit : ‖axis‖ = 1) (presented : FoldedShortAngularCover.Presentation dim (roundSection moving rows) base height)
    (signed : SignedHypersurface dim base normal) {width foot distance} (widthPos : 0 < width)
    (coords : Coordinates base normal width foot distance) (site : Site) (valid : site.2 ∈ labels) :
    let place := chart moving rows (parameter dim) axis
    let center := (expSite site, uncurry height site)
    let ray := fun amount => meridianPoint axis (FoldedAngularSpliceAssembly.sample (parameter dim) (roundSection moving rows) site.1 site.2 amount)
    fderiv ℝ (distance ∘ place) center (0, 1) = inner ℝ (normal (ray (uncurry height site))) (deriv ray (uncurry height site)) := by
  intro place center ray
  have member := chart_mem_base positive tube caps buffer unit presented site valid
  have distReg : ContDiffAt ℝ ∞ distance (place center) := by simpa [Round.normalPoint] using
    (coords.regular (place center) member 0 (by simpa using widthPos)).2
  have diff : DifferentiableAt ℝ place center := (chart_smooth positive tube caps buffer unit center valid).differentiableAt (by simp)
  have same : (fun amount => place (expSite site, amount)) = ray := funext (chart_exp positive tube buffer axis site valid)
  have rate := (diff.hasFDerivAt.comp_hasDerivAt (uncurry height site)
    ((hasDerivAt_const (uncurry height site) (expSite site)).prodMk (hasDerivAt_id (uncurry height site)))).deriv
  change deriv (fun amount => place (expSite site, amount)) (uncurry height site) = fderiv ℝ place center (0, 1) at rate
  rw [same] at rate
  rw [fderiv_comp center (distReg.differentiableAt (by simp)) diff, ContinuousLinearMap.comp_apply,
    coords.differential widthPos signed.closed signed.unit member, ← rate, chart_exp positive tube buffer axis site valid]

theorem log_jet {angle height : Field ℝ} (site : Site) {tolerance : ℝ}
    (angleSmooth : ContDiffAt ℝ ∞ (uncurry angle ∘ logSite) (expSite site))
    (heightSmooth : ContDiffAt ℝ ∞ (uncurry height ∘ logSite) (expSite site))
    (close : ‖fderiv ℝ (uncurry angle ∘ logSite) (expSite site) - fderiv ℝ (uncurry height ∘ logSite) (expSite site)‖ < tolerance) :
    ContDiffAt ℝ ∞ (uncurry angle) site ∧
    |derivAxis 0 angle site.1 site.2 - derivAxis 0 height site.1 site.2| ≤ Real.exp site.1 * tolerance ∧
    |derivAxis 1 angle site.1 site.2 - derivAxis 1 height site.1 site.2| ≤ tolerance := by
  let difference := fderiv ℝ (uncurry angle ∘ logSite) (expSite site) - fderiv ℝ (uncurry height ∘ logSite) (expSite site)
  have undo (field : Field ℝ) : (uncurry field ∘ logSite) ∘ expSite = uncurry field := funext fun arg => congrArg (uncurry field) (log_expSite arg)
  have smooth := angleSmooth.comp site expSite_smooth.contDiffAt
  rw [undo] at smooth
  refine ⟨smooth, ?_⟩
  let linear := ((Real.exp site.1) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have coord : HasFDerivAt expSite linear site := hasFDerivAt_fst.exp.prodMk hasFDerivAt_snd
  have rate (field : Field ℝ) (reg : ContDiffAt ℝ ∞ (uncurry field ∘ logSite) (expSite site)) (index : Fin 2) :
      derivAxis index field site.1 site.2 = fderiv ℝ (uncurry field ∘ logSite) (expSite site) (linear (axisVector index)) := by
    have chain := (reg.differentiableAt (by simp)).hasFDerivAt.comp site coord
    rw [undo] at chain
    rw [partial_eq chain.differentiableAt, chain.fderiv, ContinuousLinearMap.comp_apply]
  have estimate (idx : Fin 2) := difference.le_opNorm (linear (axisVector idx))
  constructor
  · rw [rate angle angleSmooth 0, rate height heightSmooth 0]
    refine (estimate 0).trans ?_
    have normEq : ‖linear (axisVector 0)‖ = Real.exp site.1 := by simp [linear, axisVector, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), (Real.exp_pos _).le]
    rw [normEq, mul_comm]; exact mul_le_mul_of_nonneg_left close.le (Real.exp_pos _).le
  · rw [rate angle angleSmooth 1, rate height heightSmooth 1]
    refine (estimate 1).trans ?_
    simpa [linear, axisVector] using close.le

end Cartan.FoldedOuterRootCompactness
