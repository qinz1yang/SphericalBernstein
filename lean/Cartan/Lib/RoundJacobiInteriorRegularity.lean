import Cartan.Proof.weak_trace_ball_smooth_interior_rep
import Cartan.Lib.PhysicalHessianChartHolder
import Cartan.Lib.CompactSchauderFieldBounds

noncomputable section

open Set Metric MeasureTheory Filter InnerProductSpace Topology
open scoped ContDiff

namespace Cartan.RoundJacobiInteriorRegularity

open WeakTraceBallApproximation DivergenceJets EllipticRegularity

variable {dim : ℕ} {domain : Set (Vec dim)}

theorem smooth_on_ball {center : Vec dim} {radius lower bound : ℝ} {data : SmoothData dim}
    {field : Vec dim → ℝ} (dimension : 2 < dim) (radiusPos : 0 < radius) (lowerPos : 0 < lower)
    (control : Control (ball center radius) lower bound data)
    (regular : ∀ point ∈ closedBall center radius, ContDiffAt ℝ 2 field point)
    (equation : ∀ point ∈ ball center radius,
      EllipticRegularity.fieldDivergence (fun site => data.principal site (gradient field site)) point =
        data.potential point * field point - data.load point) : ContDiffOn ℝ ∞ field (ball center radius) := by
  let _ : NeZero dim := ⟨by omega⟩
  let flux := fun site => data.principal site (gradient field site)
  have gradRegular (site) (member : site ∈ closedBall center radius) : ContDiffAt ℝ 1 (gradient field) site :=
    (toDual ℝ (Vec dim)).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp site
      ((regular site member).fderiv_right (by decide))
  have fluxRegular (site) (member : site ∈ closedBall center radius) : ContDiffAt ℝ 1 flux site :=
    (data.principalSmooth.of_le (by simp)).contDiffAt.clm_apply (gradRegular site member)
  have fieldCont : ContinuousOn field (closedBall center radius) :=
    fun site member => (regular site member).continuousAt.continuousWithinAt
  have gradCont : ContinuousOn (gradient field) (closedBall center radius) :=
    fun site member => (gradRegular site member).continuousAt.continuousWithinAt
  have gradLp : MemLp (gradient field) 2 (volume.restrict (ball center radius)) := by
    let _ : IsFiniteMeasure (volume.restrict (ball center radius)) := ⟨by simpa using measure_ball_lt_top (μ := volume)⟩
    obtain ⟨bound, estimate⟩ := (isCompact_closedBall center radius).exists_bound_of_continuousOn gradCont
    apply MemLp.of_bound ((gradCont.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball) bound
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_ball (x := center) (ε := radius))] with site hs
    exact estimate site (ball_subset_closedBall hs)
  have weak : WeakSolutionOn (ball center radius) data field (gradient field) := by
    refine ⟨memLp_on_ball_of_continuousOn_closedBall fieldCont, gradLp,
      (classicalBallWitness (fun site member => (regular site member).of_le (by decide))).isWeakGrad, ?_⟩
    intro probe probeRegular compact inside
    have fluxCont : ContinuousOn flux (closedBall center radius) :=
      fun site member => (fluxRegular site member).continuousAt.continuousWithinAt
    have fluxInt := (ContinuousOn.integrableOn_compact (μ := volume) (isCompact_closedBall center radius)
      ((probeRegular.continuous_fderiv (by simp)).continuousOn.clm_apply fluxCont)).mono_set ball_subset_closedBall
    have potentialInt := (ContinuousOn.integrableOn_compact (μ := volume) (isCompact_closedBall center radius)
      ((data.potentialSmooth.continuous.continuousOn.mul fieldCont).mul probeRegular.continuous.continuousOn)).mono_set
      ball_subset_closedBall
    change IntegrableOn (fun site => data.potential site * field site * probe site) (ball center radius) at potentialInt
    have loadInt := (integrable_mul_local_test (data.loadSmooth.continuous.continuousOn (s := ball center radius))
      probeRegular.continuous compact inside).integrableOn (s := ball center radius)
    have parts := fieldDivergence_weak isOpen_ball
      (fun site member => (fluxRegular site (ball_subset_closedBall member)).contDiffWithinAt)
      (probeRegular.of_le (by simp)) compact inside
    have pairing : (∫ site in ball center radius, DivergenceJets.fieldDivergence flux site * probe site) =
        (∫ site in ball center radius, data.potential site * field site * probe site) -
        ∫ site in ball center radius, data.load site * probe site := by
      rw [← integral_sub potentialInt loadInt]
      apply setIntegral_congr_fun measurableSet_ball
      intro site member
      change DivergenceJets.fieldDivergence flux site * probe site = _
      rw [← PhysicalHessianChartHolder.divergence_eq ((fluxRegular site (ball_subset_closedBall member)).differentiableAt
        one_ne_zero)]
      change EllipticRegularity.fieldDivergence (fun pos => data.principal pos (gradient field pos)) site * probe site = _
      rw [equation site member, sub_mul]
    simp only [inner_gradient_right, RCLike.conj_to_real]
    change (∫ site in ball center radius, fderiv ℝ probe site (flux site) + data.potential site * field site * probe site) = _
    rw [integral_add fluxInt potentialInt, parts, pairing]
    ring
  obtain ⟨rep, result, equal, _⟩ := Proof.weak_trace_ball_smooth_interior_rep dim dimension center radius lower bound
    data field (gradient field) radiusPos lowerPos control weak
  exact result.smooth.congr (fun point member => Measure.eqOn_open_of_ae_eq equal isOpen_ball
    (fieldCont.mono ball_subset_closedBall) result.smooth.continuousOn member)

private theorem extend_smooth {Target : Type*} [NormedAddCommGroup Target] [NormedSpace ℝ Target]
    {field : Vec dim → Target} (openDom : IsOpen domain) (smooth : ContDiffOn ℝ ∞ field domain)
    {compact : Set (Vec dim)} (small : IsCompact compact) (inside : compact ⊆ domain) :
    ∃ ext : Vec dim → Target, ContDiff ℝ ∞ ext ∧ EqOn ext field compact := by
  obtain ⟨cut, cutSmooth, _, one, support, _⟩ := TraceRegularity.Analysis.exists_bump_compact small openDom inside
  refine ⟨fun point => cut point • field point, contDiff_iff_contDiffAt.mpr ?_, ?_⟩
  · intro point
    by_cases member : point ∈ tsupport cut
    · exact cutSmooth.contDiffAt.smul (smooth.contDiffAt (openDom.mem_nhds (support member)))
    · apply (contDiffAt_const (c := (0 : Target))).congr_of_eventuallyEq
      filter_upwards [(isClosed_closure (s := Function.support cut)).isOpen_compl.mem_nhds member] with site outside
      simp [image_eq_zero_of_notMem_tsupport (f := cut) outside]
  · intro point member
    simp [one.self_of_nhdsSet member]

theorem smooth_of_elliptic_equation {field load potential : Vec dim → ℝ}
    {principal : Vec dim → Vec dim →L[ℝ] Vec dim} (dimension : 2 < dim) (openDom : IsOpen domain)
    (reg : ContDiffOn ℝ 2 field domain) (principalSmooth : ContDiffOn ℝ ∞ principal domain)
    (potentialSmooth : ContDiffOn ℝ ∞ potential domain) (loadSmooth : ContDiffOn ℝ ∞ load domain)
    (symmetric : ∀ point ∈ domain, ∀ left right, inner ℝ (principal point left) right = inner ℝ left (principal point right))
    (positive : ∀ point ∈ domain, ∀ vec ≠ 0, 0 < inner ℝ (principal point vec) vec)
    (equation : ∀ point ∈ domain, EllipticRegularity.fieldDivergence (fun site => principal site (gradient field site)) point =
      potential point * field point - load point) : ContDiffOn ℝ ∞ field domain := by
  intro point member
  obtain ⟨radius, radiusPos, inside⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (openDom.mem_nhds member)
  let disk := closedBall point radius
  let outer := ball point radius
  have diskCompact : IsCompact disk := isCompact_closedBall ..
  obtain ⟨principalExt, principalReg, principalEq⟩ := extend_smooth openDom principalSmooth diskCompact inside
  obtain ⟨potentialExt, potentialReg, potentialEq⟩ := extend_smooth openDom potentialSmooth diskCompact inside
  obtain ⟨loadExt, loadReg, loadEq⟩ := extend_smooth openDom loadSmooth diskCompact inside
  let data : SmoothData dim := ⟨principalExt, potentialExt, loadExt, principalReg, potentialReg, loadReg⟩
  obtain ⟨lower, _, lowerPos, _, elliptic⟩ := CompactSchauderFieldBounds.finiteCompactEllipticity diskCompact
    (fun _ : Unit => principalExt) (fun _ => principalReg.continuous.continuousOn)
    (fun _ site hs => by rw [principalEq hs]; exact positive site (inside hs))
  have jet {Target : Type} [NormedAddCommGroup Target] [NormedSpace ℝ Target] (order : ℕ)
      {value : Vec dim → Target} (valueSmooth : ContDiff ℝ ∞ value) :
      ∃ bound, HolderJetBound outer order (1 / 8) bound value :=
    PhysicalHessianChartHolder.compact_jet_bound isOpen_univ ball_subset_closedBall (subset_univ disk) diskCompact
      (localHolder_of_succ isOpen_univ (by norm_num) (by norm_num) ((valueSmooth.of_le (by simp)).contDiffOn))
  obtain ⟨principalBound, principalJet⟩ := jet 1 principalReg
  obtain ⟨potentialBound, potentialJet⟩ := jet 0 potentialReg
  obtain ⟨loadBound, loadJet⟩ := jet 0 loadReg
  let cap := max (max principalBound potentialBound) loadBound
  have increase {Target : Type} [NormedAddCommGroup Target] [NormedSpace ℝ Target] {value : Vec dim → Target}
      {order : ℕ} {bound : ℝ} (control : HolderJetBound outer order (1 / 8) bound value) (le : bound ≤ cap) :
      HolderJetBound outer order (1 / 8) cap value :=
    ⟨control.regular, fun idx deg site hs => (control.bounded idx deg site hs).trans le,
      fun site hs other ho => (control.holder site hs other ho).trans (mul_le_mul_of_nonneg_right le (by positivity))⟩
  have control : Control outer lower cap data := by
    refine ⟨fun site hs => ?_, fun site hs vec => (elliptic () site (ball_subset_closedBall hs) vec).1,
      increase principalJet ((le_max_left ..).trans (le_max_left ..)),
      increase potentialJet ((le_max_right ..).trans (le_max_left ..)), increase loadJet (le_max_right ..)⟩
    change ∀ left right, inner ℝ (principalExt site left) right = inner ℝ left (principalExt site right)
    rw [principalEq (ball_subset_closedBall hs)]
    exact symmetric site (inside (ball_subset_closedBall hs))
  apply ContDiffAt.contDiffWithinAt
  apply ContDiffOn.contDiffAt (s := outer) _ (ball_mem_nhds point radiusPos)
  apply smooth_on_ball dimension radiusPos lowerPos control (fun site hs => reg.contDiffAt (openDom.mem_nhds (inside hs)))
  intro site hs
  have germ : (fun pos => data.principal pos (gradient field pos)) =ᶠ[𝓝 site]
      fun pos => principal pos (gradient field pos) := by
    filter_upwards [isOpen_ball.mem_nhds hs] with pos hp
    exact DFunLike.congr_fun (principalEq (ball_subset_closedBall hp)) _
  have divEq : EllipticRegularity.fieldDivergence (fun pos => data.principal pos (gradient field pos)) site =
      EllipticRegularity.fieldDivergence (fun pos => principal pos (gradient field pos)) site := by
    apply Finset.sum_congr rfl
    intro index _
    exact DFunLike.congr_fun (germ.fun_comp (fun value : Vec dim => value index)).fderiv_eq _
  rw [divEq, equation site (inside (ball_subset_closedBall hs))]
  change _ = potentialExt site * _ - loadExt site
  rw [potentialEq (ball_subset_closedBall hs), loadEq (ball_subset_closedBall hs)]

end Cartan.RoundJacobiInteriorRegularity
