import Cartan.Lib.CompactScalarGraphRoots

noncomputable section

open Set Filter Topology Function
open scoped ContDiff

namespace Cartan.CompactScalarFootPerturbation

open CompactScalarGraphRoots

variable {Base Foot : Type*} [NormedAddCommGroup Base] [NormedSpace ℝ Base]
  [NormedAddCommGroup Foot] [NormedSpace ℝ Foot] {carrier : Set Foot}

structure Chart (Base Foot : Type*) [NormedAddCommGroup Base] [NormedSpace ℝ Base]
    [NormedAddCommGroup Foot] [NormedSpace ℝ Foot] (carrier : Set Foot) where
  sites : Set Base
  openSites : IsOpen sites
  center : Base → ℝ
  smoothCenter : ContDiffOn ℝ ∞ center sites
  domain : Set (Base × ℝ)
  openDomain : IsOpen domain
  graph_mem : ∀ point ∈ sites, (point, center point) ∈ domain
  foot : Base × ℝ → Foot
  mass : Base × ℝ → ℝ
  smoothFoot : ContDiffOn ℝ ∞ foot domain
  smoothMass : ContDiffOn ℝ ∞ mass domain
  foot_mem : MapsTo foot domain carrier
  zero : ∀ point ∈ sites, mass (point, center point) = 0
  transverse : ∀ point ∈ sites, fderiv ℝ mass (point, center point) (0, 1) ≠ 0

variable (chart : Chart Base Foot carrier)

def perturbed (offset : Foot → ℝ) (pair : Base × ℝ) : ℝ := chart.mass pair - offset (chart.foot pair)

def linear (pair : Base × ℝ) (jet : Foot →L[ℝ] ℝ) : Base × ℝ →L[ℝ] ℝ :=
  fderiv ℝ chart.mass pair - jet.comp (fderiv ℝ chart.foot pair)

def rate (point : Base) := fderiv ℝ chart.mass (point, chart.center point) (0, 1)

theorem regular {offset : Foot → ℝ} (smooth : ContDiff ℝ ∞ offset) {pair : Base × ℝ}
    (member : pair ∈ chart.domain) :
    ContDiffAt ℝ ∞ (perturbed chart offset) pair ∧
    fderiv ℝ (perturbed chart offset) pair = linear chart pair (fderiv ℝ offset (chart.foot pair)) := by
  have hm := chart.smoothMass.contDiffAt (chart.openDomain.mem_nhds member)
  have hp := chart.smoothFoot.contDiffAt (chart.openDomain.mem_nhds member)
  exact ⟨hm.sub (smooth.contDiffAt.comp pair hp), ((hm.differentiableAt (by simp)).hasFDerivAt.sub
    (((smooth.differentiable (by simp) _).hasFDerivAt).comp pair (hp.differentiableAt (by simp)).hasFDerivAt)).fderiv⟩

private theorem rate_cont {point : Base} (inside : point ∈ chart.sites) : ContinuousAt (rate chart) point := by
  have near := chart.openDomain.mem_nhds (chart.graph_mem point inside)
  have cont := chart.smoothCenter.continuousOn.continuousAt (chart.openSites.mem_nhds inside)
  exact (((chart.smoothMass.contDiffAt near).continuousAt_fderiv (by simp)).comp (f := fun other : Base => (other, chart.center other))
    (continuousAt_id.prodMk cont)).clm_apply continuousAt_const

private def fits (tolerance floor : ℝ) (args : Base × (ℝ × (Foot →L[ℝ] ℝ))) : Prop :=
  let point := args.1
  let pair := (point, chart.center point + args.2.1)
  let op := linear chart pair args.2.2
  point ∈ chart.sites ∧ pair ∈ chart.domain ∧ floor < |rate chart point| ∧
    1 / 2 < op (0, 1) / rate chart point ∧ ‖rootJet op - fderiv ℝ chart.center point‖ < tolerance

private theorem fits_near {tolerance floor : ℝ} (tolPos : 0 < tolerance) {point : Base}
    (inside : point ∈ chart.sites) (above : floor < |rate chart point|) :
    ∀ᶠ args in 𝓝 (point, (0, 0)), fits chart tolerance floor args := by
  let graph := (point, chart.center point)
  let source := (point, ((0 : ℝ), (0 : Foot →L[ℝ] ℝ)))
  let place := fun args : Base × (ℝ × (Foot →L[ℝ] ℝ)) => (args.1, chart.center args.1 + args.2.1)
  let op := fun args : Base × (ℝ × (Foot →L[ℝ] ℝ)) => linear chart (place args) args.2.2
  have graphEq : place source = graph := by simp [place, source, graph]
  have baseOp : op source = fderiv ℝ chart.mass graph := by simp [op, source, linear, place, graph]
  have near := chart.openDomain.mem_nhds (chart.graph_mem point inside)
  have whereSite := chart.openSites.mem_nhds inside
  have cent := chart.smoothCenter.contDiffAt whereSite
  have placeCont : ContinuousAt place source := continuousAt_fst.prodMk
    ((cent.continuousAt.comp continuousAt_fst).add continuousAt_snd.fst)
  have opCont : ContinuousAt op source := by
    have cm := (chart.smoothMass.contDiffAt near).continuousAt_fderiv (by simp)
    have cp := (chart.smoothFoot.contDiffAt near).continuousAt_fderiv (by simp)
    change ContinuousAt (fderiv ℝ chart.mass) graph at cm
    change ContinuousAt (fderiv ℝ chart.foot) graph at cp
    rw [← graphEq] at cm cp
    exact (cm.comp (f := place) placeCont).sub (continuousAt_snd.snd.clm_comp (cp.comp (f := place) placeCont))
  have nz := chart.transverse point inside
  have opNz : op source (0, 1) ≠ 0 := baseOp ▸ nz
  have rateC : ContinuousAt (fun args : Base × (ℝ × (Foot →L[ℝ] ℝ)) => rate chart args.1) source :=
    (rate_cont chart inside).comp (x := source) (f := Prod.fst) continuousAt_fst
  have ratioC := (opCont.clm_apply (continuousAt_const (y := ((0 : Base), (1 : ℝ))))).div rateC nz
  have ratio : 1 / 2 < op source (0, 1) / rate chart point := by
    rw [baseOp, rate, div_self nz]; norm_num
  have rootEq := rootJet_eq ((chart.smoothMass.contDiffAt near).differentiableAt (by simp))
    (cent.differentiableAt (by simp)) (eventually_of_mem whereSite chart.zero) nz
  have deltaC := (((rootJet_continuous opNz).comp opCont).sub
    ((cent.continuousAt_fderiv (by simp)).comp (x := source) (f := Prod.fst) continuousAt_fst)).norm
  have delta : ‖rootJet (op source) - fderiv ℝ chart.center point‖ < tolerance := by
    rw [baseOp, rootEq, sub_self, norm_zero]; exact tolPos
  have loc : Tendsto place (𝓝 source) (𝓝 graph) := graphEq ▸ placeCont.tendsto
  filter_upwards [continuous_fst.continuousAt (x := source) whereSite, loc.eventually near,
    rateC.abs.eventually_const_lt above, ratioC.eventually_const_lt ratio, deltaC.eventually_lt_const delta]
    with args hs hd hr hv hj using ⟨hs, hd, hr, hv, hj⟩

theorem stable [CompleteSpace Base] {compact : Set Base} (hc : IsCompact compact) (contains : compact ⊆ chart.sites)
    {tolerance : ℝ} (tolPos : 0 < tolerance) : ∃ width > (0 : ℝ), width < tolerance ∧ ∃ radius > (0 : ℝ),
      ∀ offset : Foot → ℝ, ContDiff ℝ ∞ offset → (∀ foot ∈ carrier,
        |offset foot| < radius ∧ ‖fderiv ℝ offset foot‖ < radius) → ∃ root : Base → ℝ,
        ∀ point ∈ compact, |root point - chart.center point| < width ∧
          (point, root point) ∈ chart.domain ∧ perturbed chart offset (point, root point) = 0 ∧
          ContDiffAt ℝ ∞ root point ∧ ‖fderiv ℝ root point - fderiv ℝ chart.center point‖ < tolerance ∧
          ∀ other, |other - chart.center point| ≤ width → perturbed chart offset (point, other) = 0 → other = root point := by
  classical
  have contRate : ContinuousOn (fun point => |rate chart point|) compact := fun point mem =>
    ((rate_cont chart (contains mem)).abs).continuousWithinAt
  obtain ⟨lower, lowerPos, lowerBound⟩ := hc.exists_forall_le' contRate
    (fun point mem => abs_pos.mpr (chart.transverse point (contains mem)))
  let floor := lower / 2
  have floorPos : 0 < floor := half_pos lowerPos
  obtain ⟨region, opened, inRegion, delta, deltaPos, good⟩ := uniform_neighborhood hc
    (fun point mem => fits_near chart tolPos (contains mem) ((half_lt_self lowerPos).trans_le (lowerBound point mem)))
  let width := min delta tolerance / 2
  have widthPos : 0 < width := half_pos (lt_min deltaPos tolPos)
  have wlt : width < delta := (half_lt_self (lt_min deltaPos tolPos)).trans_le (min_le_left ..)
  have wt : width < tolerance := (half_lt_self (lt_min deltaPos tolPos)).trans_le (min_le_right ..)
  let radius := min delta (floor * width / 2)
  have radiusPos : 0 < radius := lt_min deltaPos (half_pos (mul_pos floorPos widthPos))
  refine ⟨width, widthPos, wt, radius, radiusPos, ?_⟩
  intro offset smooth small
  let field := perturbed chart offset
  have bounds (point : Base) (mem : point ∈ region) (value : ℝ) (close : |value - chart.center point| ≤ width)
      (jet : Foot →L[ℝ] ℝ) (short : ‖jet‖ < delta) :
      point ∈ chart.sites ∧ (point, value) ∈ chart.domain ∧ floor < |rate chart point| ∧
      1 / 2 < linear chart (point, value) jet (0, 1) / rate chart point ∧
      ‖rootJet (linear chart (point, value) jet) - fderiv ℝ chart.center point‖ < tolerance := by
    have nearby : dist (value - chart.center point, jet) (0, 0) < delta := by
      simpa only [Prod.dist_eq, dist_zero_right, Real.norm_eq_abs, max_lt_iff] using And.intro (close.trans_lt wlt) short
    simpa only [fits, add_sub_cancel] using good point mem (value - chart.center point, jet) nearby
  have zeroJet : ‖(0 : Foot →L[ℝ] ℝ)‖ < delta := by simpa using deltaPos
  have middle (point : Base) : |chart.center point - chart.center point| ≤ width := by simpa using widthPos.le
  have inSites : region ⊆ chart.sites := fun point mem => (bounds point mem _ (middle _) 0 zeroJet).1
  have inDom (point : Base) (mem : point ∈ region) (value : ℝ) (near : |value - chart.center point| ≤ width) :=
    (bounds point mem value near 0 zeroJet).2.1
  have dataAt (point : Base) (mem : point ∈ region) (value : ℝ) (near : |value - chart.center point| ≤ width) :
      ContDiffAt ℝ ∞ field (point, value) ∧ 1 / 2 < fderiv ℝ field (point, value) (0, 1) / rate chart point ∧
      ‖rootJet (fderiv ℝ field (point, value)) - fderiv ℝ chart.center point‖ < tolerance := by
    have hd := inDom point mem value near
    obtain ⟨reg, eqn⟩ := regular chart smooth hd
    exact ⟨reg, eqn.symm ▸ (bounds point mem value near _ ((small _ (chart.foot_mem hd)).2.trans_le (min_le_left ..))).2.2.2⟩
  have roots (point : Base) (mem : point ∈ region) : ∃ root, |root - chart.center point| < width ∧ field (point, root) = 0 ∧
      ∀ other, |other - chart.center point| ≤ width → field (point, other) = 0 → other = root := by
    have atCenter := bounds point mem _ (middle point) 0 zeroJet
    have pos := floorPos.trans atCenter.2.2.1
    have nonzero := abs_pos.mp pos
    let normalized := fun value => field (point, value) / rate chart point
    have bound : |normalized (chart.center point)| < width / 2 := by
      change |(chart.mass (point, chart.center point) - offset (chart.foot (point, chart.center point))) / _| < _
      rw [chart.zero point atCenter.1, zero_sub, abs_div, abs_neg, div_lt_iff₀ pos]
      have tiny := (small _ (chart.foot_mem atCenter.2.1)).1.trans_le (min_le_right ..)
      nlinarith only [tiny, mul_le_mul_of_nonneg_right atCenter.2.2.1.le widthPos.le]
    have ds (value : ℝ) (near : |value - chart.center point| ≤ width) := (dataAt point mem value near).1
    obtain ⟨root, close, zero, only⟩ := bracket widthPos bound (by
      intro value near
      have hd := ((ds value near).differentiableAt (by simp)).hasFDerivAt.comp value (hasFDerivAt_prodMk_right ..)
      have line : HasDerivAt normalized (fderiv ℝ field (point, value) (0, 1) / rate chart point) value :=
        hd.hasDerivAt.div_const _
      exact ⟨line.differentiableAt, line.deriv.symm ▸ (dataAt point mem value near).2.1.le⟩)
    exact ⟨root, close, (div_eq_zero_iff.mp zero).resolve_right nonzero, fun other near eqn =>
      only other near (by simp [normalized, eqn])⟩
  let root := fun point => if member : point ∈ region then (roots point member).choose else chart.center point
  have branch (point : Base) (member : point ∈ region) : |root point - chart.center point| < width ∧ field (point, root point) = 0 ∧
      ∀ other, |other - chart.center point| ≤ width → field (point, other) = 0 → other = root point := by
    simpa only [root, dite_eq_left member] using (roots point member).choose_spec
  refine ⟨root, fun point member => ?_⟩
  have mem := inRegion member
  have chosen := branch point mem
  obtain ⟨reg, slope, close⟩ := dataAt point mem _ chosen.1.le
  have nz : fderiv ℝ field (point, root point) (0, 1) ≠ 0 := by
    intro bad; rw [bad, zero_div] at slope; norm_num at slope
  have rootS := smooth_chosen_root opened (chart.smoothCenter.continuousOn.mono inSites) branch mem reg nz
  have jets := rootJet_eq (reg.differentiableAt (by simp)) (rootS.differentiableAt (by simp))
    (eventually_of_mem (opened.mem_nhds mem) fun other ho => (branch other ho).2.1) nz
  exact ⟨chosen.1, inDom point mem _ chosen.1.le, chosen.2.1, rootS, jets ▸ close, chosen.2.2⟩

end Cartan.CompactScalarFootPerturbation
