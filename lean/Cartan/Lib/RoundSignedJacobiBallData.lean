import Cartan.Lib.RoundRegularSchauderAtlas
import Cartan.Lib.RoundJacobiChartCoefficients
import Cartan.Lib.RoundJacobiInteriorRegularity
import Cartan.Lib.SignedHolderCutoffRegularity
import Cartan.Lib.RoundChartGeometry

noncomputable section

open Set Topology
open Metric (closedBall closedBall_subset_ball ball_subset_closedBall isOpen_ball)
open scoped ContDiff

namespace Cartan.RoundSignedJacobiBallData

open Round
open PhysicalSchauderAtlas (ball)
open SignedNormalHolderChart FoldedGateNormalChart RoundJacobiChartCoefficients DivergenceJets
open GaussianSection (gaussDensity)

variable {dim : ℕ} {surface : Set (Sphere (dim + 5))} {normal : Vec (dim + 6) → Vec (dim + 6)}
  {force : Vec (dim + 6) → ℝ}

private theorem ball_bound {size order : ℕ} {Target : Type} [NormedAddCommGroup Target] [NormedSpace ℝ Target]
    {field : Vec size → Target} (localReg : LocalHolder order (1 / 8) field (ball size 3)) :
    ∃ cap, EllipticRegularity.HolderJetBound (ball size 2) order (1 / 8) cap field :=
  PhysicalHessianChartHolder.compact_jet_bound isOpen_ball ball_subset_closedBall
    (closedBall_subset_ball (by norm_num : (2 : ℝ) < 3)) (isCompact_closedBall ..) localReg

def data (signed : SignedHypersurface dim surface normal) (forceSmooth : ContDiff ℝ ∞ force)
    (patch : PhysicalSchauderAtlas.Patch (dim + 4) (dim + 6) (Round.inSpace surface)) (time mass : ℝ) :
    PhysicalHessianEnergyCore.BallCoefficients (dim + 4) := by
  let chart := patch.chart
  let domain := ball (dim + 4) 3
  let principal := RoundJacobiChartDivergence.principal chart
  let weight := gaussDensity chart
  let reaction := fun site => weight site * (mass - potential chart normal force time site)
  have param := RoundRegularSchauderAtlas.parametrizes signed.closed.2.2 patch
  have pos (site) (hs : site ∈ domain) := Angular.metric_det_pos (RoundVar.chart_inj param hs)
  have regular (site) (hs : site ∈ domain) : ContDiffAt ℝ ∞ chart site := RoundVar.chart_contDiffAt param hs
  have weightReg : ContDiffOn ℝ ∞ weight domain := fun site hs => (density_smooth (regular site hs) (pos site hs)).contDiffWithinAt
  have principalReg : ContDiffOn ℝ ∞ principal domain := fun site hs => (principal_smooth (regular site hs) (pos site hs)).contDiffWithinAt
  have reactionReg : ContDiffOn ℝ ∞ reaction domain := by
    apply weightReg.mul (contDiffOn_const.sub _)
    intro site hs
    exact (potential_smooth time (regular site hs) (signed.unit.1 _ _ (RoundVar.chart_patchAt param hs))
      forceSmooth (pos site hs)).contDiffWithinAt
  have fits : closedBall (0 : Vec (dim + 4)) 2 ⊆ domain := closedBall_subset_ball (by norm_num)
  have jets {Target : Type} [NormedAddCommGroup Target] [NormedSpace ℝ Target]
      {value : Vec (dim + 4) → Target} (order : ℕ) (reg : ContDiffOn ℝ ∞ value domain) :=
    ball_bound (order := order) (localHolder_of_succ isOpen_ball (by norm_num) (by norm_num) (reg.of_le (by simp)))
  let pr := (jets 1 principalReg).choose
  let pot := (jets 0 reactionReg).choose
  let wt := (jets 0 weightReg).choose
  let cap := max (max pr pot) wt
  have mono {Target : Type} [NormedAddCommGroup Target] [NormedSpace ℝ Target]
      {field : Vec (dim + 4) → Target} {order : ℕ} {bound : ℝ}
      (control : EllipticRegularity.HolderJetBound (ball (dim + 4) 2) order (1 / 8) bound field) (le : bound ≤ cap) :
      EllipticRegularity.HolderJetBound (ball (dim + 4) 2) order (1 / 8) cap field :=
    ⟨control.regular, fun idx hi site hs => (control.bounded idx hi site hs).trans le,
      fun p hp q hq => (control.holder p hp q hq).trans (mul_le_mul_of_nonneg_right le (by positivity))⟩
  refine ⟨principal, reaction, weight, (fun site _ => principal_symmetric chart site), ?_, cap,
    mono (jets 1 principalReg).choose_spec ((le_max_left pr pot).trans (le_max_left ..)),
    mono (jets 0 reactionReg).choose_spec ((le_max_right pr pot).trans (le_max_left ..)),
    mono (jets 0 weightReg).choose_spec (le_max_right ..)⟩
  obtain ⟨lo, hi, loPos, _, bounds⟩ := CompactSchauderFieldBounds.finiteCompactEllipticity
    (isCompact_closedBall (0 : Vec (dim + 4)) 2) (fun _ : Unit => principal)
    (fun _ => principalReg.continuousOn.mono fits)
    (fun _ site hs vec nonzero => principal_positive (pos site (fits hs)) nonzero)
  exact ⟨lo, hi, loPos, fun site hs vec => bounds () site (ball_subset_closedBall hs) vec⟩

def rhs {size amb : ℕ} (chart : Vec size → Vec amb) (load : Vec amb → ℝ) (site : Vec size) :=
  -gaussDensity chart site * load (chart site)

theorem rhs_bound (closed : Round.ClosedSurface (dim + 4) surface) (collar : Collar dim surface)
    (load : collar.sections 0) (patch : PhysicalSchauderAtlas.Patch (dim + 4) (dim + 6) (Round.inSpace surface)) :
    ∃ bound, EllipticRegularity.HolderJetBound (ball (dim + 4) 2) 0 (1 / 8) bound (rhs patch.chart (collar.rep load)) := by
  have param := RoundRegularSchauderAtlas.parametrizes closed.2.2 patch
  have reg : ContDiffOn ℝ ∞ (gaussDensity patch.chart) (ball (dim + 4) 3) := fun site hs =>
    (density_smooth (RoundVar.chart_contDiffAt param hs) (Angular.metric_det_pos (RoundVar.chart_inj param hs))).contDiffWithinAt
  have weight := localHolder_of_succ (order := 0) isOpen_ball (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num) (reg.of_le (by simp))
  have localLoad := SignedHolderCutoffRegularity.rep_comp_localHolder collar load param.1 param.2.1
  have joint := localHolder_prod isOpen_ball weight localLoad
  let transform := fun pair : ℝ × ℝ => -pair.1 * pair.2
  have smooth : ContDiff ℝ ∞ transform := contDiff_fst.neg.mul contDiff_snd
  exact ball_bound (localHolder_smooth_comp isOpen_ball isOpen_univ (mapsTo_univ _ _) (by norm_num) (by norm_num)
    joint smooth.contDiffOn)

end Cartan.RoundSignedJacobiBallData
