import Cartan.Lib.WeakTraceLiftedIntegral
import Cartan.Lib.WeakTraceLiftControl
import Cartan.Lib.WeakTraceHomogeneousBounds
import Cartan.Lib.WeakTraceJetBootstrap

noncomputable section

open Cartan.DivergenceJets Cartan.DivergenceJets.Interior Cartan.WeakTracePotentialLift
open Cartan.WeakTraceLiftMass Cartan.WeakTraceLiftControl Cartan.WeakTraceLiftedIntegral
open Cartan.WeakTraceBallApproximation Cartan.WeakTraceHomogeneousBounds Cartan.WeakTraceJetBootstrap
open Metric Set MeasureTheory
open scoped ContDiff Topology

namespace Cartan.WeakTraceMassFirstJet

variable {Index : Type} {dim : ℕ} {site : Index → Space dim} {alpha lower : ℝ}

theorem first_from_mass (dimension : 2 < dim) (positive : 0 < alpha) (small : alpha < 1)
    (elliptic : 0 < lower) (data : Index → SmoothData dim) (value : Index → Space dim → ℝ)
    (opBound : Bounded site alpha (fun idx => (data idx).principal))
    (potBound : Bounded site alpha (fun idx => (data idx).potential))
    (loadBound : Bounded site alpha (fun idx => (data idx).load))
    {outer cap massSq : ℝ} (outerPos : 0 < outer)
    (info : ∀ idx point, point ∈ ball (site idx) outer → ContDiffAt ℝ ∞ (value idx) point ∧
      |(data idx).potential point| ≤ cap ∧ |(data idx).load point| ≤ cap ∧
      (∀ vec, lower * ‖vec‖ ^ 2 ≤ inner ℝ ((data idx).principal point vec) vec) ∧
      fieldDivergence (fun loc => (data idx).principal loc (gradient (value idx) loc)) point =
        (data idx).potential point * value idx point - (data idx).load point)
    (energy : ∀ idx, IntegrableOn (fun point => value idx point ^ 2) (ball (site idx) outer) ∧
      (∫ point in ball (site idx) outer, value idx point ^ 2) ≤ massSq) : Jets site alpha 1 value := by
  let base := lower + 2 * cap
  let liftedSite := fun idx => Lift.insert (Lift.insert (site idx))
  let liftedOp := fun idx => totalOp base (data idx).principal (data idx).potential (data idx).load
  let liftedVal := fun idx => totalValue (value idx)
  have liftedBound : Bounded liftedSite alpha liftedOp := total_bounded positive small.le base opBound potBound loadBound
  obtain ⟨rad, radPos, bound, boundPos, onBall⟩ := liftedBound
  let radius := min 1 (min (outer / 2) rad)
  have radiusPos : 0 < radius := lt_min zero_lt_one (lt_min (half_pos outerPos) radPos)
  have one : radius ≤ 1 := min_le_left ..
  have fits : radius < outer := (min_le_right ..).trans_lt ((min_le_left ..).trans_lt (half_lt_self outerPos))
  have fitsOp : radius ≤ rad := (min_le_right ..).trans (min_le_right ..)
  have localFacts (idx) (point) (mem : point ∈ closedBall (site idx) radius) := info idx point (closedBall_subset_ball fits mem)
  have liftedReg (idx) (point) (mem : point ∈ closedBall (liftedSite idx) radius) : ContDiffAt ℝ ∞ (liftedVal idx) point :=
    totalValue_smoothAt (localFacts idx _ (closed_tail_mem (closed_tail_mem mem))).1
  have opOn := onBall.shrink fitsOp
  have coercive (idx) (point) (mem : point ∈ ball (liftedSite idx) radius) :
      ∀ vec, lower * ‖vec‖ ^ 2 ≤ inner ℝ (liftedOp idx point vec) vec := by
    have facts := localFacts idx _ (ball_subset_closedBall (tail_mem (tail_mem mem)))
    exact total_coercive one mem facts.2.2.2.1 facts.2.1 facts.2.2.1
  have equation (idx) (point) (mem : point ∈ ball (liftedSite idx) radius) :
      fieldDivergence (fun loc => liftedOp idx loc (gradient (liftedVal idx) loc)) point = 0 := by
    have facts := localFacts idx _ (ball_subset_closedBall (tail_mem (tail_mem mem)))
    exact total_equation base facts.1 (data idx).principalSmooth (data idx).potentialSmooth (data idx).loadSmooth facts.2.2.2.2
  have liftedEnergy (idx) : (∫ point in ball (liftedSite idx) radius, liftedVal idx point ^ 2) ≤
      liftedMassSq dim radius massSq := by
    apply total_mass one (fun point mem => (localFacts idx point mem).1)
    exact (setIntegral_mono_set (energy idx).1 (ae_of_all _ fun point => sq_nonneg _) (ae_of_all _ (ball_subset_ball fits.le))).trans (energy idx).2
  obtain ⟨height, heightBound⟩ := classical_mass_height (dim := (dim+1)+1) (by omega) radius lower bound
    (liftedMassSq dim radius massSq) radiusPos elliptic
  apply restrict_first positive.le
  apply homogeneous_first (op := liftedOp) (by omega) positive small elliptic
    ⟨rad, radPos, bound, boundPos, onBall⟩ height
  refine ⟨radius / 2, half_pos radiusPos, ?_⟩
  intro idx point member
  have mem := ball_subset_ball (half_le_self radiusPos.le) member
  refine ⟨liftedReg idx point (ball_subset_closedBall mem), ?_, coercive idx point mem, equation idx point mem⟩
  exact heightBound (liftedSite idx) (liftedOp idx) (liftedVal idx) (liftedReg idx)
    (fun pos hp => (opOn.smooth idx pos hp).contDiffWithinAt) (opOn.bounded idx) (coercive idx)
    (equation idx) (liftedEnergy idx) point member

end Cartan.WeakTraceMassFirstJet
