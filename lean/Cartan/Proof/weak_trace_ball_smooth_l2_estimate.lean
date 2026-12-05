import Cartan.Spec.weak_trace_ball_smooth_l2_estimate
import Cartan.Lib.WeakTraceMassFirstJet
import Cartan.Lib.WeakTraceInteriorJetData

noncomputable section

open Metric Set MeasureTheory
open Cartan.WeakTraceBallApproximation Cartan.DivergenceJets Cartan.DivergenceJets.Interior
open Cartan.WeakTraceJetBootstrap Cartan.WeakTraceInteriorJetData
open scoped ContDiff Topology

namespace Cartan.Proof

private structure TraceBallSample {dim : ℕ} (center : Vec dim) (radius lower bound mass : ℝ) where
  data : SmoothData dim
  value : Vec dim → ℝ
  control : Control (ball center radius) lower bound data
  classicalOn : ClassicalOn (ball center radius) data value
  massBound : eLpNorm value 2 (volume.restrict (ball center radius)) ≤ ENNReal.ofReal mass
  point : Vec dim
  member : point ∈ ball center (radius / 2)

theorem weak_trace_ball_smooth_l2_estimate : Cartan.Spec.weak_trace_ball_smooth_l2_estimate := by
  intro dim dimension center radius lower bound mass radPos lowerPos
  let Sample := TraceBallSample center radius lower bound mass
  let site := fun idx : Sample => idx.point
  let value := fun idx : Sample => idx.value
  let data := fun idx : Sample => idx.data
  let alpha := (1 / 8 : ℝ)
  have alphaPos : 0 < alpha := by norm_num [alpha]
  have alphaLt : alpha < 1 := by norm_num [alpha]
  let collar := radius / 4
  have positive : 0 < collar := by dsimp [collar]; positivity
  have inside (idx : Sample) : ball (site idx) collar ⊆ ball center radius := by
    apply ball_subset_ball'
    have closer : dist (site idx) center < radius / 2 := idx.member
    dsimp [collar]; linarith
  have principal := first_data (site := site) positive inside alphaPos alphaLt.le
    (fun idx => (data idx).principalSmooth) (fun idx => idx.control.principal)
  have potential := zero_data (site := site) positive inside (fun idx => (data idx).potentialSmooth)
    (fun idx => idx.control.potential)
  have load := zero_data (site := site) positive inside (fun idx => (data idx).loadSmooth)
    (fun idx => idx.control.load)
  have facts (idx : Sample) (point : Space dim) (member : point ∈ ball (site idx) collar) :
      ContDiffAt ℝ ∞ (value idx) point ∧ |(data idx).potential point| ≤ bound ∧ |(data idx).load point| ≤ bound ∧
      (∀ vec, lower * ‖vec‖ ^ 2 ≤ inner ℝ ((data idx).principal point vec) vec) ∧
      fieldDivergence (fun loc => (data idx).principal loc (gradient (value idx) loc)) point =
        (data idx).potential point * value idx point - (data idx).load point := by
    have mem := inside idx member
    have smooth := idx.classicalOn.smooth.contDiffAt (isOpen_ball.mem_nhds mem)
    have fluxReg := ((data idx).principalSmooth.contDiffAt.clm_apply (gradient_smoothAt smooth)).differentiableAt (by simp)
    refine ⟨smooth, ?_, ?_, idx.control.elliptic point mem, ?_⟩
    · simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using idx.control.potential.bounded 0 le_rfl point mem
    · simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using idx.control.load.bounded 0 le_rfl point mem
    · have eq := idx.classicalOn.equation point mem
      rw [WeakTracePotentialLift.div_eq fluxReg] at eq
      change -fieldDivergence (fun loc => (data idx).principal loc (gradient (value idx) loc)) point +
        (data idx).potential point * value idx point = (data idx).load point at eq
      linarith
  have energy (idx : Sample) := WeakTraceLiftMass.square_integral_of_mass idx.massBound
  have first := WeakTraceMassFirstJet.first_from_mass dimension alphaPos alphaLt lowerPos data value
    principal.base potential load positive facts (massSq := |mass| ^ 2) (fun idx => ⟨(energy idx).1.mono_set (inside idx),
      (setIntegral_mono_set (energy idx).1 (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ (inside idx))).trans (energy idx).2⟩)
  have second := scalar_source_second (by omega : 1 ≤ dim) alphaPos alphaLt lowerPos principal potential load first
    ⟨collar, positive, fun idx point member => (facts idx point member).2.2.2⟩
  obtain ⟨valRad, valPos, valCap, _, valOn⟩ := first.base
  obtain ⟨derRad, derPos, derCap, _, derOn⟩ := first.fderiv.base
  obtain ⟨jetRad, jetPos, jetCap, jetNonneg, jetOn⟩ := iterated_bounded second
  let far := 2 * jetCap / jetRad ^ alpha
  let common := max valCap (max derCap (max jetCap far))
  have valLe : valCap ≤ common := le_max_left ..
  have derLe : derCap ≤ common := (le_max_left ..).trans (le_max_right ..)
  have jetLe : jetCap ≤ common := (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
  have farLe : far ≤ common := (le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))
  refine ⟨common, ?_⟩
  intro given field controlled solves boundedMass
  let sample := fun point (mem : point ∈ ball center (radius / 2)) =>
    (⟨given, field, controlled, solves, boundedMass, point, mem⟩ : Sample)
  have jetSize (point) (mem : point ∈ ball center (radius / 2)) : ‖iteratedFDeriv ℝ 2 field point‖ ≤ jetCap :=
    jetOn.bounded (sample point mem) point (mem_ball_self jetPos)
  refine ⟨(solves.smooth.of_le (by simp)).mono (ball_subset_ball (half_le_self radPos.le)), ?_, ?_⟩
  · intro order leTwo point mem
    interval_cases order
    · rw [norm_iteratedFDeriv_zero]
      exact (valOn.bounded (sample point mem) point (mem_ball_self valPos)).trans valLe
    · rw [norm_iteratedFDeriv_one]
      exact (derOn.bounded (sample point mem) point (mem_ball_self derPos)).trans derLe
    · exact (jetSize point mem).trans jetLe
  · intro point mem other otherMem
    change _ ≤ common * ‖point - other‖ ^ alpha
    by_cases near : dist other point < jetRad
    · exact (jetOn.holder (sample point mem) point (mem_ball_self jetPos) other near).trans
        (mul_le_mul_of_nonneg_right jetLe (Real.rpow_nonneg (norm_nonneg _) _))
    · have separated : jetRad ≤ ‖point - other‖ := by simpa [← dist_eq_norm, dist_comm] using le_of_not_gt near
      have powerPos := Real.rpow_pos_of_pos jetPos alpha
      calc
        _ ≤ ‖iteratedFDeriv ℝ 2 field point‖ + ‖iteratedFDeriv ℝ 2 field other‖ := norm_sub_le ..
        _ ≤ jetCap + jetCap := add_le_add (jetSize point mem) (jetSize other otherMem)
        _ = far * jetRad ^ alpha := by dsimp [far]; rw [div_mul_cancel₀ _ powerPos.ne', two_mul]
        _ ≤ common * ‖point - other‖ ^ alpha := mul_le_mul farLe
          (Real.rpow_le_rpow jetPos.le separated alphaPos.le) powerPos.le (jetNonneg.trans jetLe)

end Cartan.Proof
