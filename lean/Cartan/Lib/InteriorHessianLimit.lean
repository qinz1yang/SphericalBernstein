import Cartan.Lib.InteriorAveragedEquationData
import Cartan.Lib.FrozenGradientInteriorEstimate
import Cartan.Lib.CompactInteriorSecondJet

noncomputable section

open Cartan.DivergenceJets Cartan.InteriorJetAveraging Cartan.FrozenGradientSystem
open InnerProductSpace Set Metric Filter
open scoped ContDiff Topology NNReal

set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1500000

namespace Cartan.InteriorHessianLimit

variable {dim : ℕ}

theorem average_symmetric {jac : Space dim → Endomorphism dim} (continuous : Continuous jac)
    (symm : ∀ pos left right, inner ℝ (jac pos left) right = inner ℝ (jac pos right) left)
    (scale : ℝ) (pos left right : Space dim) :
    inner ℝ (average scale jac pos left) right = inner ℝ (average scale jac pos right) left := by
  let eval := fun (first second : Space dim) => (innerSL ℝ second).comp (ContinuousLinearMap.apply ℝ (Space dim) first)
  apply (real_inner_comm ..).trans
  apply Eq.trans _ (real_inner_comm ..)
  change eval left right (average scale jac pos) = eval right left (average scale jac pos)
  rw [map_average _ continuous, map_average _ continuous]
  apply congrArg (fun func => average scale func pos)
  funext point
  exact (real_inner_comm ..).trans ((symm point left right).trans (real_inner_comm ..))

theorem closedBall_jacobian_holder {field : Space dim → Space dim} {coeff : Space dim → Endomorphism dim}
    {source : Space dim → ℝ} {lower size data : ℝ} (dimension : 1 ≤ dim) (lowerPos : 0 < lower)
    (regular : ContDiff ℝ 1 field) (supField : ∀ point, ‖field point‖ ≤ size)
    (supJac : ∀ point, ‖fderiv ℝ field point‖ ≤ size)
    (symm : ∀ pos left right, inner ℝ (fderiv ℝ field pos left) right = inner ℝ (fderiv ℝ field pos right) left)
    (elliptic : ∀ pos ∈ closedBall (0 : Space dim) 1, ∀ vec, lower * ‖vec‖ ^ 2 ≤ inner ℝ (coeff pos vec) vec)
    (dataNonneg : 0 ≤ data) (supCoeff : ∀ pos ∈ ball (0 : Space dim) (7 / 4), ‖coeff pos‖ ≤ data)
    (lipCoeff : ∀ pos ∈ ball (0 : Space dim) (7 / 4), ∀ loc ∈ ball (0 : Space dim) (7 / 4),
      ‖coeff pos - coeff loc‖ ≤ data * ‖pos - loc‖)
    (lipSource : ∀ pos ∈ ball (0 : Space dim) (7 / 4), ∀ loc ∈ ball (0 : Space dim) (7 / 4),
      ‖source pos - source loc‖ ≤ data * ‖pos - loc‖)
    (equation : ∀ pos ∈ ball (0 : Space dim) (7 / 4), tracePair (coeff pos) (fderiv ℝ field pos) = source pos) :
    ∃ bound : ℝ, ∀ point ∈ closedBall (0 : Space dim) 1, ∀ other ∈ closedBall (0 : Space dim) 1,
      ‖fderiv ℝ field point - fderiv ℝ field other‖ ≤ bound * ‖point - other‖ ^ (1 / 8 : ℝ) := by
  let jac := fderiv ℝ field
  have jacCont : Continuous jac := regular.continuous_fderiv one_ne_zero
  let op := fun point => traceMap (coeff point)
  let dataSize := max data (‖traceMap (dim := dim)‖ * data)
  have datum := averaged_source_holder (field := jac) (op := op) (source := source) jacCont supJac
    (dataNonneg.trans (le_max_left data (‖traceMap (dim := dim)‖ * data)))
  obtain ⟨sourceCap, sourceNonneg, src⟩ := datum (fun point mem =>
    ((traceMap (dim := dim)).le_opNorm _).trans ((mul_le_mul_of_nonneg_left (supCoeff _ mem) (norm_nonneg _)).trans (le_max_right ..)))
    (fun point mem other otherMem => by
      change ‖traceMap _ - traceMap _‖ ≤ _
      rw [← map_sub]
      apply (traceMap.le_opNorm _).trans
      calc
        _ ≤ ‖traceMap (dim := dim)‖ * (data * ‖point - other‖) := mul_le_mul_of_nonneg_left
          (lipCoeff _ mem _ otherMem) (norm_nonneg _)
        _ ≤ _ := by rw [← mul_assoc]; gcongr; exact le_max_right ..)
    (fun point mem other otherMem => (lipSource _ mem _ otherMem).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _)))
    (fun point mem => by simpa [op, traceMap_apply] using equation _ mem)
  let cap := max (max data size) sourceCap
  have dataLe : data ≤ cap := (le_max_left ..).trans (le_max_left ..)
  have sizeLe : size ≤ cap := (le_max_right ..).trans (le_max_left ..)
  have capNonneg := dataNonneg.trans dataLe
  have sizeNonneg := (norm_nonneg _).trans (supField 0)
  have inc : ball (0 : Space dim) (3 / 2) ⊆ ball 0 (7 / 4) := ball_subset_ball (by norm_num)
  apply CompactInteriorSecondJet.compact_holder_of_local (isCompact_closedBall ..) (by norm_num) sizeNonneg (fun pos _ => supJac pos)
  intro center centerMem
  obtain ⟨rad, radPos, bound, estimate⟩ := local_smooth_estimate (center := center) dimension lowerPos
    (closedBall_subset_ball (by norm_num : (1:ℝ) < 3/2) centerMem) (elliptic center centerMem) capNonneg
    (fun point mem other otherMem => (lipCoeff point (inc mem) other (inc otherMem)).trans
      (mul_le_mul_of_nonneg_right dataLe (norm_nonneg _)))
  refine ⟨rad, radPos, bound, fun point mem other otherMem => ?_⟩
  have jacDeriv (scale) : fderiv ℝ (average scale field) = average scale jac := funext (average_fderiv regular supJac scale)
  have boundScale (scale : ℝ) (posScale : 0 < scale) (small : scale ≤ 1/4) :
      ‖average scale jac point - average scale jac other‖ ≤ bound * ‖point - other‖ ^ (1/8:ℝ) := by
    rw [← jacDeriv]
    apply estimate (average scale field) (smooth_average posScale.ne' regular.continuous)
      (fun arg _ => (norm_average_le (fun shift _ => supField _)).trans sizeLe) _ _ point mem other otherMem
    · intro arg _ left right
      rw [jacDeriv]
      exact average_symmetric jacCont symm scale arg left right
    · intro arg argMem loc locMem
      rw [jacDeriv, ← traceMap_apply, ← traceMap_apply]
      exact (src _ posScale small _ argMem _ locMem).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg (norm_nonneg _) _))
  have lim := ((tendsto_average jacCont point).sub (tendsto_average jacCont other)).norm
  apply le_of_tendsto (lim.mono_left (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds))
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))] with scale posScale small
  exact boundScale scale posScale small.le

end Cartan.InteriorHessianLimit
