import Cartan.Spec.folded_square_parallel_perturbation
import Cartan.Lib.SquareStripUniformEstimate
import Cartan.Lib.SquareParallelWallReflection

namespace Cartan.Proof

open Set Filter Folded FoldedCenterPreparation FoldedSquareTube FoldedRowBanachParameter
open SquareRoundSpatialModel SquarePerturbedInverseChart SquareStripUniformEstimate
open scoped Topology

set_option maxHeartbeats 800000

private theorem fixed_height_diff {field : Pair → Vec 3} {pair : Pair} (hd : DifferentiableAt ℝ field pair) :
    DifferentiableAt ℝ (fun angle => field (angle,pair.2)) pair.1 :=
  hd.comp (g := field) (f := fun angle => (angle,pair.2)) pair.1 (differentiableAt_id.prodMk (differentiableAt_const _))

theorem folded_square_parallel_perturbation : Cartan.Spec.folded_square_parallel_perturbation := by
  intro data param tube original desc chart tolerance ht
  obtain ⟨radius, hr, ball⟩ := Metric.eventually_nhds_iff.mp (uniform_good tube desc chart ht)
  refine ⟨radius / 2, half_pos hr, ?_⟩
  intro rows caps close rowsDesc
  obtain ⟨change, normBound, exactRows⟩ := represents_rows (half_pos hr) caps close
  have sectionEq : Section data param change = roundSection data rows :=
    funext fun angle => funext fun label => round_model_eq exactRows angle label
  have allowed : Allowed data param change :=
    ⟨sectionEq.symm ▸ rowsDesc, fun band value hv hcap => (exactRows band value hv).trans ((caps band).2 value hv hcap)⟩
  have good := ball (y := change) (by rw [dist_zero_right]; exact normBound.trans_lt (half_lt_self hr)) allowed
  let actual := sliceAtSquare (roundSection data rows)
  let ref := fittedPoints data param
  have estimates (square : ℝ) (hu : square ∈ Ico (0 : ℝ) 1) (pair : Pair) (hp : pair ∈ rectangle) :
      ‖strip actual square pair - strip ref square pair‖ ≤ tolerance ∧ DifferentiableAt ℝ (strip actual square) pair ∧
      DifferentiableAt ℝ (strip actual square - strip ref square) pair ∧ ‖fderiv ℝ (strip actual square - strip ref square) pair‖ ≤ tolerance := by
    have h := good square hu pair hp
    change Good data param tolerance (change,square) pair at h
    simpa only [Good,parallel,points,sectionEq,Section,model_zero,actual,ref,fittedPoints] using h
  refine ⟨fun square hu pair hp => (estimates square hu pair hp).1, ?_, ?_, ?_⟩
  · intro square hu first hf second hs
    rw [dist_eq_norm, dist_eq_norm]
    have convex : Convex ℝ rectangle := (convex_Icc ..).prod (convex_Icc ..)
    exact convex.norm_image_sub_le_of_norm_fderiv_le (f := strip actual square - strip ref square)
      (fun pair hp => (estimates square hu pair hp).2.2.1) (fun pair hp => (estimates square hu pair hp).2.2.2) hs hf
  · intro square hu pair hp
    exact fixed_height_diff (field := strip actual square) (estimates square hu pair hp).2.1
  · intro square _ pair _ index zero
    exact (SquareParallelWallReflection.wall_gap_zero data rows square pair.1 pair.2 index zero).trans
      (SquareParallelWallReflection.wall_gap_zero data original square pair.1 pair.2 index zero).symm

end Cartan.Proof
