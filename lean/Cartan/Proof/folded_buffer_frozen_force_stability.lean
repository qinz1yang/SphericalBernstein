import Cartan.Spec.folded_buffer_frozen_force_stability
import Cartan.Proof.folded_buffer_frozen_force_stability.Uniform
import Cartan.Lib.FoldedCapRowCurvatureControl
import Cartan.Lib.FoldedPrescribedIncrementBalance

noncomputable section

open Set Filter Topology

namespace Cartan.Proof

open Folded FoldedCenterPreparation FoldedRowBanachParameter FoldedSquareTube
open FoldedCapRowCurvatureControl FoldedSlabSourceChart FoldedSlabTraceExtension
open FoldedPhysicalParallelCoordinates FoldedSlabPrescribedForce FrozenForceBuffer

attribute [local irreducible] Folded.roundSection Folded.fittedRows physicalGeometry

private abbrev sliceShape (sectionMap : Field (Vec 4)) (param time label : ℝ) : Shape :=
  (measureSlice (sectionSlice sectionMap) param time label).curv

private theorem frozen_at {data : MovingData} {dim : ℕ} (dimension : 8 ≤ dim)
    (tube : BufferedTube data (SharpContinuation.parameter dim)) {rows : BandRows}
    (buffer : SectionBuffer (roundSection data rows)) (time label angle : ℝ)
    (valid : label ∈ Ioo (0 : ℝ) (Real.pi / 6)) :
    let param := SharpContinuation.parameter dim
    let sectionMap := roundSection data rows
    frozenForce dim sectionMap time label angle = radiusTrace dim param sectionMap (timeAxis time) label /
      jacobian (sliceShape sectionMap param time label) angle := by
  dsimp only
  have angleEq : latitude (roundSection data rows) (timeAxis time) label = sectionBeta (roundSection data rows) time label := by
    unfold latitude
    rw [timeAxis_sq]
    rfl
  rw [frozenForce,FoldedPrescribedIncrementBalance.weighted_zero_graph dimension tube buffer time label valid]
  rw [radiusTrace,angleEq]
  rfl

theorem folded_buffer_frozen_force_stability : Cartan.Spec.folded_buffer_frozen_force_stability := by
  intro moving dim dimension param tube cylinder allowance positive original
  have hp : 0 < param := (FoldedBracketingCoefficients.parameters dimension).1
  let fitted := roundSection moving original
  have fittedBuffer : SectionBuffer fitted := fitted_section_buffer tube
  have desc : RadialDescent fitted := fittedBuffer.radial
  have chart := folded_square_reference_chart moving param tube desc
  obtain ⟨radius,hr,ball⟩ := Metric.eventually_nhds_iff.mp (uniform_stable hp tube desc chart dim positive)
  obtain ⟨cutB,hb,buffers⟩ := cartan_folded_smoothed_slice_buffer moving dim dimension tube
  obtain ⟨cutC,hc,shapes⟩ := curvature_cutoff hp.le tube cylinder (half_pos hr)
  let cutoff := min (radius / 2) (min cutB cutC)
  have hcut : 0 < cutoff := lt_min (half_pos hr) (lt_min hb hc)
  refine ⟨cutoff,hcut,?_⟩
  intro rows caps close
  let actual := roundSection moving rows
  have buffer : SectionBuffer actual := buffers rows caps (enlarge close ((min_le_right ..).trans (min_le_left ..)))
  obtain ⟨change,size,reps⟩ := represents_rows hcut caps close
  have sectionEq : modelSection moving param change = actual :=
    funext fun beta => funext fun label => SquareRoundSpatialModel.round_model_eq reps beta label
  have rowDesc : RadialDescent (modelSection moving param change) := sectionEq.symm ▸ buffer.radial
  have zeroEq : modelSection moving param 0 = fitted := by
    simp only [modelSection,SquarePerturbedInverseChart.Section,model_zero,fitted,original]
  dsimp only
  intro time inBuffer label valid angle height
  let base : Shape := (measureSlice (angularSlice moving param) param time label).curv
  let next := sliceShape actual param time label
  let offset := next - base
  have offsetSize : ‖offset‖ ≤ radius / 2 :=
    shapes rows caps (enlarge close ((min_le_right ..).trans (min_le_right ..))) time label valid
  have near : dist (change,offset) (0 : Perturbation) < radius := by
    rw [dist_zero_right,Prod.norm_def]
    exact max_lt (size.trans_lt ((min_le_left ..).trans_lt (half_lt_self hr))) (offsetSize.trans_lt (half_lt_self hr))
  have shapeBound : ‖base‖ ≤ 5 := by
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 5)).2
    intro index
    exact FoldedHessianGapAlgebra.curvature_entry
      (fiber := FoldedChamberHessianFiber.dataAt (angularSlice moving param) param time label)
      (cylinder.slice time label valid).1.le index
  let point : Sample := ((time,label),base,angle)
  have inTime : time ∈ Icc (Real.log (1 / 3)) (Real.log 12) := by
    constructor
    · simpa only [Real.log_exp] using Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 3) inBuffer.1
    · simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos time) inBuffer.2
  have member : point ∈ window := ⟨⟨inTime,Ioo_subset_Icc_self valid⟩,
    by simpa only [Metric.mem_closedBall,dist_zero_right] using shapeBound, abs_le.mp height⟩
  have est := ball (y := (change,offset)) near point member rowDesc valid
  change |radiusTrace dim param (modelSection moving param change) (timeAxis time) label / jacobian (base + offset) angle -
    radiusTrace dim param (modelSection moving param 0) (timeAxis time) label / jacobian (base + 0) angle| ≤ allowance ∧
    1 / 2 ≤ jacobian (base + offset) angle at est
  have update : base + offset = next := by dsimp only [offset]; abel
  rw [sectionEq,zeroEq,update,add_zero] at est
  have fittedShape : sliceShape fitted param time label = base := by
    unfold sliceShape fitted original
    rw [FoldedFittedCenterHessian.fitted_slice]
  change |frozenForce dim actual time label angle - frozenForce dim fitted time label angle| ≤ allowance ∧
    1 / 2 ≤ jacobian next angle
  rw [frozen_at dimension tube buffer time label angle valid,frozen_at dimension tube fittedBuffer time label angle valid]
  exact fittedShape.symm ▸ est

end Cartan.Proof
