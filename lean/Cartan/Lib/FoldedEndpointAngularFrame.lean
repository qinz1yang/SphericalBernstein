import Cartan.Lib.FoldedEndpointRegularSlice
import Cartan.Lib.FoldedOrbitGapForms

noncomputable section

open Set Filter Function Topology
open scoped ContDiff InnerProductSpace

set_option maxHeartbeats 800000

namespace Cartan.FoldedEndpointAngularFrame

open Folded FoldedSlice FoldedCenterPreparation FoldedEndpointRegularSlice

variable {data : MovingData} {param : ℝ} (tube : BufferedTube data param)
  {rows : BandRows} (regular : ∀ band, ContDiff ℝ ∞ (rows band)) (buffer : SectionBuffer (roundSection data rows))

private theorem reparametrize (sectionMap : Field (Vec 4)) (time label : ℝ)
    (sample : ContDiffAt ℝ ∞ (uncurry (sliceAtSquare sectionMap)) (targetLevel time,label) ∧
      ‖sliceAtSquare sectionMap (targetLevel time) label‖ = 1) :
    ContDiffAt ℝ ∞ (uncurry (sectionSlice sectionMap)) (time,label) ∧ ‖sectionSlice sectionMap time label‖ = 1 := by
  have coord : ContDiffAt ℝ ∞ (fun arg : ℝ × ℝ => (targetLevel arg.1,arg.2)) (time,label) := by
    unfold targetLevel; fun_prop (disch := positivity)
  have ident : uncurry (sectionSlice sectionMap) =
      uncurry (sliceAtSquare sectionMap) ∘ (fun arg : ℝ × ℝ => (targetLevel arg.1,arg.2)) := rfl
  rw [ident]
  refine ⟨sample.1.comp (time,label) coord, ?_⟩
  exact sample.2

include tube regular buffer in
theorem log_slice (time : ℝ) {label : ℝ} (valid : label ∈ SharpContinuation.labels) :
    let points := sectionSlice (roundSection data rows)
    ContDiffAt ℝ ∞ (uncurry points) (time,label) ∧ ‖points time label‖ = 1 :=
  reparametrize (roundSection data rows) time label (square_slice tube regular buffer (square := targetLevel time) (label := label)
    (targetLevel_mem time) valid)

theorem log_immersed {sectionMap : Field (Vec 4)} (buffered : SectionBuffer sectionMap)
    (time : ℝ) {label : ℝ} (valid : label ∈ SharpContinuation.labels) : deriv (sectionSlice sectionMap time) label ≠ 0 := by
  obtain ⟨lower,positive,bounds⟩ := buffered.stretches
  have ht := targetLevel_mem time
  have bound := (bounds (targetLevel time) ⟨ht.1.le,ht.2⟩ label valid 0 (by norm_num)).1
  have nz := positive.trans_le bound
  change deriv (sliceAtSquare sectionMap (targetLevel time)) label ≠ 0
  simpa only [parallelSlice,Real.cos_zero,Real.sin_zero,one_smul,zero_smul,add_zero,norm_pos_iff] using nz

include tube regular buffer

theorem log_signed (time : ℝ) : FoldedMeridian.SignedSection (sectionSlice (roundSection data rows) time) := by
  refine ⟨fun label valid => ?_,fun label valid => (log_slice tube regular buffer time valid).2,
    FoldedEndpointSignedGraph.slice_reflect data rows time⟩
  have fixed : ContDiffAt ℝ ∞ (fun arg : ℝ => (time,arg)) label := contDiffAt_const.prodMk contDiffAt_id
  exact ((log_slice tube regular buffer time valid).1.comp label fixed).of_le (by simp)

omit tube regular buffer in
theorem normal_smooth {points : Field (Vec 3)} {site : ℝ × ℝ} (ps : ContDiffAt ℝ ∞ (uncurry points) site)
    (unit : ‖sliceNormal points site.1 site.2‖ = 1) : ContDiffAt ℝ ∞ (uncurry (sliceNormal points)) site := by
  let tangent := fun arg : ℝ × ℝ => deriv (points arg.1) arg.2
  have ts : ContDiffAt ℝ ∞ tangent site := by
    apply MovingFoldedFrameSmooth.partial_smooth (family := fun arg : ℝ × ℝ => points arg.1) (input := contDiffAt_snd)
    exact ContDiffAt.comp (f := fun arg : (ℝ × ℝ) × ℝ => (arg.1.1,arg.2)) (g := uncurry points)
      (site,site.2) ps ((contDiffAt_fst.comp (site,site.2) contDiffAt_fst).prodMk contDiffAt_snd)
  let raw := fun arg : ℝ × ℝ => crossVec (uncurry points arg) (tangent arg)
  have rs : ContDiffAt ℝ ∞ raw site := by
    have left := (contDiffAt_piLp 2).mp ps
    have right := (contDiffAt_piLp 2).mp ts
    apply (contDiffAt_piLp 2).mpr
    intro index; fin_cases index <;> apply ContDiffAt.sub <;> exact (left _).mul (right _)
  have nz : raw site ≠ 0 := by
    intro zero
    have normOne : ‖direction (raw site)‖ = 1 := unit
    simp [zero,direction] at normOne
  have ident : uncurry (sliceNormal points) = fun arg => direction (raw arg) := rfl
  rw [ident]
  exact SquareRoundSpatialModel.direction_regular (vec := raw) rs nz

omit tube regular buffer in
private theorem normal_frame (points : Field (Vec 3)) (time label : ℝ) (valid : label ∈ SharpContinuation.labels)
    (smooth : ContDiffAt ℝ ∞ (uncurry points) (time,label)) (signed : FoldedMeridian.SignedSection (points time))
    (immersed : deriv (points time) label ≠ 0) :
    ContDiffAt ℝ ∞ (uncurry (sliceNormal points)) (time,label) ∧
      ‖sliceNormal points time label‖ = 1 ∧ ⟪sliceNormal points time label,points time label⟫_ℝ = 0 := by
  have frame := FoldedMeridianParallelFrame.unit_normal_frame signed valid immersed
  have unit : ‖sliceNormal points time label‖ = 1 := frame.1
  exact ⟨normal_smooth (points := points) (site := (time,label)) smooth unit, unit, frame.2⟩

theorem log_normal (time : ℝ) {label : ℝ} (valid : label ∈ SharpContinuation.labels) :
    let points := sectionSlice (roundSection data rows)
    ContDiffAt ℝ ∞ (uncurry (sliceNormal points)) (time,label) ∧
      ‖sliceNormal points time label‖ = 1 ∧ ⟪sliceNormal points time label,points time label⟫_ℝ = 0 := by
  exact normal_frame (sectionSlice (roundSection data rows)) time label valid (log_slice tube regular buffer time valid).1
    (log_signed tube regular buffer time) (log_immersed buffer time valid)

theorem parallel_unit (time : ℝ) {label : ℝ} (valid : label ∈ SharpContinuation.labels) (height : ℝ) :
    ‖parallelSlice (sectionSlice (roundSection data rows)) time label height‖ = 1 := by
  let points := sectionSlice (roundSection data rows)
  have unit : ‖points time label‖ = 1 := (log_slice tube regular buffer time valid).2
  obtain ⟨_,normal,orth⟩ := log_normal tube regular buffer time valid
  change ‖sliceNormal points time label‖ = 1 at normal
  change ⟪sliceNormal points time label,points time label⟫_ℝ = 0 at orth
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  change ‖Real.cos height • points time label + Real.sin height • sliceNormal points time label‖ ^ 2 = 1 ^ 2
  rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,real_inner_comm,orth]
  simp [norm_smul,Real.norm_eq_abs,normal,unit,sq_abs,add_comm]

end Cartan.FoldedEndpointAngularFrame
