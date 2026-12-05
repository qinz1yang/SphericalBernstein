import Cartan.Lib.FoldedTubeDualCoordinate
import Cartan.Lib.FoldedSquareSourceGapBounds

noncomputable section

open Set Filter
open scoped InnerProductSpace Topology

namespace Cartan.FoldedVolumeAngularFrame

open Folded FoldedCenterPreparation FoldedTubeDualCoordinate

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

private abbrev interiorLabels := Ioo (0 : ℝ) (Real.pi / 6)

private theorem label_mem {label : ℝ} (member : label ∈ interiorLabels) : label ∈ FoldedSquareTube.labels :=
  ⟨by linarith only [member.1, Real.pi_pos], member.2.le⟩

private theorem square_mem (time : ℝ) : Real.exp (2 * time) / (1 + Real.exp (2 * time)) ∈ Ico (0 : ℝ) 1 :=
  ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩

private theorem parallel_at_square (sectionMap : Field (Vec 4)) (time : ℝ) :
    parallelSlice (sectionSlice sectionMap) time = parallelSlice (sliceAtSquare sectionMap)
      (Real.exp (2 * time) / (1 + Real.exp (2 * time))) := rfl

theorem positive_gaps {sectionMap : Field (Vec 4)} (buffer : SectionBuffer sectionMap)
    (time : ℝ) {label height : ℝ} (member : label ∈ interiorLabels) (small : |height| ≤ 1 / 2 ^ 18) :
    ∀ index, 0 < sliceGap (parallelSlice (sectionSlice sectionMap) time label height) index := by
  obtain ⟨lower, positive, stretches⟩ := buffer.stretches
  intro index
  rw [parallel_at_square]
  apply lt_of_lt_of_le _ ((stretches _ (square_mem time) label (label_mem member) height small).2 index)
  apply mul_pos positive
  fin_cases index
  · change 0 < Real.cos label
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [member.1, Real.pi_pos], by linarith [member.2, Real.pi_pos]⟩
  · change 0 < FoldedSquareTube.sourceGap label 1
    rw [FoldedSquareSourceGapBounds.sourceGap_left]
    exact mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi (by linarith [member.1, Real.pi_pos])
      (by linarith [member.2, Real.pi_pos]))
  · change 0 < FoldedSquareTube.sourceGap label 2
    rw [FoldedSquareSourceGapBounds.sourceGap_right]
    exact mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi (by linarith [member.2])
      (by linarith [member.1, Real.pi_pos]))

private abbrev probe : ℝ := 1 / 2 ^ 19

private theorem frame_units {sectionMap : Field (Vec 4)} (buffer : SectionBuffer sectionMap) (time : ℝ)
    {label : ℝ} (member : label ∈ interiorLabels) :
    ‖sectionSlice sectionMap time label‖ = 1 ∧ ‖sliceNormal (sectionSlice sectionMap) time label‖ = 1 := by
  let points := sectionSlice sectionMap
  have normalNonzero : sliceNormal points time label ≠ 0 := by
    intro zero
    have equal : parallelSlice points time label probe = parallelSlice points time label (-probe) := by
      simp [parallelSlice, zero]
    change parallelSlice (sectionSlice sectionMap) time label probe = parallelSlice (sectionSlice sectionMap) time label (-probe) at equal
    rw [parallel_at_square] at equal
    have same := buffer.injective _ (square_mem time) (x₁ := (label, probe)) (x₂ := (label, -probe))
      ⟨label_mem member, by constructor <;> norm_num [probe]⟩
      ⟨label_mem member, by constructor <;> norm_num [probe]⟩ equal
    have heights := congrArg Prod.snd same
    norm_num [probe] at heights
  have pointNonzero : points time label ≠ 0 := by
    have positive := positive_gaps buffer time member (height := 0) (by norm_num) 0
    intro zero
    change 0 < sliceGap (parallelSlice points time label 0) 0 at positive
    simp [parallelSlice, zero, sliceGap, gap] at positive
  constructor
  · apply NormedSpace.norm_normalize_eq_one_iff.mpr
    intro rawZero
    apply pointNonzero
    change ‖_‖⁻¹ • _ = 0
    rw [rawZero, smul_zero]
  · apply NormedSpace.norm_normalize_eq_one_iff.mpr
    intro rawZero
    apply normalNonzero
    change ‖_‖⁻¹ • _ = 0
    rw [rawZero, smul_zero]

private theorem perps (points : Field (Vec 3)) (time label : ℝ) :
    ⟪points time label, sliceNormal points time label⟫_ℝ = 0 ∧
    ⟪deriv (points time) label, sliceNormal points time label⟫_ℝ = 0 := by
  change ⟪_, direction (crossVec (points time label) (deriv (points time) label))⟫_ℝ = 0 ∧
    ⟪_, direction (crossVec (points time label) (deriv (points time) label))⟫_ℝ = 0
  have dot (first second : Vec 3) : ⟪first, second⟫_ℝ = first.ofLp ⬝ᵥ second.ofLp := by
    rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  constructor <;> simp [direction, dot, crossVec, dot_cross_self, dot_self_cross]

theorem angular_frame {sectionMap : Field (Vec 4)} (buffer : SectionBuffer sectionMap) (time : ℝ)
    {label height : ℝ} (member : label ∈ interiorLabels) (small : |height| ≤ 1 / 2 ^ 18) :
    let points := sectionSlice sectionMap
    let tangent := deriv (fun arg => parallelSlice points time arg height) label
    let ray := heightVelocity points time label height
    DifferentiableAt ℝ (fun arg => parallelSlice points time arg height) label ∧
      tangent ≠ 0 ∧ ‖ray‖ = 1 ∧ ⟪tangent, ray⟫_ℝ = 0 := by
  let points := sectionSlice sectionMap
  let curve := points time
  let normal := sliceNormal points time
  obtain ⟨lower, positive, stretches⟩ := buffer.stretches
  have nonzero (amp : ℝ) (bound : |amp| ≤ 1 / 2 ^ 18) :
      deriv (fun arg => parallelSlice points time arg amp) label ≠ 0 := by
    change deriv (fun arg => parallelSlice (sectionSlice sectionMap) time arg amp) label ≠ 0
    rw [parallel_at_square]
    exact norm_pos_iff.mp (positive.trans_le (stretches _ (square_mem time) label (label_mem member) amp bound).1)
  have baseDiff : DifferentiableAt ℝ curve label := by
    simpa [parallelSlice, curve] using differentiableAt_of_deriv_ne_zero (nonzero 0 (by norm_num))
  have normalDiff : DifferentiableAt ℝ normal label := by
    have probeDiff := differentiableAt_of_deriv_ne_zero (nonzero probe (by norm_num [probe]))
    have sine : Real.sin probe ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi (by norm_num [probe])
      (by norm_num [probe]; linarith [Real.pi_gt_three])).ne'
    have solve : normal = fun arg => (Real.sin probe)⁻¹ •
        (parallelSlice points time arg probe - Real.cos probe • curve arg) := by
      ext arg : 1
      simp only [parallelSlice, curve, normal, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ sine, one_smul]
    rw [solve]
    exact (probeDiff.sub (baseDiff.const_smul (Real.cos probe))).const_smul (Real.sin probe)⁻¹
  have innerRate {first second : ℝ → Vec 3} {value : ℝ} (left : DifferentiableAt ℝ first label)
      (right : DifferentiableAt ℝ second label) (fixed : ∀ arg ∈ interiorLabels, ⟪first arg, second arg⟫_ℝ = value) :
      ⟪first label, deriv second label⟫_ℝ + ⟪deriv first label, second label⟫_ℝ = 0 := by
    have same : (fun arg => ⟪first arg, second arg⟫_ℝ) =ᶠ[𝓝 label] fun _ => value := by
      filter_upwards [Ioo_mem_nhds member.1 member.2] with arg inside using fixed arg inside
    rw [← (left.hasDerivAt.inner ℝ right.hasDerivAt).deriv, same.deriv_eq, deriv_const]
  have basePair : ⟪deriv curve label, curve label⟫_ℝ = 0 := by
    have rate := innerRate (value := 1) baseDiff baseDiff (fun arg inside => by
      rw [real_inner_self_eq_norm_sq, show ‖curve arg‖ = 1 from (frame_units buffer time inside).1, one_pow])
    rw [real_inner_comm (curve label) (deriv curve label)] at rate
    rw [real_inner_comm]
    linarith only [rate]
  have normalPair : ⟪deriv normal label, normal label⟫_ℝ = 0 := by
    have rate := innerRate (value := 1) normalDiff normalDiff (fun arg inside => by
      rw [real_inner_self_eq_norm_sq, show ‖normal arg‖ = 1 from (frame_units buffer time inside).2, one_pow])
    rw [real_inner_comm (normal label) (deriv normal label)] at rate
    rw [real_inner_comm]
    linarith only [rate]
  have tangentPair : ⟪deriv curve label, normal label⟫_ℝ = 0 := (perps points time label).2
  have crossPair := innerRate (value := 0) baseDiff normalDiff (fun arg _ => (perps points time arg).1)
  rw [tangentPair, add_zero, real_inner_comm] at crossPair
  have tangentRate := (baseDiff.hasDerivAt.const_smul (Real.cos height)).add
    (normalDiff.hasDerivAt.const_smul (Real.sin height))
  refine ⟨tangentRate.differentiableAt, nonzero height small, ?_, ?_⟩
  · have frame := frame_units buffer time member
    have square : ‖heightVelocity points time label height‖ ^ 2 = 1 := by
      rw [heightVelocity, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, (perps points time label).1,
        norm_smul, norm_smul, frame.1, frame.2]
      simp [Real.norm_eq_abs, sq_abs]
    nlinarith only [square, norm_nonneg (heightVelocity points time label height)]
  · change ⟪deriv (fun arg => Real.cos height • curve arg + Real.sin height • normal arg) label,
      (-Real.sin height) • curve label + Real.cos height • normal label⟫_ℝ = 0
    change ⟪deriv (Real.cos height • curve + Real.sin height • normal) label, _⟫_ℝ = 0
    rw [tangentRate.deriv]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      tangentPair, crossPair, basePair, normalPair, mul_zero, add_zero]

end Cartan.FoldedVolumeAngularFrame
