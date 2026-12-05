import Cartan.Lib.CoreSlabSampleDifferentials

noncomputable section

open Set Filter Topology
open scoped InnerProductSpace

namespace Cartan.CoreSlabRegularProjection

open CoreSlabOrbitCoordinates CoreSlabRayGradient CoreSlabMeridianRates CoreSlabSampleDifferentials
open FoldedContactGram FoldedChamberHessianFiber AngularCylinder FoldedBindingMatrix BindingCayleyColumns

theorem angular_component {points : Field (Vec 3)} {param time label angle : ℝ} {rot : Rotation} {reverse : Bool}
    {error : Point 6} (frame : Frame points param time label)
    (offZero : ∀ pole, ⟪(rotate rot).symm error.2,off pole⟫_ℝ = 0)
    (positionZero : ⟪lift rot reverse (parallelSlice points time label angle),error.2⟫_ℝ = 0)
    (rayZero : ⟪error.2,lift rot reverse (FoldedContactGram.ray points time label angle)⟫_ℝ = 0) :
    ‖error.2‖ ^ 2 = ⟪error.2,lift rot reverse (FoldedContactGram.tangent points time label)⟫_ℝ ^ 2 := by
  obtain ⟨meridian,eqn⟩ := of_orthogonal_off _ offZero
  let vec := (reflect reverse).symm meridian
  have represented : error.2 = lift rot reverse vec := by
    change error.2 = rotate rot (insertMeridian (reflect reverse ((reflect reverse).symm meridian)))
    rw [LinearIsometryEquiv.apply_symm_apply,← eqn,LinearIsometryEquiv.apply_symm_apply]
  rw [represented,lift_inner,real_inner_comm] at positionZero
  rw [represented,lift_inner] at rayZero
  simp only [parallelSlice,inner_add_right,real_inner_smul_right] at positionZero
  simp only [FoldedContactGram.ray,inner_add_right,real_inner_smul_right] at rayZero
  have base : ⟪vec,points time label⟫_ℝ = 0 := by
    linear_combination Real.cos angle * positionZero - Real.sin angle * rayZero -
      ⟪vec,points time label⟫_ℝ * Real.cos_sq_add_sin_sq angle
  have normal : ⟪vec,sliceNormal points time label⟫_ℝ = 0 := by
    linear_combination Real.sin angle * positionZero + Real.cos angle * rayZero -
      ⟪vec,sliceNormal points time label⟫_ℝ * Real.cos_sq_add_sin_sq angle
  have expand := FoldedContactFrameCalculus.frame_expand _ _ _ vec frame.pointUnit frame.normalUnit frame.tangentUnit
    frame.pointNormal frame.pointTangent frame.normalTangent
  simp only [(real_inner_comm ..).trans base,(real_inner_comm ..).trans normal,zero_smul,zero_add] at expand
  rw [represented,← real_inner_self_eq_norm_sq,lift_inner,lift_inner]
  conv_lhs => lhs; rw [expand]
  rw [real_inner_smul_left,real_inner_comm vec, pow_two]

theorem regular_bound {sectionMap : Field (Vec 4)} {param time label angle : ℝ} {height : Field ℝ}
    {graph : LevelGraph 6} {reverse : Bool}
    (samples : Samples (Folded.sectionSlice sectionMap) param height graph reverse)
    (positive : 0 < param) (radial : Real.exp time ∈ Ioo (1/4 : ℝ) 13)
    (valid : label ∈ Ioo (0 : ℝ) (Real.pi/6)) (size : |angle| ≤ 1/2^23) (rot : Rotation)
    (regular : Regular (Folded.sectionSlice sectionMap))
    (budget : (dataAt (Folded.sectionSlice sectionMap) param time label).WithinBudget)
    (smooth : SharpContinuation.ChamberSmooth height) (jet : SharpContinuation.ClosedJet param sectionMap height) :
    length (residual graph (sample (Folded.sectionSlice sectionMap) param rot reverse time label angle)) ≤ 1/16 := by
  let points := Folded.sectionSlice sectionMap
  let pos := sample points param rot reverse time label angle
  let error := residual graph pos
  have near : (univ : Set ℝ) ×ˢ Ioo (0:ℝ) (Real.pi/6) ∈ 𝓝 (time,label) :=
    (isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _,valid⟩
  have center := (regular.1 (time,label) ⟨mem_univ _,valid⟩).contDiffAt near
  have unit : ∀ᶠ site : ℝ × ℝ in 𝓝 (time,label), ‖points site.1 site.2‖ = 1 :=
    eventually_of_mem near fun site hs => (regular.2 site.1 site.2 hs.2).1
  obtain ⟨_,immersion,gaps⟩ := regular.2 time label valid
  have frame := FoldedContactRegularFrame.of_regular param center unit (norm_pos_iff.mp immersion)
  have dist := fun pole => distinct budget size gaps pole
  have signedGaps (pole : Fin 3) : sliceGap (reflect reverse (parallelSlice points time label angle)) pole ≠ 0 := by
    cases reverse
    · exact (dist pole).ne'
    · change sliceGap (FoldedOrbitGapReflection.mirror _) pole ≠ 0
      rw [FoldedOrbitGapReflection.mirror_gap]; exact (dist _).ne'
  have bound : |angle| < 1/2^22 := size.trans_lt (by norm_num)
  have offZero := off_orthogonal samples radial (Ioo_subset_Icc_self valid) bound rot signedGaps
  have posUnit : ‖pos.2‖ = 1 := (samples time radial label (Ioo_subset_Icc_self valid) angle bound rot).2.1
  have tangent : IsCylTangent pos error := (grad_mem posUnit graph.distance).sub (grad_mem posUnit graph.defining)
  have tests := tests_of_samples samples positive radial valid bound rot frame
    (((smooth (time,label) ⟨mem_univ _,valid⟩).contDiffAt near).differentiableAt (by simp))
  have normEq := angular_component (error := error) frame offZero tangent tests.ray
  have signOne : |sign reverse| = 1 := by cases reverse <;> norm_num [sign]
  have sqBound := covector_bound frame.positive budget.2.1 budget.2.2 (half_stretch budget size 0)
    (Real.abs_sin_le_one angle) signOne (jet.2 time label valid) tests.angular tests.radial
  change length error ≤ _
  apply (sq_le_sq₀ (length_nonneg _) (by norm_num)).mp
  rw [length_sq,dot_self,normEq]
  exact sqBound

end Cartan.CoreSlabRegularProjection
