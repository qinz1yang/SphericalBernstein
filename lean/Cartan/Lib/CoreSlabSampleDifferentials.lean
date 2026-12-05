import Cartan.Lib.CoreSlabOrbitCoordinates
import Cartan.Lib.CoreSlabRayGradient
import Cartan.Lib.CoreSlabMeridianRates

noncomputable section

open Set Filter Topology
open scoped InnerProductSpace

namespace Cartan.CoreSlabSampleDifferentials

open FoldedCoreSlab CoreSlabOrbitCoordinates CoreSlabRayGradient CoreSlabMeridianRates
open AngularCylinder FoldedContactGram FoldedBindingMatrix BindingCayleyColumns

def Samples (points : Field (Vec 3)) (param : ℝ) (height : Field ℝ) (graph : LevelGraph 6)
    (reverse : Bool) : Prop := ∀ time, Real.exp time ∈ Ioo (1/4 : ℝ) 13 →
    ∀ label ∈ Icc (0 : ℝ) (Real.pi/6), ∀ angle : ℝ, |angle| < 1/2^22 → ∀ rot,
    let pos := sample points param rot reverse time label angle
    pos ∈ graph.tube ∧ ‖pos.2‖ = 1 ∧ graph.distance pos - graph.defining pos = sign reverse * height time label

theorem samples_of_presents {data : MovingData} {rows : Folded.BandRows} {param : ℝ}
    {height : Field ℝ} {graph : LevelGraph 6}
    (model : Presents param (Folded.roundSection data rows) height graph)
    (odd : ∀ time label, label ∈ SharpContinuation.labels → height time (-label) = -height time label)
    (reverse : Bool) : Samples (Folded.sectionSlice (Folded.roundSection data rows)) param height graph reverse := by
  intro time radial label valid angle bound rot
  have hl : label ∈ SharpContinuation.labels := ⟨by linarith [valid.1,Real.pi_pos],valid.2⟩
  have hr : sign reverse * label ∈ SharpContinuation.labels := by
    cases reverse
    · simpa [sign] using hl
    · simp only [sign,ite_true,neg_one_mul]
      exact ⟨neg_le_neg valid.2,by linarith [valid.1, Real.pi_pos]⟩
  have ha : |sign reverse * angle| < 1/2^22 := by cases reverse <;> simpa [sign] using bound
  have hh : height time (sign reverse * label) = sign reverse * height time label := by
    cases reverse <;> simp [sign,odd _ _ hl]
  rw [sample_eq]
  obtain ⟨member,unit,dist,defn⟩ := model.rays time radial _ hr _ ha rot
  exact ⟨member,unit,by rw [dist,defn,hh]; ring⟩

theorem off_orthogonal {points : Field (Vec 3)} {param time label angle : ℝ} {height : Field ℝ}
    {graph : LevelGraph 6} {reverse : Bool} (samples : Samples points param height graph reverse)
    (radial : Real.exp time ∈ Ioo (1/4 : ℝ) 13) (valid : label ∈ Icc (0 : ℝ) (Real.pi/6))
    (bound : |angle| < 1/2^22) (rot : Rotation)
    (gaps : ∀ pole, sliceGap (reflect reverse (parallelSlice points time label angle)) pole ≠ 0) :
    let pos := sample points param rot reverse time label angle
    ∀ pole, ⟪(rotate rot).symm (residual graph pos).2, off pole⟫_ℝ = 0 := by
  let vec := reflect reverse (parallelSlice points time label angle)
  let pos := sample points param rot reverse time label angle
  obtain ⟨member,_,_⟩ := samples time radial label valid angle bound rot
  change ∀ pole, ⟪(rotate rot).symm (residual graph pos).2, off pole⟫_ℝ = 0
  intro pole
  obtain ⟨coeff,nonzero,motion,start⟩ := orbit_arc vec pole (gaps pole)
  let turning := FoldedEndpointRotationArcs.rotation pole
  let curve := fun step => sample points param (rot * turning step) reverse time label angle
  have chart (step : ℝ) : curve step = (timeAt param time,rotate rot (rotate (turning step) (insertMeridian vec))) := by
    change (timeAt param time,rotate (rot * turning step) (insertMeridian vec)) = _
    rw [rotate_product]
  have initial : curve 0 = pos := by rw [chart,start]; rfl
  have jet : HasDerivAt curve (0, rotate rot (coeff • off pole)) 0 := by
    rw [funext chart]
    exact (hasDerivAt_const 0 _).prodMk ((rotate rot).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 motion)
  have unit : ∀ step, ‖(curve step).2‖ = 1 := fun step => (samples time radial label valid angle bound _).2.1
  have value : ∀ step, graph.distance (curve step) - graph.defining (curve step) = sign reverse * height time label :=
    fun step => (samples time radial label valid angle bound _).2.2
  have test := along_curve initial member jet (Eventually.of_forall unit)
    ((hasDerivAt_const 0 _).congr_of_eventuallyEq (Eventually.of_forall value))
  change (residual graph pos).1 * 0 + ⟪(residual graph pos).2,rotate rot (coeff • off pole)⟫_ℝ = 0 at test
  rw [mul_zero,zero_add,map_smul,real_inner_smul_right,mul_eq_zero] at test
  have eqn := (rotate rot).inner_map_map ((rotate rot).symm (residual graph pos).2) (off pole)
  rw [LinearIsometryEquiv.apply_symm_apply] at eqn
  exact eqn ▸ (test.resolve_left nonzero)

structure Tests (points : Field (Vec 3)) (param time label angle : ℝ) (height : Field ℝ)
    (rot : Rotation) (reverse : Bool) (error : Point 6) : Prop where
  ray : ⟪error.2,lift rot reverse (FoldedContactGram.ray points time label angle)⟫_ℝ = 0
  angular : let width := (measureSlice points param time label).length
    width * stretchAt points param time label angle 0 *
      ⟪error.2,lift rot reverse (FoldedContactGram.tangent points time label)⟫_ℝ = sign reverse * derivAxis 1 height time label
  radial : error.1 + slideAt points param time label angle *
      ⟪error.2,lift rot reverse (FoldedContactGram.tangent points time label)⟫_ℝ =
      sign reverse * (timeRate param time * derivAxis 0 height time label)

theorem tests_of_samples {points : Field (Vec 3)} {param time label angle : ℝ} {height : Field ℝ}
    {graph : LevelGraph 6} {reverse : Bool} (samples : Samples points param height graph reverse)
    (positive : 0 < param) (radial : Real.exp time ∈ Ioo (1/4 : ℝ) 13) (valid : label ∈ Ioo (0 : ℝ) (Real.pi/6))
    (bound : |angle| < 1/2^22) (rot : Rotation) (frame : Frame points param time label)
    (smooth : DifferentiableAt ℝ (Function.uncurry height) (time,label)) :
    Tests points param time label angle height rot reverse (residual graph (sample points param rot reverse time label angle)) := by
  let chart := sample points param rot reverse
  let pos := chart time label angle
  let error := residual graph pos
  let liftMap := lift rot reverse
  let normal := FoldedContactGram.ray points time label angle
  let tangent := FoldedContactGram.tangent points time label
  let rate := timeRate param time
  let sl := measureSlice points param time label
  let stretch := stretchAt points param time label angle 0
  let slide := slideAt points param time label angle
  let dir := sign reverse
  have member : pos ∈ graph.tube := (samples time radial label (Ioo_subset_Icc_self valid) angle bound rot).1
  have nearA : ∀ᶠ arg in 𝓝 angle, |arg| < 1/2^22 := continuous_abs.continuousAt.eventually_lt continuousAt_const bound
  have nearZ : ∀ᶠ arg in 𝓝 label, arg ∈ Ioo (0 : ℝ) (Real.pi/6) := isOpen_Ioo.mem_nhds valid
  have nearT : ∀ᶠ arg in 𝓝 time, Real.exp arg ∈ Ioo (1/4 : ℝ) 13 :=
    Real.continuous_exp.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds radial)
  have normalEq : ⟪error.2,liftMap normal⟫_ℝ = 0 := by
    let curve := chart time label
    have jet : HasDerivAt curve (0,liftMap normal) angle := (hasDerivAt_const _ _).prodMk
      (liftMap.hasFDerivAt.comp_hasDerivAt angle (((Real.hasDerivAt_cos angle).smul_const (points time label)).add
        ((Real.hasDerivAt_sin angle).smul_const (sliceNormal points time label))))
    have facts := nearA.mono fun arg ha => samples time radial label (Ioo_subset_Icc_self valid) arg ha rot
    have value := (hasDerivAt_const angle (dir * height time label)).congr_of_eventuallyEq (facts.mono fun _ h => h.2.2)
    have tested := along_curve (curve := curve) (point := pos) rfl member jet (facts.mono fun _ h => h.2.1) value
    simpa only [pairing,mul_zero,zero_add] using tested
  refine ⟨normalEq,?_,?_⟩
  · let curve := fun arg => chart time arg angle
    have jet : HasDerivAt curve (0,liftMap ((sl.length * stretch) • tangent)) label :=
      (hasDerivAt_const _ _).prodMk (liftMap.hasFDerivAt.comp_hasDerivAt label (angular_derivative frame angle))
    have facts := nearZ.mono fun arg hz => samples time radial arg (Ioo_subset_Icc_self hz) angle bound rot
    have d := (smooth.comp (f := fun arg : ℝ => (time,arg)) label (by fun_prop)).hasDerivAt
    change HasDerivAt (height time) (derivAxis 1 height time label) label at d
    have value := (d.const_mul dir).congr_of_eventuallyEq (facts.mono fun _ h => h.2.2)
    have tested := along_curve (curve := curve) (point := pos) rfl member jet (facts.mono fun _ h => h.2.1) value
    simpa only [pairing,mul_zero,zero_add,map_smul,real_inner_smul_right] using tested
  · let curve := fun arg => chart arg label angle
    have jet : HasDerivAt curve (rate⁻¹,liftMap (rate⁻¹ • (sl.speed • normal + slide • tangent))) time :=
      (time_derivative positive time).prodMk (liftMap.hasFDerivAt.comp_hasDerivAt time (radial_derivative frame positive angle))
    have facts := nearT.mono fun arg ht => samples arg ht label (Ioo_subset_Icc_self valid) angle bound rot
    have d := (smooth.comp (f := fun arg : ℝ => (arg,label)) time (by fun_prop)).hasDerivAt
    change HasDerivAt (fun arg => height arg label) (derivAxis 0 height time label) time at d
    have value := (d.const_mul dir).congr_of_eventuallyEq (facts.mono fun _ h => h.2.2)
    have tested := along_curve (curve := curve) (point := pos) rfl member jet (facts.mono fun _ h => h.2.1) value
    change error.1 * rate⁻¹ + ⟪error.2,liftMap (rate⁻¹ • (sl.speed • normal + slide • tangent))⟫_ℝ = _ at tested
    rw [map_smul,map_add,map_smul,map_smul,real_inner_smul_right,inner_add_right,
      real_inner_smul_right,real_inner_smul_right,normalEq,mul_zero,zero_add] at tested
    have ratePos : 0 < rate := by dsimp [rate,timeRate]; positivity
    change error.1 + slide * ⟪error.2,liftMap tangent⟫_ℝ = dir * (rate * _)
    field_simp [ratePos.ne'] at tested
    linear_combination tested

end Cartan.CoreSlabSampleDifferentials
