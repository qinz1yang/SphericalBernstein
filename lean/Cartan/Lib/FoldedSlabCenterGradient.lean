import Cartan.Lib.CoreSlabOrbitCoordinates
import Cartan.Lib.CoreSlabMeridianRates
import Cartan.Lib.CylinderProjectedVectors
import Cartan.Lib.FoldedEndpointAngularFrame

noncomputable section

open Set Filter Topology Function
open scoped InnerProductSpace ContDiff

namespace Cartan.FoldedSlabCenterGradient

open AngularCylinder CoreSlabOrbitCoordinates Folded FoldedCoreSlab FoldedCenterPreparation

theorem test_curve {graph : LevelGraph 6} {curve : ℝ → Point 6} {site rate : ℝ} {velocity : Point 6}
    (member : curve site ∈ graph.tube) (motion : HasDerivAt curve velocity site)
    (unit : ∀ᶠ arg in 𝓝 site, ‖(curve arg).2‖ = 1)
    (value : HasDerivAt (graph.distance ∘ curve) rate site) :
    pairing (grad graph.distance (curve site)) velocity = rate := by
  have angular := (ContinuousLinearMap.snd ℝ ℝ (Vector 6)).hasFDerivAt.comp_hasDerivAt site motion
  change HasDerivAt (fun arg => (curve arg).2) velocity.2 site at angular
  have normEq : (fun arg => ⟪(curve arg).2,(curve arg).2⟫_ℝ) =ᶠ[𝓝 site] fun _ => 1 := by
    filter_upwards [unit] with arg good
    simp [good]
  have zero := (angular.inner ℝ angular).unique ((hasDerivAt_const site (1 : ℝ)).congr_of_eventuallyEq normEq)
  have tang : IsCylTangent (curve site) velocity := by
    unfold IsCylTangent
    linarith only [zero, real_inner_comm velocity.2 (curve site).2]
  have diff := ((graph.smooth_distance _ member).contDiffAt (graph.tube_open.mem_nhds member)).differentiableAt (by simp)
  rw [dot_grad diff tang]
  exact (diff.hasFDerivAt.comp_hasDerivAt site motion).unique value

theorem sample_gradient {points : Field (Vec 3)} {param time label : ℝ}
    {graph : LevelGraph 6} (hp : 0 < param) (band : Real.exp time ∈ Ioo (1/4 : ℝ) 13)
    (rotation : FoldedBindingDisk.Rotation) (normalUnit : ‖sliceNormal points time label‖ = 1)
    (sliceDiff : DifferentiableAt ℝ (uncurry points) (time,label))
    (facts : ∀ arg offset : ℝ, Real.exp arg ∈ Ioo (1/4 : ℝ) 13 → |offset| < 1/2^22 →
      let pos := sample points param rotation false arg label offset
      pos ∈ graph.tube ∧ ‖pos.2‖ = 1 ∧ graph.distance pos = offset) :
    let pos := sample points param rotation false time label 0
    grad graph.distance pos = (-(measureSlice points param time label).speed,
      lift rotation false (sliceNormal points time label)) := by
  let embed := lift rotation false
  let normal := sliceNormal points time label
  let chart := sample points param rotation false
  let pos := chart time label 0
  have here := facts time 0 band (by norm_num)
  have near : ∀ᶠ offset : ℝ in 𝓝 0, |offset| < 1/2^22 :=
    continuous_abs.continuousAt.eventually_lt continuousAt_const (by norm_num)
  have rayJet : HasDerivAt (chart time label) (0,embed normal) 0 := by
    change HasDerivAt (fun arg => (timeAt param time,embed (Real.cos arg • points time label + Real.sin arg • normal))) _ 0
    have motion := ((Real.hasDerivAt_cos 0).smul_const (points time label)).add
      ((Real.hasDerivAt_sin 0).smul_const normal)
    simpa [chart,sample,parallelSlice,embed,normal,Function.comp_def] using
      (hasDerivAt_const 0 (timeAt param time)).prodMk (embed.hasFDerivAt.comp_hasDerivAt 0 motion)
  have test := test_curve (graph := graph) (curve := chart time label) here.1 rayJet (near.mono fun arg ha => (facts time arg band ha).2.1)
    ((hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq (near.mono fun arg ha => (facts time arg band ha).2.2))
  have innerNormal : ⟪(grad graph.distance pos).2,embed normal⟫_ℝ = 1 := by
    simpa only [pairing,mul_zero,zero_add] using test
  have same : (grad graph.distance pos).2 = embed normal := by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    have square := norm_sub_sq_real (grad graph.distance pos).2 (embed normal)
    have unit : ‖embed normal‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, lift_inner, real_inner_self_eq_norm_sq, normalUnit,one_pow]
    rw [innerNormal,unit,graph.angular_unit pos here.1 here.2.1] at square
    nlinarith
  refine Prod.ext ?_ same
  have pointJet := (sliceDiff.comp (f := fun arg : ℝ => (arg,label)) time (by fun_prop)).hasDerivAt
  change HasDerivAt (fun arg => points arg label) (derivAxis 0 points time label) time at pointJet
  have timeJet : HasDerivAt (fun arg => chart arg label 0)
      ((timeRate param time)⁻¹,embed (derivAxis 0 points time label)) time := by
    simpa only [chart,sample,embed,Function.comp_apply,parallelSlice,Real.cos_zero,Real.sin_zero,one_smul,zero_smul,add_zero] using
      (CoreSlabMeridianRates.time_derivative hp time).prodMk (embed.hasFDerivAt.comp_hasDerivAt time pointJet)
  have nearTime := Real.continuous_exp.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds band)
  have clock := test_curve (graph := graph) (curve := fun arg => chart arg label 0) here.1 timeJet
    (nearTime.mono fun arg ha => (facts arg 0 ha (by norm_num)).2.1)
    ((hasDerivAt_const time (0 : ℝ)).congr_of_eventuallyEq
      (nearTime.mono fun arg ha => (facts arg 0 ha (by norm_num)).2.2))
  change (grad graph.distance pos).1 * (timeRate param time)⁻¹ +
    ⟪(grad graph.distance pos).2,embed (derivAxis 0 points time label)⟫_ℝ = 0 at clock
  rw [same,lift_inner,real_inner_comm] at clock
  have rate : 0 < timeRate param time := by unfold timeRate; positivity
  change (grad graph.distance pos).1 = -⟪timeRate param time • derivAxis 0 points time label,normal⟫_ℝ
  rw [real_inner_smul_left]
  field_simp [rate.ne'] at clock
  linarith only [clock]

theorem gradient {data : MovingData} {rows : BandRows} {param time label : ℝ}
    {height : Field ℝ} {graph : LevelGraph 6} (hp : 0 < param) (tube : BufferedTube data param)
    (smooth : ∀ band, ContDiff ℝ ∞ (rows band)) (buffer : SectionBuffer (roundSection data rows))
    (model : Presents param (roundSection data rows) height graph)
    (band : Real.exp time ∈ Ioo (1/4 : ℝ) 13) (valid : label ∈ SharpContinuation.labels)
    (rotation : FoldedBindingDisk.Rotation) :
    let points := sectionSlice (roundSection data rows)
    let pos := ray param (roundSection data rows) time label 0 rotation
    grad graph.distance pos = (-(measureSlice points param time label).speed,
      lift rotation false (sliceNormal points time label)) := by
  have ident (arg offset : ℝ) := sample_eq data rows param rotation false arg label offset
  simp only [sign,Bool.false_eq_true,ite_false,one_mul] at ident
  rw [← ident]
  apply sample_gradient (graph := graph) hp band rotation (FoldedEndpointAngularFrame.log_normal tube smooth buffer time valid).2.1
    ((FoldedEndpointAngularFrame.log_slice tube smooth buffer time valid).1.differentiableAt (by simp))
  intro arg offset harg hoffset
  rw [ident]
  obtain ⟨member,unit,dist,_⟩ := model.rays arg harg label valid offset hoffset rotation
  exact ⟨member,unit,dist⟩

end Cartan.FoldedSlabCenterGradient
