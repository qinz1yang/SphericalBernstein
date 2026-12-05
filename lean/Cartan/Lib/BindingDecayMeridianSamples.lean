import Cartan.Lib.FoldedEndpointGraphChart
import Cartan.Lib.FoldedEndpointBindingLimit
import Cartan.Lib.FoldedSquareInverse

noncomputable section

open Set Metric

namespace Cartan.BindingDecayMeridianSamples

open Folded SharpContinuation FoldedCenterPreparation FoldedBindingCollar

def pack (radial : ℝ) (ray : Vec 3) : Vec 4 :=
  !₂[radial * ray 0, radial * ray 1, √(1-radial^2), radial * ray 2]

theorem recover_logq {entry logq : ℝ} (positive : 0 < entry)
    (level : entry ^ 2 = FoldedSlice.targetLevel logq) :
    Real.log (entry / √(1 - entry ^ 2)) = logq := by
  have rad : 0 < 1 - entry ^ 2 := sub_pos.mpr (level.trans_lt (FoldedSlice.targetLevel_mem _).2)
  have denom : 0 < 1 + Real.exp (2 * logq) := by positivity
  have eqn := (eq_div_iff denom.ne').mp level
  have power : Real.exp (2 * logq) = Real.exp logq ^ 2 := by rw [two_mul, Real.exp_add, sq]
  have ratio : entry / √(1 - entry ^ 2) = Real.exp logq := by
    apply (sq_eq_sq₀ (div_nonneg positive.le (Real.sqrt_nonneg _)) (Real.exp_pos _).le).mp
    rw [div_pow, Real.sq_sqrt rad.le, div_eq_iff rad.ne', ← power]
    linarith only [show entry ^ 2 * (1 + Real.exp (2*logq)) = Real.exp (2*logq) from eqn]
  rw [ratio, Real.log_exp]

theorem polar_sample {param : ℝ} {sectionMap : Field (Vec 4)} (buffer : SectionBuffer sectionMap)
    (polar : PolarFrame param sectionMap) (positive : 0 < param) (height : Field ℝ)
    {logq label : ℝ} (interiorLabel : label ∈ Ioo 0 (Real.pi/6)) (small : radiusAt param logq < polar.width) :
    physicalAngularGraph param sectionMap height (sectionBeta sectionMap logq label) label =
      pack (radiusAt param logq) (parallelSlice (sectionSlice sectionMap) logq label (height logq label)) := by
  let beta := sectionBeta sectionMap logq label
  let radial := radiusAt param logq
  have valid : label ∈ labels := ⟨by linarith [interiorLabel.1, Real.pi_pos],interiorLabel.2.le⟩
  obtain ⟨_, entryPos, level⟩ := FoldedSquareInverse.sectionBeta_facts buffer logq valid
  have logEq := recover_logq entryPos level
  have radMem := FoldedMeridianSampling.radius_range positive logq
  change radial ∈ Ioo 0 1 at radMem
  have part : 0 ≤ 1-radial^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr radMem.2.le) (show 0 ≤ 1+radial by linarith [radMem.1])]
  have axialEq : dilatedSection param sectionMap beta label 2 = √(1-radial^2) :=
    congrArg (fun pt : Vec 4 => pt 2) (polar.samples logq label interiorLabel small).2.2
  change physicalAngularGraph param sectionMap height beta label = pack radial _
  unfold physicalAngularGraph
  change Real.log (sectionMap beta label 2 / √(1 - sectionMap beta label 2 ^ 2)) = logq at logEq
  simp only [logEq, axialEq, Real.sq_sqrt part, sub_sub_cancel, Real.sqrt_sq radMem.1.le, pack]

theorem sample_in_image {dim : ℕ} {sectionMap : Field (Vec 4)} {force time map height}
    (solution : Solution dim sectionMap force time map height)
    (buffer : SectionBuffer sectionMap) (polar : PolarFrame (parameter dim) sectionMap)
    (positive : 0 < parameter dim) {axis : Vec dim} (unitAxis : ‖axis‖ = 1)
    {logq label : ℝ} (interiorLabel : label ∈ Ioo 0 (Real.pi/6)) (small : radiusAt (parameter dim) logq < polar.width)
    (unitRay : ‖parallelSlice (sectionSlice sectionMap) logq label (height logq label)‖ = 1) :
    meridianPoint axis (pack (radiusAt (parameter dim) logq)
      (parallelSlice (sectionSlice sectionMap) logq label (height logq label))) ∈ Round.inSpace (range map) := by
  let beta := sectionBeta sectionMap logq label
  let radial := radiusAt (parameter dim) logq
  let ray := parallelSlice (sectionSlice sectionMap) logq label (height logq label)
  have valid : label ∈ labels := ⟨by linarith [interiorLabel.1, Real.pi_pos],interiorLabel.2.le⟩
  have betaIn := (FoldedSquareInverse.sectionBeta_facts buffer logq valid).1
  have radMem : radial ∈ Ioo 0 1 := FoldedMeridianSampling.radius_range positive logq
  have part : 0 ≤ 1-radial^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr radMem.2.le) (show 0 ≤ 1+radial by linarith [radMem.1])]
  have normSample : ‖pack radial ray‖ = 1 := FoldedEndpointRadialWeights.weighted_unit radial _ ray unitRay
    (by rw [Real.sq_sqrt part]; ring)
  have normPoint : ‖meridianPoint axis (pack radial ray)‖ = 1 := by
    simpa only [FoldedOrbitSymmetries.act_identity, normSample] using FoldedGraphTargets.target_norm 1 axis unitAxis (pack radial ray)
  let point : Sphere (dim+5) := ⟨meridianPoint axis (pack radial ray), mem_sphere_zero_iff_norm.mpr normPoint⟩
  have placed : point ∈ meridianOrbit dim (physicalAngularGraph (parameter dim) sectionMap height beta label) := by
    refine ⟨axis, unitAxis, 1, ?_⟩
    rw [FoldedOrbitSymmetries.act_identity, polar_sample buffer polar positive height interiorLabel small]
  have source : point ∈ FoldedEndpointOrbitClosure.samples dim (physicalAngularGraph (parameter dim) sectionMap height) :=
    ⟨beta,betaIn,label,valid,placed⟩
  have member : point ∈ graphRange dim sectionMap height := subset_closure source
  exact ⟨point, solution.image.symm ▸ member, rfl⟩

theorem chord_le {dim : ℕ} {axis : Vec dim} (unitAxis : ‖axis‖ = 1) {radial : ℝ}
    (rangeRadial : radial ∈ Ioo 0 1) {ray : Vec 3} (unit : ‖ray‖ = 1) :
    dist (meridianPoint axis (pack radial ray)) (meridianPoint axis FoldedReflectionBinding.axialSample) ≤ 2*radial := by
  have place := FoldedOrbitChordTransfer.same_frame_placed 1 unitAxis (pack radial ray) FoldedReflectionBinding.axialSample
  change dist (act 1 1 _) (act 1 1 _) = _ at place
  simp only [FoldedOrbitSymmetries.act_identity] at place
  rw [place]
  let axial := √(1-radial^2)
  have part : 0 ≤ 1-radial^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr rangeRadial.2.le) (show 0 ≤ 1+radial by linarith [rangeRadial.1])]
  have axialSq : axial^2 = 1-radial^2 := Real.sq_sqrt part
  have axisRange : 0 ≤ axial := Real.sqrt_nonneg _
  have axisLe : axial ≤ 1 := by nlinarith [sq_nonneg radial]
  have smaller := mul_nonneg axisRange (sub_nonneg.mpr axisLe)
  have unitSq : ray 0 ^ 2 + ray 1 ^ 2 + ray 2 ^ 2 = 1 := by
    have eqn := EuclideanSpace.real_norm_sq_eq ray
    simpa [unit,Fin.sum_univ_three,add_assoc] using eqn.symm
  apply (sq_le_sq₀ dist_nonneg (by linarith [rangeRadial.1])).mp
  rw [dist_eq_norm, FoldedSlice.norm4_sq]
  change (radial * ray 0 - 0)^2 + (radial * ray 1 - 0)^2 + (axial - 1)^2 + (radial * ray 2 - 0)^2 ≤ _
  nlinarith only [smaller, axialSq, mul_eq_zero_of_left (sub_eq_zero.mpr unitSq) (radial^2), sq_nonneg radial]

end Cartan.BindingDecayMeridianSamples
