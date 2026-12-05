import Cartan.Lib.FoldedSlabCenterLocation
import Cartan.Lib.FoldedLevelRayCalculus
import Cartan.Lib.FoldedContactNormalVariation

noncomputable section

open Set Filter Topology Function
open scoped ContDiff InnerProductSpace

namespace Cartan.FoldedDefiningMeridianRays

open AngularCylinder Folded FoldedCoreSlab FoldedCenterPreparation FoldedSlabCenterLocation

set_option maxHeartbeats 2500000

attribute [local irreducible] roundSection sectionSlice sectionBeta parallelSlice

theorem graph_location {dim : ℕ} {param : ℝ} (hp : 0 < param) (sectionMap : Field (Vec 4))
    (height : Field ℝ) (time label : ℝ) (rotation : FoldedBindingDisk.Rotation) (dir : Vec dim) :
    let pos := ray param sectionMap time label (height time label) rotation
    act rotation 1 (meridianPoint dir (FoldedLogMeridianModel.model param sectionMap height time label)) =
      Cylinder.location pos.1 pos.2 dir := by
  let angular := parallelSlice (sectionSlice sectionMap) time label (height time label)
  change act rotation 1 (meridianPoint dir (FoldedLogMeridianModel.insert
    (FoldedLogMeridianWeights.radius param time • angular,FoldedLogMeridianWeights.axis param time))) =
    Round.join (Real.tanh (timeAt param time) • dir) (Cylinder.warp (timeAt param time) • CoreSlabOrbitCoordinates.lift rotation false angular)
  rw [placed_insert,map_smul,(weights hp time).2.1,(weights hp time).2.2]

theorem zero_weight {moving : MovingData} {param : ℝ} (hp : 0 < param) (tube : BufferedTube moving param)
    {rows : BandRows} (buffer : SectionBuffer (roundSection moving rows)) (time label : ℝ)
    (valid : label ∈ SharpContinuation.labels) :
    FoldedContactNormalVariation.parallelWeight param (roundSection moving rows) time label 0 =
      Cylinder.warp (timeAt param time) := by
  let sectionMap := roundSection moving rows
  have sample := (FoldedLogMeridianModel.model_eq_sample hp tube buffer (0 : Field ℝ) time valid).2
  have pole : FoldedAngularSpliceAssembly.center param sectionMap time label 2 =
      FoldedLogMeridianModel.model param sectionMap 0 time label 2 := (congrArg (fun vec : Vec 4 => vec 2) sample).symm
  simp only [FoldedContactNormalVariation.parallelWeight,FoldedAngularSpliceAssembly.ratio,Real.cos_zero,
    Real.sin_zero,mul_zero,sub_zero,Finset.prod_const_one,mul_one]
  change √(1 - (FoldedAngularSpliceAssembly.center param sectionMap time label 2)^2) = _
  rw [pole,model_radius hp sectionMap]

theorem gradient_ne {param : ℝ} {sectionMap : Field (Vec 4)} {height : Field ℝ} {graph : LevelGraph 6}
    (model : Presents param sectionMap height graph) {time label angle : ℝ}
    (band : Real.exp time ∈ Ioo (1/4 : ℝ) 13) (valid : label ∈ SharpContinuation.labels)
    (small : |angle| < 1 / 2 ^ 22) (rotation : FoldedBindingDisk.Rotation) :
    grad graph.defining (ray param sectionMap time label angle rotation) ≠ 0 := by
  let points := sectionSlice sectionMap
  let chart := fun arg => ray param sectionMap time label arg rotation
  let embed := CoreSlabOrbitCoordinates.lift rotation false
  let velocity : Point 6 := (0, embed (FoldedContactGram.ray points time label angle))
  have jet : HasDerivAt chart velocity angle := (hasDerivAt_const angle (timeAt param time)).prodMk
    (embed.hasFDerivAt.comp_hasDerivAt _ (FoldedLevelRayCalculus.amplitude_rate points time label angle))
  have near : ∀ᶠ arg : ℝ in 𝓝 angle, |arg| < 1/2^22 := continuous_abs.continuousAt.eventually_lt continuousAt_const small
  have onSphere : (fun arg => ⟪(chart arg).2,(chart arg).2⟫_ℝ) =ᶠ[𝓝 angle] fun _ => (1 : ℝ) := by
    filter_upwards [near] with arg ha
    simp only [real_inner_self_eq_norm_sq,chart,(model.rays time band label valid arg ha rotation).2.1,one_pow]
  have angular : HasDerivAt (fun arg => (chart arg).2) velocity.2 angle :=
    (ContinuousLinearMap.snd ℝ ℝ (Vec 6)).hasFDerivAt.comp_hasDerivAt _ jet
  have zero := (angular.inner ℝ angular).unique ((hasDerivAt_const _ _).congr_of_eventuallyEq onSphere)
  have tangential : IsCylTangent (chart angle) velocity := by
    unfold IsCylTangent; linarith only [zero,real_inner_comm velocity.2 (chart angle).2]
  have smooth := graph.smooth_defining.contDiffAt (graph.tube_open.mem_nhds (model.rays time band label valid angle small rotation).1)
  have diff := smooth.differentiableAt (by simp)
  have reads : graph.defining ∘ chart =ᶠ[𝓝 angle] fun arg => arg - height time label :=
    near.mono fun arg ha => (model.rays time band label valid arg ha rotation).2.2.2
  have test : pairing (grad graph.defining (chart angle)) velocity = 1 := by
    rw [dot_grad diff tangential]
    exact (diff.hasFDerivAt.comp_hasDerivAt _ jet).unique (((hasDerivAt_id angle).sub_const _).congr_of_eventuallyEq reads)
  intro vanish
  change grad graph.defining (chart angle) = 0 at vanish
  simp [vanish,pairing] at test

end Cartan.FoldedDefiningMeridianRays
