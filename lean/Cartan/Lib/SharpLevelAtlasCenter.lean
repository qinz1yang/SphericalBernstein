import Cartan.Proof.folded_doubled_ray_sample_closure
import Cartan.Lib.SharpLevelMixedContraction
import Cartan.Lib.SharpLevelSignedRayJets

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Cartan.SharpLevelAtlasCenter

open AngularCylinder FoldedDoubledRayAtlas FoldedSharpLevelCoordinates SharpLevelSignedRayJets

theorem gradient_germ {first second : Point 6 → ℝ} {point : Point 6} (germ : first =ᶠ[𝓝 point] second) :
    grad first =ᶠ[𝓝 point] grad second := by
  filter_upwards [eventually_eventually_nhds.mpr germ] with pos near
  change first =ᶠ[𝓝 pos] second at near
  have angular := near.comp_tendsto (continuousAt_const.prodMk (continuousAt_id (x := pos.2)) :
    ContinuousAt (fun vec : Vec 6 => (pos.1,vec)) pos.2)
  have covector := angular.gradient_eq (𝕜 := ℝ)
  unfold grad
  rw [near.fderiv_eq (𝕜 := ℝ)]
  change gradient (fun vec => first (pos.1,vec)) pos.2 = gradient (fun vec => second (pos.1,vec)) pos.2 at covector
  rw [covector]

theorem center_extension {param : ℝ} {sectionMap : Field (Vec 4)} {ray : RayMap}
    (positive : 0 < param) (forward : Forward param sectionMap ray) (chart : Coordinates ray) :
    ∃ center : Point 6 → ℝ, ContDiff ℝ ∞ center ∧ ∀ logq label, label ∈ SharpContinuation.labels →
      ∀ rot time, |time| = stripTime param (Real.exp logq) →
        let foot : Point 6 := (time,orbitRay sectionMap rot logq label 0)
        fderiv ℝ (grad center) foot = fderiv ℝ (grad chart.distance) foot := by
  let carrier := closure (samples param sectionMap (fun _ _ => 0))
  have closed : IsClosed carrier := isClosed_closure
  have zeroValues : HeightValues param (fun _ _ => 0) (fun _ => 0) := ⟨fun _ => rfl,by intros; rfl⟩
  have closedEq := Proof.folded_doubled_ray_sample_closure param positive sectionMap ray forward chart _ _ zeroValues
    continuousOn_const (by intros; norm_num)
  have included : carrier ⊆ chart.tube := by
    intro point member
    exact ((Set.ext_iff.mp closedEq point).mpr member).1
  obtain ⟨center,regular,agree⟩ := SharpLevelMixedContraction.extend_germ chart.tube_open closed included chart.smooth_distance
  refine ⟨center,regular,?_⟩
  intro logq label valid rot time clock foot
  have inside : foot ∈ carrier := subset_closure ⟨logq,label,rot,valid,clock,rfl⟩
  exact (gradient_germ (agree foot inside)).fderiv_eq

theorem chart_reads {param sign : ℝ} {sectionMap : Field (Vec 4)} {ray : RayMap}
    (forward : Forward param sectionMap ray) (chart : Coordinates ray)
    (clock : ∀ logq, |sign * FoldedCoreSlab.timeAt param logq| = stripTime param (Real.exp logq)) :
    Reads (Folded.sectionSlice sectionMap) param sign chart.distance := by
  constructor
  intro logq label valid angle small rot
  have full := Ioo_subset_Icc_self valid
  have facts := chart.reads (sign * FoldedCoreSlab.timeAt param logq) label full rot angle small
  dsimp only at facts
  rw [forward.regular logq label full rot _ (clock logq) angle small] at facts
  exact ⟨chart.smooth_distance.contDiffAt (chart.tube_open.mem_nhds facts.1),chart.angular_unit _ facts.1 facts.2.1,facts.2.2.1⟩

end Cartan.SharpLevelAtlasCenter
