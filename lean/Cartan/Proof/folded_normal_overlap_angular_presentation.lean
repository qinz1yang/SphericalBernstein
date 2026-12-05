import Cartan.Spec.folded_normal_overlap_angular_presentation
import Cartan.Proof.folded_buffered_ray_order_injection
import Cartan.Lib.FoldedSheetOrbitLocalization
import Cartan.Lib.FoldedSheetJetRestriction
import Cartan.Lib.FoldedGraphTargets

noncomputable section

open Set Function
open scoped ContDiff

namespace Cartan.Proof

open Folded SharpContinuation FoldedCenterPreparation FoldedBindingCollar FoldedShortAngularCover
open FoldedLogMeridianModel FoldedLogOrbitPatches FoldedLogMeridianWeights
open FoldedSheetOrbitLocalization FoldedSheetJetRestriction

private theorem model_nonaxial_ray {param : ℝ} (positive : 0 < param) (sectionMap : Field (Vec 4))
    (height : Field ℝ) (site : ℝ × ℝ) : FoldedSlice.nonaxial (uncurry (model param sectionMap height) site) =
      FoldedTestMeridian.ray param sectionMap (site, uncurry height site) := by
  have axisSq : axis param site.1 ^ 2 = 1 - radiusAt param site.1 ^ 2 :=
    BindingRadiusDifferential.time_inverse_sq positive site.1
  have sameRadius : radius param site.1 = radiusAt param site.1 :=
    (sq_eq_sq₀ (radius_pos positive _).le (BindingRadiusDifferential.radius_pos positive _).le).mp
      (by linarith only [unit_weights positive site.1, axisSq])
  calc
    _ = radius param site.1 • parallelSlice (sectionSlice sectionMap) site.1 site.2 (uncurry height site) := by
      ext index
      fin_cases index <;> rfl
    _ = _ := congrArg (fun radial : ℝ => radial • _) sameRadius

private theorem buffered_common_site {dim : ℕ} {param : ℝ} {sectionMap : Field (Vec 4)}
    (positive : 0 < param) (buffer : SectionBuffer sectionMap)
    (injectiveRay : InjOn (FoldedTestMeridian.ray param sectionMap) FoldedTestMeridian.closedTube)
    {left right : Field ℝ} {first second : ℝ × ℝ} (validFirst : first.2 ∈ labels) (validSecond : second.2 ∈ labels)
    (smallFirst : |uncurry left first| ≤ 1 / 2 ^ 18) (smallSecond : |uncurry right second| ≤ 1 / 2 ^ 18)
    {point : Sphere (dim + 5)} (firstOrbit : point ∈ meridianOrbit dim (uncurry (model param sectionMap left) first))
    (secondOrbit : point ∈ meridianOrbit dim (uncurry (model param sectionMap right) second)) :
    (first, uncurry left first) = (second, uncurry right second) := by
  obtain ⟨firstAxis, firstUnit, firstRotation, firstValue⟩ := firstOrbit
  obtain ⟨secondAxis, secondUnit, secondRotation, secondValue⟩ := secondOrbit
  have chord := FoldedOrbitChordTransfer.section_chord_le firstUnit secondUnit firstRotation secondRotation
    (ordered buffer positive left first.1 validFirst smallFirst) (ordered buffer positive right second.1 validSecond smallSecond)
    (axis_pos positive first.1).le (axis_pos positive second.1).le
  have placed : PhysicalChamberOrbitChords.placed firstRotation firstAxis _ =
      PhysicalChamberOrbitChords.placed secondRotation secondAxis _ := firstValue.symm.trans secondValue
  simp only [uncurry] at placed
  rw [placed, dist_self] at chord
  apply injectiveRay ⟨⟨trivial, validFirst⟩, abs_le.mp smallFirst⟩ ⟨⟨trivial, validSecond⟩, abs_le.mp smallSecond⟩
  rw [← model_nonaxial_ray positive sectionMap left first, ← model_nonaxial_ray positive sectionMap right second]
  exact congrArg FoldedSlice.nonaxial (dist_le_zero.mp chord)

attribute [local irreducible] Folded.roundSection Folded.fittedRows FoldedLogMeridianModel.model

set_option maxHeartbeats 1600000 in
theorem folded_normal_overlap_angular_presentation : Cartan.Spec.folded_normal_overlap_angular_presentation := by
  intro moving dim large param tube rows caps sectionMap buffer surface cut cutPos innerHeight outerHeight inn out
  have dimReal : (1 : ℝ) < dim := by exact_mod_cast (show 1 < dim by omega)
  have positive : 0 < param := div_pos (by norm_num) (sub_pos.mpr dimReal)
  have regular : ∀ band, ContDiff ℝ ∞ (rows band) := fun band => (caps band).1
  have injectiveRay := (folded_buffered_ray_order_injection moving param positive tube rows regular buffer).1
  have overlap (time label : ℝ) (innerZone : radiusAt param time < 2 * cut) (outerZone : cut < radiusAt param time)
      (valid : label ∈ labels) : innerHeight time label = outerHeight time label := by
    let site := (time,label)
    let sample := uncurry (model param sectionMap innerHeight) site
    let pole : Vec dim := EuclideanSpace.single ⟨0, by omega⟩ 1
    have unitPole : ‖pole‖ = 1 := by simp [pole]
    have unitSample : ‖sample‖ = 1 := model_unit (data := moving) (param := param) (rows := rows)
      positive tube regular buffer innerHeight site ⟨trivial, valid⟩
    let point : Sphere (dim + 5) := ⟨act 1 1 (meridianPoint pole sample), mem_sphere_zero_iff_norm.mpr
      ((FoldedGraphTargets.target_norm 1 pole unitPole sample).trans unitSample)⟩
    have firstOrbit : point ∈ meridianOrbit dim sample := ⟨pole, unitPole, 1, rfl⟩
    have rad : pointRadius point = radiusAt param time := orbit_radius positive (sectionMap := sectionMap)
      (height := innerHeight) (site := site) firstOrbit
    have firstImage : point ∈ graphRange dim sectionMap innerHeight := by
      rw [graph_closure (data := moving) (rows := rows) positive tube buffer]
      exact subset_closure ⟨site, ⟨trivial, valid⟩, firstOrbit⟩
    have inSurface := (inn.image point (show pointRadius point < 2 * cut from rad.trans_lt innerZone)).mp firstImage
    have secondImage := (out.image point (show cut < pointRadius point from outerZone.trans_eq rad.symm)).mpr inSurface
    have clock := read_orbit positive sectionMap innerHeight (site := site) firstOrbit
    obtain ⟨other, otherValid, secondOrbit⟩ := actual_orbit (moving := moving) (rows := rows) (time := time)
      (height := outerHeight) positive tube regular buffer isOpen_Ioi
      out.continuousHeight clock outerZone secondImage
    have wider : (1 / 2 ^ 23 : ℝ) ≤ 1 / 2 ^ 18 := by norm_num
    have same := buffered_common_site positive buffer injectiveRay (left := innerHeight) (right := outerHeight)
      (first := site) (second := other) valid otherValid.2 ((inn.size time label innerZone valid).trans wider)
      ((out.size other.1 other.2 otherValid.1 otherValid.2).trans wider) firstOrbit secondOrbit
    obtain rfl : other = site := (congrArg Prod.fst same).symm
    exact congrArg Prod.snd same
  let angle : Field ℝ := fun time label => if radiusAt param time < 2 * cut then innerHeight time label else outerHeight time label
  have onInner : AgreesOn param (Iio (2 * cut)) angle innerHeight := by
    intro site member
    exact if_pos (show radiusAt param site.1 < 2 * cut from member.1)
  have onOuter : AgreesOn param (Ioi cut) angle outerHeight := by
    intro site member
    by_cases small : radiusAt param site.1 < 2 * cut
    · exact (if_pos small).trans (overlap site.1 site.2 small member.1 member.2)
    · exact if_neg small
  have cover (radial : ℝ) : ∃ (zone : Set ℝ) (localHeight : Field ℝ), IsOpen zone ∧ radial ∈ zone ∧
      SheetOn dim sectionMap surface zone localHeight ∧ AgreesOn param zone angle localHeight := by
    by_cases small : radial < 2 * cut
    · exact ⟨_, _, isOpen_Iio, small, inn, onInner⟩
    · exact ⟨_, _, isOpen_Ioi, show cut < radial by linarith, out, onOuter⟩
  refine ⟨angle, presentation_of_local_sheets (radius_continuous positive) ?_ cover⟩
  ext point
  obtain ⟨zone, localHeight, opened, inside, sheet, agree⟩ := cover (pointRadius point)
  exact (graph_congr_on (moving := moving) (rows := rows) (first := angle) (second := localHeight)
    positive tube buffer opened agree inside).trans (sheet.image point inside)

end Cartan.Proof
