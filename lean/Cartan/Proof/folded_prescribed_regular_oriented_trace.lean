import Cartan.Spec.folded_prescribed_regular_oriented_trace
import Cartan.Lib.FoldedPrescribedRegularSamples
import Cartan.Lib.OrientedDefiningLift
import Cartan.Lib.FoldedPrincipalMeridianMean
import Cartan.Lib.FoldedInteriorAngularChart

noncomputable section

open Set Filter Topology Function
open scoped ContDiff InnerProductSpace

namespace Cartan.Proof

open Folded FoldedCenterPreparation SharpContinuation Round AngularCylinder FoldedCoreSlab
open FoldedSharpLevelCoordinates FoldedPrescribedRegularSamples DefiningCylinderLiftMean CylinderSlabPackedTrace

set_option maxHeartbeats 1800000

attribute [local irreducible] roundSection sectionSlice sectionBeta parallelSlice

private theorem meridian_orientation {size : ℕ} (large : 2 ≤ size+1) {param : ℝ}
    (paramEq : param = parameter (size+1)) (positive : 0 < param) {moving : MovingData} (tube : BufferedTube moving param)
    {rows : BandRows} (caps : SmoothCapRows (fittedRows moving param) rows) (buffer : SectionBuffer (roundSection moving rows))
    {height : Field ℝ} (smooth : ChamberSmooth height) (gate : ClosedJet param (roundSection moving rows) height)
    {graph : LevelGraph 6} (pres : Presentation param (roundSection moving rows) height graph) :
    ∃ sign : ℝ, |sign| = 1 ∧ ∀ time label : ℝ, label ∈ Ioo (0 : ℝ) (Real.pi/6) →
      let sectionMap := roundSection moving rows
      let pos := ray param sectionMap time label (height time label) 1
      weightedMean (radialDrift param) graph.defining pos = sign * (Cylinder.warp pos.1 *
        (physicalGeometry (size+1) (physicalAngularGraph param sectionMap height) (sectionBeta sectionMap time label) label).trace) := by
  let sectionMap := roundSection moving rows
  let physical := physicalAngularGraph param sectionMap height
  let domain : Set (ℝ × ℝ) := univ ×ˢ Ioo (0 : ℝ) (Real.pi/6)
  let foot := fun arg : ℝ × ℝ => (sectionBeta sectionMap arg.1 arg.2,arg.2)
  let pos := fun arg : ℝ × ℝ => ray param sectionMap arg.1 arg.2 (uncurry height arg) 1
  let vector := axis (0 : Fin (size+1))
  have vectorUnit : ‖vector‖ = 1 := by simp [vector,axis]
  let place := PhysicalGraphPlacement.meridian vector vectorUnit
  let carried := fun arg => OrientedDefiningLift.liftGradient vector graph (pos arg)
  let normal := fun arg => place (uncurry (compactNormal physical) (foot arg))
  let signAt := fun arg => ⟪direction (carried arg),normal arg⟫_ℝ
  have rowsRegular := fun band => (caps band).1
  have bound (time label : ℝ) (valid : label ∈ labels) : |height time label| ≤ 1/2^18 :=
    (gate.1 time label valid).trans (by norm_num)
  have footInside {arg : ℝ × ℝ} (inside : arg ∈ domain) : interior (foot arg).1 (foot arg).2 :=
    ⟨(FoldedSquareInverse.sectionBeta_facts buffer arg.1 (signed_label inside.2)).1,inside.2⟩
  have regular := FoldedEndpointPrincipalMeridian.regular positive tube rowsRegular buffer smooth bound
  have immersion {loc : ℝ × ℝ} (inside : interior loc.1 loc.2) :=
    FoldedEndpointPrincipalMeridian.immersed_graph positive tube rowsRegular buffer smooth bound (site := loc) inside
  have atSample (arg : ℝ × ℝ) (inside : arg ∈ domain) : carried arg ≠ 0 ∧ |signAt arg| = 1 ∧
      ‖uncurry (compactNormal physical) (foot arg)‖ = 1 ∧
      weightedMean (radialDrift param) graph.defining (pos arg) = signAt arg * (Cylinder.warp (pos arg).1 *
        (physicalGeometry (size+1) physical (foot arg).1 (foot arg).2).trace) := by
    have valid := signed_label inside.2
    have short := (gate.1 arg.1 arg.2 valid).trans_lt (by norm_num : (1/2^23 : ℝ) < 1/2^22)
    have packed : pack (pos arg) ∈ Cylinder.levels (region graph) (defining graph) :=
      packed_graph positive tube rowsRegular buffer pres valid short 1
    let target := Cylinder.liftAt (pack (pos arg)) vector
    have member : target ∈ lifted (size+1) graph := ⟨pack (pos arg),packed,vector,vectorUnit,rfl⟩
    obtain ⟨patch,here⟩ := (patches (size+1) large graph).2 target member
    have same : meridianPoint vector (uncurry physical (foot arg)) = target := calc
      _ = Cylinder.location (pos arg).1 (pos arg).2 vector := sample_location positive tube buffer height arg.1 valid vector
      _ = target := by simp only [target,Cylinder.liftAt,pack,Cylinder.axial_appendReal,Cylinder.horizontal_appendReal]
    have good := footInside inside
    obtain ⟨differentiable,rank⟩ := immersion good
    have near : ∀ᶠ loc in 𝓝 (foot arg), interior loc.1 loc.2 := (isOpen_Ioo.prod isOpen_Ioo).mem_nhds good
    have unitNear : ∀ᶠ loc in 𝓝 (foot arg), ‖uncurry physical loc‖ = 1 :=
      near.mono fun loc hl => (regular loc.1 loc.2 hl).2.1
    obtain ⟨_,_,_,pole,gaps⟩ := regular _ _ good
    have oriented := FoldedPrincipalMeridianMean.trace (size := size) (physical := physical) good
      (differentiable.of_le (by simp)) rank unitNear pole gaps (graph_orbits positive tube rowsRegular buffer pres gate)
      (same.symm ▸ here)
    have conversion := OrientedDefiningLift.trace_pairing large packed vectorUnit here oriented.1
    dsimp only at conversion
    rw [unpack_pack,oriented.2,show axial (pack (pos arg)) = (pos arg).1 from Cylinder.axial_appendReal ..] at conversion
    have normNormal : ‖uncurry (compactNormal physical) (foot arg)‖ = 1 := (place.norm_map _).symm.trans oriented.1.1
    have driftEq : radialDrift param (pos arg).1 = Cylinder.drift (size+1) (pos arg).1 :=
      paramEq ▸ FoldedSlabCenterLocation.drift_eq _ large (FoldedSlabCenterLocation.weights positive arg.1).1
    have meanEq : weightedMean (radialDrift param) graph.defining (pos arg) =
        weightedMean (Cylinder.drift (size+1)) graph.defining (pos arg) := by simp only [weightedMean,driftEq]
    exact ⟨conversion.1,conversion.2.1,normNormal,meanEq.trans conversion.2.2⟩
  have signContinuous : ContinuousOn signAt domain := by
    intro arg inside
    have valid := signed_label inside.2
    have short := (gate.1 arg.1 arg.2 valid).trans_lt (by norm_num : (1/2^23 : ℝ) < 1/2^22)
    have timeEq : |(pos arg).1| = stripTime param (Real.exp arg.1) := abs_of_pos (FoldedLevelRayCalculus.clock_pos positive arg.1)
    have inTube : pos arg ∈ graph.tube := (pres.on_ray arg.1 arg.2 valid _ short 1 _ timeEq).1
    have carriedCont : ContinuousAt carried arg := (OrientedDefiningLift.gradient_continuous vector inTube).comp
      (sample_continuous positive pres 1 inside.2)
    have dataAt := atSample arg inside
    have directionCont : ContinuousAt (fun loc => direction (carried loc)) arg :=
      (carriedCont.norm.inv₀ (norm_ne_zero_iff.mpr dataAt.1)).smul carriedCont
    have footCont : ContinuousAt foot arg :=
      (FoldedInteriorAngularChart.beta_smooth_at moving tube rows caps buffer arg.1 arg.2 inside.2).continuousAt.prodMk continuousAt_snd
    have normalCont : ContinuousAt normal arg := place.continuous.continuousAt.comp
      ((FoldedPrincipalMeridianMean.normal_continuous (immersion (footInside inside)).1 dataAt.2.2.1).comp footCont)
    exact (directionCont.inner normalCont).continuousWithinAt
  let origin : ℝ × ℝ := (0,Real.pi/12)
  have start : origin ∈ domain := ⟨trivial,by dsimp [origin]; positivity,by dsimp [origin]; linarith [Real.pi_pos]⟩
  let sign := signAt origin
  have unit : |sign| = 1 := (atSample origin start).2.1
  have connected : IsPreconnected domain := isPreconnected_univ.prod isPreconnected_Ioo
  have constant : EqOn signAt (fun _ => sign) domain := by
    have nonzero : sign ≠ 0 := fun zero => by rw [zero,abs_zero] at unit; exact zero_ne_one unit
    apply connected.eq_of_sq_eq signContinuous continuousOn_const _ (fun _ => nonzero) start rfl
    intro loc inside
    change signAt loc ^ 2 = sign ^ 2
    rw [← sq_abs,(atSample loc inside).2.1,← unit,sq_abs]
  refine ⟨sign,unit,?_⟩
  intro time label inside
  have inDomain : (time,label) ∈ domain := ⟨trivial,inside⟩
  have eqn := (atSample (time,label) inDomain).2.2.2
  rw [show signAt (time,label) = sign from constant inDomain] at eqn
  exact eqn

theorem folded_prescribed_regular_oriented_trace : Cartan.Spec.folded_prescribed_regular_oriented_trace := by
  intro moving dim dimension
  cases dim with
  | zero => omega
  | succ size =>
    intro param tube rows caps sectionMap buffer force time map height solution gate graph pres dir dirUnit
    have positive : 0 < param := div_pos (by norm_num) (sub_pos.mpr (by exact_mod_cast (show 1 < size+1 by omega)))
    obtain ⟨sign,signUnit,law⟩ := meridian_orientation (size := size) (by omega) rfl positive tube caps buffer solution.smoothHeight gate pres
    refine ⟨sign,signUnit,?_⟩
    intro logq label inside
    let beta := sectionBeta sectionMap logq label
    let pos := ray param sectionMap logq label (height logq label) 1
    let physical := physicalAngularGraph param sectionMap height
    have valid := signed_label inside
    have interiorFoot : interior beta label := ⟨(FoldedSquareInverse.sectionBeta_facts buffer logq valid).1,inside⟩
    have atSource := solution.trace beta label interiorFoot dir dirUnit
    change (physicalGeometry (size+1) physical beta label).trace = (1-time) * force (meridianPoint dir (physical beta label)) at atSource
    have locationEq : meridianPoint dir (physical beta label) = Cylinder.location pos.1 pos.2 dir :=
      sample_location positive tube buffer height logq valid dir
    rw [locationEq] at atSource
    change weightedMean (radialDrift param) graph.defining pos =
      (sign * (1-time)) * ((Real.cosh pos.1)⁻¹ * force (Cylinder.location pos.1 pos.2 dir))
    calc
      _ = sign * (Cylinder.warp pos.1 * (physicalGeometry (size+1) physical beta label).trace) := law logq label inside
      _ = _ := by rw [atSource]; unfold Cylinder.warp; ring

end Cartan.Proof
