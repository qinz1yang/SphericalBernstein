import Cartan.Lib.FoldedOuterCompactRay
import Cartan.Lib.PhysicalGraphPlacement
import Cartan.Lib.FoldedOrbitSymmetries

noncomputable section

open Set Filter Function Topology
open scoped ContDiff

namespace Cartan.FoldedOuterCompactIncidence

set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

open Folded SharpContinuation FoldedCenterPreparation FoldedOuterCompactRay FoldedOuterMeridian
open FoldedLogOrbitPatches FoldedLogMeridianModel FoldedLogMeridianWeights

variable {moving : MovingData} {rows : BandRows} {dim : ℕ}
variable {base : Set (Sphere (dim+5))} {height : Field ℝ}

theorem representative {sample : Vec 4} {axis : Vec dim} (unitAxis : ‖axis‖ = 1)
    {surface : Set (Sphere (dim+5))} (inv : invariant surface) :
    (meridianOrbit dim sample ∩ surface).Nonempty ↔ meridianPoint axis sample ∈ Round.inSpace surface := by
  have move {x : Vec (dim+6)} (hx : x ∈ Round.inSpace surface) (rot : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
      (orth : Matrix.orthogonalGroup (Fin dim) ℝ) : act rot orth x ∈ Round.inSpace surface :=
    (inv rot orth).subset ⟨x,hx,rfl⟩
  constructor
  · rintro ⟨point,⟨other,uo,rot,eqn⟩,mem⟩
    obtain ⟨orth,same⟩ := Polar.exists_axial_orthogonal other axis (uo.trans unitAxis.symm)
    have placed : act rot 1 (meridianPoint other sample) ∈ Round.inSpace surface := eqn ▸ ⟨point,mem,rfl⟩
    have back := move placed rot⁻¹ 1
    rw [Polar.act_act,inv_mul_cancel,one_mul,FoldedOrbitSymmetries.act_identity] at back
    have aligned := move back 1 orth
    rw [FoldedOrbitSymmetries.act_meridian,same,FoldedOrbitSymmetries.act_identity] at aligned
    exact aligned
  · rintro ⟨point,hp,eqn⟩
    exact ⟨point,⟨axis,unitAxis,1,by rw [FoldedOrbitSymmetries.act_identity]; exact eqn⟩,hp⟩

private theorem mer_axial_zero (param label amount : ℝ) : mer moving rows param ((0,label),amount) 2 = 0 := by
  change FoldedAxialRadiusDerivatives.compactAxis 0 /
    FoldedPhysicalParallelCoordinates.denominator param (FoldedAxialRadiusDerivatives.compactAxis 0) = 0
  simp [FoldedAxialRadiusDerivatives.compactAxis]

attribute [local irreducible] mer model

theorem old_root (positive : 0 < parameter dim) (tube : BufferedTube moving (parameter dim))
    (cap : SmoothCapRows (fittedRows moving (parameter dim)) rows) (buffer : SectionBuffer (roundSection moving rows))
    (present : FoldedShortAngularCover.Presentation dim (roundSection moving rows) base height)
    {extHeight : Site → ℝ} (cont : Continuous extHeight)
    (reads : ∀ time label, label ∈ labels → extHeight (Real.exp time,label) = height time label)
    (small : ∀ rad ≥ (0:ℝ), ∀ label ∈ labels, |extHeight (rad,label)| ≤ 1/2^23)
    {rad label amount : ℝ} (hr : 0 ≤ rad) (hl : label ∈ labels) (ha : |amount| ≤ width)
    {point : Sphere (dim+5)} (onRay : point ∈ meridianOrbit dim (mer moving rows (parameter dim) ((rad,label),amount)))
    (onBase : point ∈ base) : amount = extHeight (rad,label) := by
  let param := parameter dim
  let top := rad+1
  have topPos : 0 < top := by dsimp [top]; linarith
  let slab := Icc (0:ℝ) top ×ˢ labels
  let field : Field (Vec 4) := fun r l => mer moving rows param ((r,l),extHeight (r,l))
  have fieldCont : ContinuousOn (uncurry field) slab := by
    intro site hs
    have reg := (mer_smooth positive tube cap buffer (point := (site,extHeight site)) hs.2).continuousAt
    exact (reg.comp (f := fun x : Site => (x,extHeight x)) (continuousAt_id.prodMk cont.continuousAt)).continuousWithinAt
  have closed := (compact_orbits dim (field := field) (sites := slab) (isCompact_Icc.prod isCompact_Icc)
    fieldCont (fun site hs => mer_unit positive tube cap buffer hs.1.1 hs.2 _)).isClosed
  let hood := readAxis (dim := dim) ⁻¹' Iio (FoldedLogMeridianWeights.axis param (Real.log top))
  have opened : IsOpen hood := isOpen_Iio.preimage (read_continuous dim)
  have near : point ∈ hood := by
    change readAxis point < FoldedLogMeridianWeights.axis param (Real.log top)
    rcases hr.eq_or_lt with eqz | pos
    · subst rad
      obtain ⟨ax,unit,rot,place⟩ := onRay
      change point.val = PhysicalFoldedBlockTests.placed rot ax _ at place
      rw [readAxis,place,PhysicalFoldedBlockTests.placed_blocks]
      simp only [mer_axial_zero,zero_smul,norm_zero]
      exact axis_pos positive (Real.log top)
    · have inModel : point ∈ meridianOrbit dim (uncurry (model param (roundSection moving rows) (fun _ _ => amount)) (Real.log rad,label)) := by
        change point ∈ meridianOrbit dim (model param _ _ _ _)
        rw [← mer_model positive tube buffer (fun _ _ => amount) _ hl, Real.exp_log pos]
        exact onRay
      rw [read_orbit positive _ _ inModel]
      exact axis_strictMono positive (Real.log_lt_log pos (by dsimp [top]; linarith))
  have localized : hood ∩ orbits dim (model param (roundSection moving rows) height) signedStrip ⊆ orbits dim field slab := by
    rintro other ⟨inHood,site,valid,hit⟩
    change readAxis other < FoldedLogMeridianWeights.axis param (Real.log top) at inHood
    rw [read_orbit positive _ _ hit] at inHood
    have bound := Real.exp_lt_exp.mpr ((axis_strictMono positive).lt_iff_lt.mp inHood)
    rw [Real.exp_log topPos] at bound
    refine ⟨(Real.exp site.1,site.2),⟨⟨(Real.exp_pos _).le,bound.le⟩,valid.2⟩,?_⟩
    change other ∈ meridianOrbit dim (mer moving rows param ((Real.exp site.1,site.2), extHeight (Real.exp site.1,site.2)))
    rw [reads _ _ valid.2,mer_model positive tube buffer height _ valid.2]
    exact hit
  rw [← present.image, graph_closure positive tube buffer] at onBase
  obtain ⟨site,hs,hit⟩ := closure_minimal localized closed (opened.inter_closure ⟨near,onBase⟩)
  have same := orbit_unique positive buffer (left := ((rad,label),amount)) (right := (site,extHeight site)) hr hs.1.1 hl hs.2 ha
    ((small site.1 hs.1.1 site.2 hs.2).trans (by norm_num [width])) onRay hit
  exact (congrArg Prod.snd same).trans (congrArg extHeight (congrArg Prod.fst same).symm)

theorem base_center (positive : 0 < parameter dim) (tube : BufferedTube moving (parameter dim))
    (cap : SmoothCapRows (fittedRows moving (parameter dim)) rows) (buffer : SectionBuffer (roundSection moving rows))
    (present : FoldedShortAngularCover.Presentation dim (roundSection moving rows) base height)
    {extHeight : Site → ℝ} (cont : Continuous extHeight)
    (reads : ∀ time label, label ∈ labels → extHeight (Real.exp time,label) = height time label)
    {axis : Vec dim} (unitAxis : ‖axis‖ = 1) {rad label : ℝ} (hr : 0 ≤ rad) (hl : label ∈ labels) :
    meridianPoint axis (mer moving rows (parameter dim) ((rad,label),extHeight (rad,label))) ∈ Round.inSpace base := by
  let place := PhysicalGraphPlacement.meridian axis unitAxis
  let curve := fun r : ℝ => place (mer moving rows (parameter dim) ((r,label),extHeight (r,label)))
  have lifted : Continuous (fun r : ℝ => ((r,label),extHeight (r,label))) :=
    (continuous_id.prodMk continuous_const).prodMk (cont.comp (continuous_id.prodMk continuous_const))
  have curveCont : Continuous curve := continuous_iff_continuousAt.mpr fun r =>
    place.continuous.continuousAt.comp (f := fun t : ℝ => mer moving rows (parameter dim) ((t,label),extHeight (t,label)))
      ((mer_smooth positive tube cap buffer (point := ((r,label),extHeight (r,label))) hl).continuousAt.comp
        (f := fun t : ℝ => ((t,label),extHeight (t,label))) lifted.continuousAt)
  have closedBase : IsClosed (Round.inSpace base) := by
    apply (Metric.isClosed_sphere (x := (0 : Vec (dim+6))) (ε := 1)).isClosedEmbedding_subtypeVal.isClosedMap _
    rw [← present.image]; exact isClosed_closure
  apply closure_minimal (s := Ioi (0:ℝ)) (t := curve ⁻¹' Round.inSpace base) _ (closedBase.preimage curveCont) (by rwa [closure_Ioi])
  intro r positiveR
  let time := Real.log r
  have expEq : Real.exp time = r := Real.exp_log positiveR
  let m := model (parameter dim) (roundSection moving rows) height time label
  have unitM : ‖m‖ = 1 := model_unit positive tube (fun band => (cap band).1) buffer height (time,label) ⟨trivial,hl⟩
  let point : Sphere (dim+5) := ⟨place m, mem_sphere_zero_iff_norm.mpr ((place.norm_map m).trans unitM)⟩
  have pointMem : point ∈ base := by
    rw [← present.image,graph_closure positive tube buffer]
    exact subset_closure ⟨(time,label),⟨trivial,hl⟩,axis,unitAxis,1,(FoldedOrbitSymmetries.act_identity _).symm⟩
  refine ⟨point,pointMem,?_⟩
  change place m = place (mer moving rows (parameter dim) ((r,label),extHeight (r,label)))
  rw [← expEq,reads time label hl,mer_model positive tube buffer height time hl]

end Cartan.FoldedOuterCompactIncidence
