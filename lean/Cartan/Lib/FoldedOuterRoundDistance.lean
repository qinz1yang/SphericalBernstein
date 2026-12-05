import Cartan.Lib.FoldedGateNormalChart
import Cartan.Lib.PhysicalTubeDefiningFunction
import Cartan.Lib.NormalTubeLocal

noncomputable section

open Set Filter Topology Function Manifold
open scoped Manifold ContDiff InnerProductSpace

namespace Cartan.FoldedOuterRoundDistance

open Round PhysicalTubeDefiningFunction

variable {dim : ℕ} {base : Set (Sphere (dim + 5))} {normal : Vec (dim + 6) → Vec (dim + 6)}

structure Reader (base : Set (Sphere (dim + 5))) (normal : Vec (dim + 6) → Vec (dim + 6)) (width : ℝ) where
  domain : Set (Vec (dim + 6))
  opened : IsOpen domain
  foot : Vec (dim + 6) → Vec (dim + 6)
  distance : Vec (dim + 6) → ℝ
  smoothFoot : ContDiffOn ℝ ∞ foot domain
  smoothDistance : ContDiffOn ℝ ∞ distance domain
  foot_mem : MapsTo foot domain (inSpace base)
  reads : ∀ point ∈ inSpace base, ∀ amount : ℝ, |amount| < width →
    let target := normalPoint point (normal point) amount
    target ∈ domain ∧ foot target = point ∧ distance target = amount
  recovers : ∀ point ∈ domain, ‖point‖ = 1 →
    point = normalPoint (foot point) (normal (foot point)) (distance point)

theorem radial_smooth {point : Vec (dim + 6)} (nonzero : point ≠ 0) :
    ContMDiffAt 𝓘(ℝ, Vec (dim + 6)) (𝓡 (dim + 5)) ∞ radialPoint point := by
  let : Fact (Module.finrank ℝ (Vec (dim + 6)) = dim + 5 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have ambient : ContDiffAt ℝ ∞ (Subtype.val ∘ (@radialPoint dim)) point := by
    apply ((contDiffAt_id.norm ℝ nonzero).inv (norm_ne_zero_iff.mpr nonzero) |>.smul contDiffAt_id).congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds nonzero] with arg nz
    simp only [Function.comp_apply, radialPoint, dite_eq_left nz]; rfl
  apply (ContMDiffAt.iff_comp_isImmersionAt (BoundarylessFullRankImmersion.isImmersionAt_of_injective_mfderiv
    (by simp : (∞ : ℕ∞ω) ≠ 0) (contMDiff_coe_sphere (n := dim + 5) (E := Vec (dim + 6))) _
    (mfderiv_coe_sphere_injective _))).mpr
  exact ⟨IsInducing.subtypeVal.continuousAt_iff.mpr ambient.continuousAt, ambient.contMDiffAt⟩

theorem normal_data (closed : ClosedSurface (dim + 4) base) (field : UnitNormal (dim + 4) (inSpace base) normal)
    {point : Vec (dim + 6)} (inside : point ∈ inSpace base) :
    ‖point‖ = 1 ∧ ‖normal point‖ = 1 ∧ ⟪point, normal point⟫_ℝ = 0 := by
  obtain ⟨patch, valid⟩ := closed.2.2 point inside
  obtain ⟨unit, orth, _⟩ := field.2 point patch valid
  obtain ⟨target, _, rfl⟩ := inside
  exact ⟨mem_sphere_zero_iff_norm.mp target.property, unit, valid.1 ▸ orth⟩

theorem of_coordinates {width : ℝ} (closed : ClosedSurface (dim + 4) base)
    (field : UnitNormal (dim + 4) (inSpace base) normal) (tube : TubeCoordinates base normal width) :
    Nonempty (Reader base normal width) := by
  obtain ⟨opened, foot, distance, footSmooth, distanceSmooth, reads⟩ := tube
  let domain := {point : Vec (dim + 6) | point ≠ 0 ∧ radialPoint point ∈ tubeRegion base normal width}
  have openDomain : IsOpen domain := isOpen_iff_mem_nhds.mpr fun point member =>
    inter_mem (eventually_ne_nhds member.1) ((radial_smooth member.1).continuousAt (opened.mem_nhds member.2))
  have radialUnit (point : Sphere (dim + 5)) : radialPoint point.val = point := by
    simpa only [one_smul] using radialPoint_smul point zero_lt_one
  refine ⟨⟨domain, openDomain, foot ∘ radialPoint, distance ∘ radialPoint, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro point member
    exact (contMDiffAt_iff_contDiffAt.mp ((footSmooth.contMDiffAt (opened.mem_nhds member.2)).comp
      point (radial_smooth member.1))).contDiffWithinAt
  · intro point member
    exact (contMDiffAt_iff_contDiffAt.mp ((distanceSmooth.contMDiffAt (opened.mem_nhds member.2)).comp
      point (radial_smooth member.1))).contDiffWithinAt
  · intro point member
    obtain ⟨original, inside, amount, small, equal⟩ := member.2
    change foot (radialPoint point) ∈ inSpace base
    rwa [(reads original inside amount small _ equal).1]
  · intro point inside amount small
    obtain ⟨up, un, orth⟩ := normal_data closed field inside
    let target : Sphere (dim + 5) := ⟨normalPoint point (normal point) amount,
      mem_sphere_zero_iff_norm.mpr (NormalTube.norm_normalPoint up un orth amount)⟩
    have rt := radialUnit target
    have r := reads point inside amount small target rfl
    change (target.val ≠ 0 ∧ radialPoint target.val ∈ _) ∧
      foot (radialPoint target.val) = point ∧ distance (radialPoint target.val) = amount
    rw [rt]
    exact ⟨⟨ne_zero_of_mem_unit_sphere target, point, inside, amount, small, rfl⟩, r⟩
  · intro point member unit
    let target : Sphere (dim + 5) := ⟨point, mem_sphere_zero_iff_norm.mpr unit⟩
    have rt := radialUnit target
    obtain ⟨original, inside, amount, small, equal⟩ := member.2
    have r := reads original inside amount small (radialPoint point) equal
    change point = normalPoint (foot (radialPoint point)) (normal (foot (radialPoint point))) (distance (radialPoint point))
    rw [r.1, r.2]
    exact (congrArg Subtype.val rt).symm.trans equal

theorem Reader.at_base {width : ℝ} (reader : Reader base normal width) (positive : 0 < width)
    {point : Vec (dim + 6)} (inside : point ∈ inSpace base) :
    point ∈ reader.domain ∧ reader.foot point = point ∧ reader.distance point = 0 := by
  simpa [normalPoint] using reader.reads point inside 0 (by simpa using positive)

theorem Reader.chord {width : ℝ} (reader : Reader base normal width) (closed : ClosedSurface (dim + 4) base)
    (field : UnitNormal (dim + 4) (inSpace base) normal) {point : Vec (dim + 6)}
    (inside : point ∈ reader.domain) (unit : ‖point‖ = 1) : ‖point - reader.foot point‖ ≤ |reader.distance point| := by
  obtain ⟨up, un, orth⟩ := normal_data closed field (reader.foot_mem inside)
  exact (congrArg (fun target => ‖target - reader.foot point‖) (reader.recovers point inside unit)).trans_le
    (NormalTube.dist_normalPoint_le up un orth _)

theorem Reader.graph_iff {width : ℝ} (reader : Reader base normal width) {offset : Vec (dim + 6) → ℝ}
    (short : ∀ point ∈ inSpace base, |offset point| < width) (point : Sphere (dim + 5))
    (inside : point.val ∈ reader.domain) :
    point ∈ Round.graph base normal offset ↔ reader.distance point.val = offset (reader.foot point.val) := by
  constructor
  · rintro ⟨original, member, eqn⟩
    have reads := reader.reads original member _ (short original member)
    rw [← eqn, reads.2.1, reads.2.2]
  · intro eqn
    refine ⟨reader.foot point.val, reader.foot_mem inside, ?_⟩
    change normalPoint (reader.foot point.val) _ (offset (reader.foot point.val)) = point.val
    rw [← eqn]
    exact (reader.recovers _ inside (mem_sphere_zero_iff_norm.mp point.property)).symm

end Cartan.FoldedOuterRoundDistance
