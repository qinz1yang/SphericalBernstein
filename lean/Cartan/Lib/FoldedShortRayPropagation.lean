import Cartan.Lib.FoldedMeridianLevelConormal
import Cartan.Lib.RoundGraphRayResidual
import Cartan.Lib.EquatorMeridianNormalCalculus

noncomputable section

open Set Filter Topology Function InnerProductSpace
open scoped ContDiff InnerProductSpace

namespace Cartan.FoldedShortRayPropagation

open Folded Round SharpContinuation FoldedCenterPreparation FoldedShortAngularCover FoldedGateNormalChart
open FoldedGateChamberOrientation FoldedMeridianLevelConormal RoundGraphRayResidual NormalTube

set_option maxHeartbeats 1000000

variable {size : ℕ} {moving : MovingData} {rows : BandRows}
local notation "dim" => size+1
local notation "sectionMap" => roundSection moving rows
local notation "param" => parameter (size+1)
local notation "phys" => physicalAngularGraph param sectionMap
local notation "lifted" => place size

theorem exists_foot {base : Set (Sphere (dim+5))} {normal : Vec (dim+6) → Vec (dim+6)} {offset : Vec (dim+6) → ℝ}
    {angle : Field ℝ} (positive : 0 < param) (tube : BufferedTube moving param) (regular : ∀ band, ContDiff ℝ ∞ (rows band))
    (buffer : SectionBuffer sectionMap) (pres : Presentation dim sectionMap (graph base normal offset) angle)
    {site : ℝ × ℝ} (inside : site ∈ chamber) : ∃ foot ∈ inSpace base,
      normalPoint foot (normal foot) (offset foot) = lifted (uncurry (phys angle) site) := by
  have cover := contains positive tube regular buffer pres site inside (baseAxis size) (baseAxis_unit size) 1
  rw [FoldedOrbitSymmetries.act_identity] at cover
  obtain ⟨sp,⟨foot,mem,placed⟩,eqn⟩ := cover
  exact ⟨foot,mem,placed.trans eqn⟩

theorem propagate {base : Set (Sphere (dim+5))} {normal : Vec (dim+6) → Vec (dim+6)} {offset : Vec (dim+6) → ℝ}
    {angle : Field ℝ} (positive : 0 < param) (tube : BufferedTube moving param) (regular : ∀ band, ContDiff ℝ ∞ (rows band))
    (buffer : SectionBuffer sectionMap) (pres : Presentation dim sectionMap (graph base normal offset) angle)
    {width : ℝ} (coord : Readout base normal width) (smooth : ContDiff ℝ ∞ offset)
    (short : ∀ point ∈ inSpace base, |offset point| < width)
    {start : ℝ × ℝ} (inside : start ∈ chamber) {velocity : Vec (dim+6)}
    (oriented : 0 < inner ℝ (lifted (uncurry (compactNormal (phys angle)) start)) velocity)
    (crosses : 0 < inner ℝ (gradient (coord.residual offset) (lifted (uncurry (phys angle) start))) velocity) :
    ∀ site ∈ chamber, ∀ foot ∈ inSpace base, normalPoint foot (normal foot) (offset foot) = lifted (uncurry (phys angle) site) →
      0 < inner ℝ (lifted (uncurry (compactNormal (phys angle)) site)) (normalDirection foot (normal foot) (offset foot)) := by
  let point := lifted ∘ uncurry (phys angle)
  let orient := lifted ∘ uncurry (compactNormal (phys angle))
  let level := coord.residual offset
  let score := fun site => inner ℝ (gradient level (point site)) (orient site)
  have data (site : ℝ × ℝ) (hit : site ∈ chamber) : ContinuousAt score site ∧ score site ≠ 0 ∧
      score site • orient site = gradient level (point site) := by
    obtain ⟨foot,mem,atFoot⟩ := exists_foot positive tube regular buffer pres hit
    change normalPoint foot (normal foot) (offset foot) = point site at atFoot
    have hs : ContDiffAt ℝ 4 level (point site) := atFoot ▸ coord.residual_smooth mem (short foot mem) smooth
    have radial : inner ℝ (gradient level (point site)) (point site) = 0 := atFoot ▸ coord.gradient_radial mem (short foot mem) smooth
    obtain ⟨regularSite,unit,scalar,eqn⟩ := presentation_multiple positive tube regular buffer pres (level := level) (fun _ hit => coord.graph_zero short hit)
      site hit (hs.differentiableAt (by decide)) radial
    change scalar • orient site = gradient level (point site) at eqn
    have length : ‖orient site‖ = 1 := ((place size).norm_map _).trans unit
    have scalarEq : score site = scalar := by
      change inner ℝ (gradient level (point site)) (orient site) = scalar
      rw [← eqn,real_inner_smul_left,real_inner_self_eq_norm_sq,length,one_pow,mul_one]
    have pc : ContinuousAt point site := (place size).continuous.continuousAt.comp regularSite.continuousAt
    have nc : ContinuousAt orient site := (place size).continuous.continuousAt.comp (FoldedPrincipalMeridianMean.normal_continuous regularSite unit)
    have gc : ContinuousAt (gradient level) (point site) :=
      (toDual ℝ (Vec (dim+6))).symm.toContinuousLinearEquiv.continuous.continuousAt.comp (hs.continuousAt_fderiv (by norm_num))
    refine ⟨(gc.comp pc).inner nc,?_,scalarEq.symm ▸ eqn⟩
    intro zero
    have ray := coord.gradient_ray mem (short foot mem) smooth
    change inner ℝ (gradient level _) _ = 1 at ray
    rw [atFoot,← eqn,← scalarEq,zero,zero_smul,inner_zero_left] at ray
    exact zero_ne_one ray
  have startPos : 0 < score start := by
    change 0 < inner ℝ (gradient level (point start)) velocity at crosses
    rw [← (data start inside).2.2,real_inner_smul_left] at crosses
    exact (mul_pos_iff_of_pos_right oriented).mp crosses
  have cont : ContinuousOn score chamber := fun site hit => (data site hit).1.continuousWithinAt
  intro site hit foot mem placed
  have scorePos : 0 < score site := by
    by_contra! nonpos
    obtain ⟨other,ho,zero⟩ := (isPreconnected_Ioo.prod isPreconnected_Ioo).intermediate_value hit inside cont
      (show (0:ℝ) ∈ Icc (score site) (score start) from ⟨nonpos,startPos.le⟩)
    exact (data other ho).2.1 zero
  have ray := coord.gradient_ray mem (short foot mem) smooth
  change inner ℝ (gradient level _) _ = 1 at ray
  change normalPoint foot (normal foot) (offset foot) = point site at placed
  rw [placed,← (data site hit).2.2,real_inner_smul_left] at ray
  exact (mul_pos_iff_of_pos_left scorePos).mp (ray.symm ▸ zero_lt_one)

theorem transport {base : Set (Sphere (dim+5))} {normal : Vec (dim+6) → Vec (dim+6)} {offset : Vec (dim+6) → ℝ}
    {angle : Field ℝ} (positive : 0 < param) (tube : BufferedTube moving param) (regular : ∀ band, ContDiff ℝ ∞ (rows band))
    (buffer : SectionBuffer sectionMap) (pres : Presentation dim sectionMap (graph base normal offset) angle)
    (signed : SignedHypersurface dim base normal) {width : ℝ} (coordinates : TubeData base normal width)
    (short : ∀ point ∈ inSpace base, |offset point| < width)
    (canonical : ∀ site ∈ chamber, ∀ foot ∈ inSpace base, normalPoint foot (normal foot) (offset foot) = lifted (uncurry (phys angle) site) →
      0 < inner ℝ (lifted (uncurry (compactNormal (phys angle)) site)) (normalDirection foot (normal foot) (offset foot))) :
    PositiveRays dim sectionMap angle base normal offset := by
  intro beta label inside vector unit foot mem placed
  let site := (beta,label)
  let mer := phys angle beta label
  obtain ⟨motion,effect⟩ := Polar.exists_axial_orthogonal vector (baseAxis size) (unit.trans (baseAxis_unit size).symm)
  let transform := EquatorMeridianNormalCalculus.actionEquiv 1 motion
  have move (mer : Vec 4) : transform (meridianPoint vector mer) = lifted mer := by
    change act 1 motion (meridianPoint vector mer) = meridianPoint (baseAxis size) mer
    rw [FoldedOrbitSymmetries.act_meridian,effect,FoldedOrbitSymmetries.act_identity]
  have footMem : transform foot ∈ inSpace base := by
    have symm : act 1 motion '' inSpace base = inSpace base := signed.invariantImage 1 motion
    exact symm ▸ mem_image_of_mem (act 1 motion) mem
  have normEq : normal (transform foot) = transform (normal foot) := signed.rotated 1 motion foot mem
  have movedPoint : normalPoint (transform foot) (normal (transform foot)) (offset foot) = lifted mer := by
    calc
      _ = transform (normalPoint foot (normal foot) (offset foot)) := by simp only [normalPoint,normEq,map_add,map_smul]
      _ = transform (meridianPoint vector mer) := congrArg transform placed
      _ = lifted mer := move mer
  obtain ⟨other,otherMem,otherEq⟩ := exists_foot positive tube regular buffer pres (site := site) inside
  dsimp only [site,uncurry] at otherEq
  obtain ⟨feet,amount⟩ := coordinates.uniq (transform foot) footMem other otherMem _ _ (short foot mem) (short other otherMem)
    (movedPoint.trans otherEq.symm)
  have rayEq : transform (normalDirection foot (normal foot) (offset foot)) = normalDirection other (normal other) (offset other) := by
    rw [normalDirection,map_add,map_smul,map_smul,← normEq,feet,amount]; rfl
  rw [← transform.inner_map_map,move,rayEq]
  exact canonical site inside other otherMem (by simpa only [site,uncurry] using otherEq)

end Cartan.FoldedShortRayPropagation
