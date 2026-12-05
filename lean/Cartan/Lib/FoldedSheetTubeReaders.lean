import Cartan.Lib.PhysicalTubeDefiningFunction
import Cartan.Lib.RoundNormalSetup
import Cartan.Lib.RoundPatchLocalRetraction
import Cartan.Lib.SphericalPatchMeanPairings

noncomputable section

open Set Filter Topology Manifold Function
open scoped ContDiff Manifold InnerProductSpace

namespace Cartan.FoldedSheetTubeReaders

open Round PhysicalTubeDefiningFunction

variable {dim : ℕ} {base : Set (Sphere (dim + 5))} {normal : Vec (dim + 6) → Vec (dim + 6)}
  {width : ℝ} {height : Vec (dim + 6) → ℝ}

abbrev ray (normal : Vec (dim + 6) → Vec (dim + 6)) (point : Vec (dim + 6)) := normalPoint point (normal point)

structure Readers (base : Set (Sphere (dim + 5))) (normal : Vec (dim + 6) → Vec (dim + 6))
    (width : ℝ) (height : Vec (dim + 6) → ℝ) where
  foot : Vec (dim + 6) → Vec (dim + 6)
  level : Vec (dim + 6) → ℝ
  smooth : ∀ point ∈ inSpace base, ∀ angle, |angle| < width →
    ContDiffAt ℝ ∞ foot (ray normal point angle) ∧ ContDiffAt ℝ ∞ level (ray normal point angle)
  read : ∀ point ∈ inSpace base, ∀ angle, |angle| < width → ∀ scale : ℝ, 0 < scale →
    foot (scale • ray normal point angle) = point ∧ level (scale • ray normal point angle) = angle - height point

private theorem radial_smooth {point : Vec (dim+6)} (nz : point ≠ 0) :
    ContMDiffAt 𝓘(ℝ, Vec (dim+6)) (𝓡 (dim+5)) ∞ radialPoint point := by
  let : Fact (Module.finrank ℝ (Vec (dim+6)) = dim+5+1) := ⟨finrank_euclideanSpace_fin⟩
  have ambient : ContDiffAt ℝ ∞ (Subtype.val ∘ (@radialPoint dim)) point := by
    apply ((contDiffAt_id.norm ℝ nz).inv (norm_ne_zero_iff.mpr nz) |>.smul contDiffAt_id).congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds nz] with arg nonzero
    simp only [comp_apply, radialPoint, dite_eq_left nonzero]; rfl
  apply (ContMDiffAt.iff_comp_isImmersionAt (BoundarylessFullRankImmersion.isImmersionAt_of_injective_mfderiv
    (by simp : (∞ : ℕ∞ω) ≠ 0) (contMDiff_coe_sphere (n := dim+5) (E := Vec (dim+6))) _
    (mfderiv_coe_sphere_injective _))).mpr
  exact ⟨IsInducing.subtypeVal.continuousAt_iff.mpr ambient.continuousAt, ambient.contMDiffAt⟩

theorem exists_readers (closed : ClosedSurface (dim+4) base) (unit : UnitNormal (dim+4) (inSpace base) normal)
    (tube : TubeCoordinates base normal width) (smoothHeight : ContDiff ℝ ∞ height) :
    Nonempty (Readers base normal width height) := by
  obtain ⟨opened, foot, distance, smoothFoot, smoothDistance, recover⟩ := tube
  let readFoot := foot ∘ (@radialPoint dim)
  let level := fun target => distance (radialPoint target) - height (readFoot target)
  have unitRay (point) (member : point ∈ inSpace base) (angle : ℝ) : ‖ray normal point angle‖ = 1 := by
    obtain ⟨length,perp⟩ := RoundVar.unitNormal_at closed.2.2 unit member
    exact NormalTube.norm_normalPoint (RoundVar.norm_of_mem_inSpace member) length perp angle
  let target (point) (member : point ∈ inSpace base) (angle : ℝ) : Sphere (dim+5) :=
    ⟨ray normal point angle, mem_sphere_zero_iff_norm.mpr (unitRay point member angle)⟩
  have radial (point) (member : point ∈ inSpace base) (angle : ℝ) {scale : ℝ} (pos : 0 < scale) :
      radialPoint (scale • ray normal point angle) = target point member angle :=
    radialPoint_smul (target point member angle) pos
  refine ⟨⟨readFoot, level, ?_, ?_⟩⟩
  · intro point member angle small
    have atTarget : radialPoint (ray normal point angle) = target point member angle := by
      simpa only [one_smul] using radial point member angle zero_lt_one
    have inside : radialPoint (ray normal point angle) ∈ tubeRegion base normal width :=
      atTarget.symm ▸ (show target point member angle ∈ _ from ⟨point, member, angle, small, rfl⟩)
    have nz := norm_ne_zero_iff.mp ((unitRay point member angle).trans_ne one_ne_zero)
    have sphereReg := radial_smooth nz
    have footReg : ContDiffAt ℝ ∞ readFoot (ray normal point angle) :=
      contMDiffAt_iff_contDiffAt.mp ((smoothFoot.contMDiffAt (opened.mem_nhds inside)).comp _ sphereReg)
    have distReg : ContDiffAt ℝ ∞ (distance ∘ radialPoint) (ray normal point angle) :=
      contMDiffAt_iff_contDiffAt.mp ((smoothDistance.contMDiffAt (opened.mem_nhds inside)).comp _ sphereReg)
    exact ⟨footReg,distReg.sub (smoothHeight.contDiffAt.comp _ footReg)⟩
  · intro point member angle small scale pos
    obtain ⟨footEq,angleEq⟩ := recover point member angle small (target point member angle) rfl
    simp only [readFoot,level,comp_apply,radial point member angle pos,footEq,angleEq, and_self]

namespace Readers

variable (reader : Readers base normal width height)

def oriented (target : Vec (dim+6)) := direction (gradient reader.level target)

theorem identities {point : Vec (dim+6)} (member : point ∈ inSpace base) {angle : ℝ} (small : |angle| < width) :
    reader.foot (ray normal point angle) = point ∧ reader.level (ray normal point angle) = angle - height point := by
  simpa only [one_smul] using reader.read point member angle small 1 zero_lt_one

theorem gradient_pair {point : Vec (dim+6)} (member : point ∈ inSpace base) {angle : ℝ} (small : |angle| < width) :
    ⟪gradient reader.level (ray normal point angle), normalDirection point (normal point) angle⟫_ℝ = 1 ∧
    ⟪gradient reader.level (ray normal point angle), ray normal point angle⟫_ℝ = 0 := by
  have diff := ((reader.smooth point member angle small).2.differentiableAt (by simp)).hasFDerivAt
  constructor <;> rw [inner_gradient_left]
  · have path : HasDerivAt (ray normal point) (normalDirection point (normal point) angle) angle :=
      ((Real.hasDerivAt_cos angle).smul_const _).add ((Real.hasDerivAt_sin angle).smul_const _)
    apply (diff.comp_hasDerivAt angle path).unique
    apply ((hasDerivAt_id angle).sub_const (height point)).congr_of_eventuallyEq
    filter_upwards [continuous_abs.continuousAt.eventually_lt continuousAt_const small] with arg bound
    exact (reader.identities member bound).2
  · let target := ray normal point angle
    have path : HasDerivAt (fun scale : ℝ => scale • target) target 1 := by
      have rate := (hasDerivAt_id (1:ℝ)).smul_const target
      rw [one_smul] at rate
      exact rate
    have diffAt : DifferentiableAt ℝ reader.level ((1:ℝ) • target) := by simpa only [one_smul] using diff.differentiableAt
    have compDeriv := diffAt.hasFDerivAt.comp_hasDerivAt 1 path
    rw [one_smul] at compDeriv
    apply compDeriv.unique
    apply (hasDerivAt_const 1 (angle - height point)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds zero_lt_one] with scale pos using (reader.read point member angle small scale pos).2

theorem normal_data {point : Vec (dim+6)} (member : point ∈ inSpace base) {angle : ℝ} (small : |angle| < width) :
    let target := ray normal point angle
    ContDiffAt ℝ ∞ reader.oriented target ∧ ‖reader.oriented target‖ = 1 ∧
      ⟪target,reader.oriented target⟫_ℝ = 0 ∧ 0 < ⟪reader.oriented target, normalDirection point (normal point) angle⟫_ℝ := by
  intro target
  obtain ⟨pair,radial⟩ := reader.gradient_pair member small
  have nz : gradient reader.level target ≠ 0 := by
    intro zero
    change ⟪gradient reader.level target,_⟫_ℝ = 1 at pair
    simp [zero] at pair
  have gradReg : ContDiffAt ℝ ∞ (gradient reader.level) target :=
    (InnerProductSpace.toDual ℝ (Vec (dim+6))).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp _
      ((reader.smooth point member angle small).2.fderiv_right (m := ∞) (by simp))
  refine ⟨((gradReg.norm ℝ nz).inv (norm_ne_zero_iff.mpr nz)).smul gradReg,norm_smul_inv_norm (𝕜 := ℝ) nz,?_,?_⟩
  · rw [real_inner_comm, oriented, direction, real_inner_smul_left, radial, mul_zero]
  · rw [oriented, direction, real_inner_smul_left, pair, mul_one]
    exact inv_pos.mpr (norm_pos_iff.mpr nz)

theorem unit_normal (short : ∀ point ∈ inSpace base, |height point| < width) :
    UnitNormal (dim+4) (inSpace (graph base normal height)) reader.oriented := by
  have decompose {target} (inside : target ∈ inSpace (graph base normal height)) :
      ∃ point ∈ inSpace base, ray normal point (height point) = target := by
    obtain ⟨spherePoint, belongs, rfl⟩ := inside
    exact belongs
  have zero {target} (inside : target ∈ inSpace (graph base normal height)) : reader.level target = 0 := by
    obtain ⟨point,member,rfl⟩ := decompose inside
    simpa only [sub_self] using (reader.identities member (short point member)).2
  constructor <;> intro target patch here
  · obtain ⟨point,member,rfl⟩ := decompose (SphericalPatchMeanPairings.at_mem here)
    exact (here.1.symm ▸ (reader.normal_data member (short point member)).1).comp patch.base here.smoothAt
  · obtain ⟨point,member,eqn⟩ := decompose (SphericalPatchMeanPairings.at_mem here)
    have facts := reader.normal_data member (short point member)
    have reg := (reader.smooth point member _ (short point member)).2
    dsimp only at facts
    rw [eqn] at reg facts
    refine ⟨facts.2.1,here.1 ▸ facts.2.2.1,?_⟩
    intro index
    have germ : reader.level ∘ patch.chart =ᶠ[𝓝 patch.base] (fun _ => (0 : ℝ)) := here.locally_mem.mono fun _ hit => zero hit
    have eqDeriv := germ.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp _ (here.1.symm ▸ reg.differentiableAt (by simp)) (here.smoothAt.differentiableAt (by simp))] at eqDeriv
    simp only [fderiv_fun_const] at eqDeriv
    rw [real_inner_comm, oriented, direction, real_inner_smul_left, inner_gradient_left]
    have vanishes := DFunLike.congr_fun eqDeriv (axis index)
    rw [show fderiv ℝ reader.level target (first patch.chart patch.base index) = 0 from here.1 ▸ vanishes,mul_zero]

end Readers
end Cartan.FoldedSheetTubeReaders
