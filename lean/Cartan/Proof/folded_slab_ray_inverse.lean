import Cartan.Spec.folded_slab_ray_inverse
import Cartan.Lib.FoldedSlabOrbitRecovery
import Cartan.Lib.CoreSlabMeridianRates
import Cartan.Lib.FoldedLogMeridianWeights
import Cartan.Lib.SpherePointwiseChordRank
import Cartan.Lib.NormalTubeInverse

noncomputable section

open Set Function Filter Topology
open scoped ContDiff

namespace Cartan.Proof

open Folded FoldedCenterPreparation FoldedSlabRayCoordinates FoldedSlabOrbitRecovery FoldedCoreSlab

private theorem slab_open : IsOpen domain :=
  ((isOpen_Ioo.preimage (Real.continuous_exp.comp continuous_fst)).inter
    (isOpen_ne_fun continuous_snd continuous_const)).prod isOpen_Ioo

private theorem fiber_open : IsOpen fiberDomain :=
  (isOpen_ne_fun continuous_fst continuous_const).inter (isOpen_Ioo.preimage continuous_snd)

private theorem clock_value {param : ℝ} {sectionMap : Field (Vec 4)}
    {forward : Source → AngularCylinder.Point 6} (rays : RayValues param sectionMap forward)
    {point : Source} (member : point ∈ domain) : (forward point).1 = timeAt param point.1.1 := by
  obtain ⟨label, valid, rotation, sourceEq, unit, value⟩ := presented_value rays member.1.1
    (pair := (point.1.2,point.2)) ⟨member.1.2,member.2⟩
  exact congrArg Prod.fst value

private theorem clock_injective {param : ℝ} (positive : 0 < param) : Injective (timeAt param) := by
  intro first second equal
  have eq := congrArg Real.sinh equal
  simp only [timeAt,AngularCylinder.stripTime,positive.ne',↓reduceIte,Real.sinh_arsinh] at eq
  exact Real.exp_injective ((div_left_inj' (Real.sqrt_pos.mpr positive).ne').mp eq)

private theorem slab_injective {moving : MovingData} {param : ℝ} (positive : 0 < param)
    (tube : BufferedTube moving param) {rows : BandRows} (cap : SmoothCapRows (fittedRows moving param) rows)
    (buffer : SectionBuffer (roundSection moving rows)) {forward : Source → AngularCylinder.Point 6}
    (rays : RayValues param (roundSection moving rows) forward) : InjOn forward domain := by
  rintro ⟨⟨time,mat⟩,offset⟩ member ⟨⟨other,vec⟩,height⟩ inside equal
  have clockEq : time = other := clock_injective positive ((clock_value rays member).symm.trans
    ((congrArg Prod.fst equal).trans (clock_value rays inside)))
  subst other
  obtain ⟨bound, control⟩ := fiber_estimate tube cap buffer rays member.1.1
    (anchor := (mat,offset)) ⟨member.1.2,member.2⟩
  have distance := control (vec,height) ⟨inside.1.2,inside.2⟩
  have sameImage : spatial forward time (mat,offset) = spatial forward time (vec,height) := congrArg Prod.snd equal
  rw [sameImage,dist_self,mul_zero] at distance
  exact congrArg (atTime time) (dist_le_zero.mp distance)

private theorem slab_rank {moving : MovingData} {param : ℝ} (positive : 0 < param)
    (tube : BufferedTube moving param) {rows : BandRows} (cap : SmoothCapRows (fittedRows moving param) rows)
    (buffer : SectionBuffer (roundSection moving rows)) {forward : Source → AngularCylinder.Point 6}
    (rays : RayValues param (roundSection moving rows) forward) (smooth : ContDiffOn ℝ ∞ forward domain) :
    ∀ point ∈ domain, Injective (fderiv ℝ forward point) := by
  rintro ⟨⟨time,mat⟩,offset⟩ member
  let point : Source := ((time,mat),offset)
  let fiber : Fiber := (mat,offset)
  have near := slab_open.mem_nhds member
  have derivative := ((smooth.contDiffAt near).differentiableAt (by simp)).hasFDerivAt
  have timeGerm : (fun other : Source => (forward other).1) =ᶠ[𝓝 point]
      (fun other => timeAt param other.1.1) := by
    filter_upwards [near] with other hp using clock_value rays hp
  have coord := (hasFDerivAt_fst (𝕜 := ℝ) (p := point.1)).comp point (hasFDerivAt_fst (𝕜 := ℝ) (p := point))
  have timeDerivative := (CoreSlabMeridianRates.time_derivative positive time).hasFDerivAt.comp point coord
  have timeLinear := derivative.fst.fderiv.symm.trans (timeGerm.fderiv_eq.trans timeDerivative.fderiv)
  have inclusion := ((hasFDerivAt_const (𝕜 := ℝ) time fiber).prodMk (hasFDerivAt_fst (𝕜 := ℝ) (p := fiber))).prodMk
    (hasFDerivAt_snd (𝕜 := ℝ) (p := fiber))
  have fiberDerivative := derivative.snd.comp fiber inclusion
  change HasFDerivAt (spatial forward time) _ fiber at fiberDerivative
  have fiberInside : fiber ∈ fiberDomain := ⟨member.1.2,member.2⟩
  obtain ⟨bound,control⟩ := fiber_estimate tube cap buffer rays member.1.1 fiberInside
  have compare : ∀ᶠ other in 𝓝 fiber, dist (id other) (id fiber) ≤
      bound * dist (spatial forward time other) (spatial forward time fiber) := by
    filter_upwards [fiber_open.mem_nhds fiberInside] with other inside
    simpa only [id_eq,dist_comm other fiber,dist_comm (spatial forward time other) (spatial forward time fiber)]
      using control other inside
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨⟨clock,matrixVelocity⟩,heightVelocity⟩ vanish
  have timeZero := congrArg (fun linear : Source →L[ℝ] ℝ => linear ((clock,matrixVelocity),heightVelocity)) timeLinear
  change (fderiv ℝ forward point ((clock,matrixVelocity),heightVelocity)).1 = clock * (timeRate param time)⁻¹ at timeZero
  rw [vanish] at timeZero
  have clockZero : clock = 0 := (mul_eq_zero.mp timeZero.symm).resolve_right
    (inv_ne_zero (FoldedLogMeridianWeights.rate_pos positive time).ne')
  subst clock
  have rankBound := SpherePointwiseChordRank.differential_bound (first := id) (second := spatial forward time)
    differentiableAt_id fiberDerivative.differentiableAt compare (matrixVelocity,heightVelocity)
  rw [fderiv_id,fiberDerivative.fderiv] at rankBound
  change ‖(matrixVelocity,heightVelocity)‖ ≤ bound * ‖(fderiv ℝ forward point ((0,matrixVelocity),heightVelocity)).2‖ at rankBound
  rw [vanish] at rankBound
  have zeroPair : (matrixVelocity,heightVelocity) = 0 := norm_le_zero_iff.mp (by simpa using rankBound)
  exact congrArg (atTime 0) zeroPair

theorem folded_slab_ray_inverse : Cartan.Spec.folded_slab_ray_inverse := by
  intro moving param positive tube rows cap sectionMap buffer forward rays smooth
  have unique := slab_injective positive tube cap buffer rays
  let read := invFunOn forward domain
  have left : LeftInvOn read forward domain := unique.leftInvOn_invFunOn
  have full := slab_rank positive tube cap buffer rays smooth
  have dimensions : Module.finrank ℝ Source = Module.finrank ℝ (AngularCylinder.Point 6) := by
    simp [Source, Base, AngularCylinder.Point, Vec, Module.finrank_prod]
  have localRank (point : Source) (member : point ∈ domain) :
      ∃ equiv : Source ≃L[ℝ] AngularCylinder.Point 6, HasFDerivAt forward (equiv : Source →L[ℝ] _) point := by
    let linear := fderiv ℝ forward point
    have onto := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dimensions (f := linear.toLinearMap)).mp
      (full point member)
    refine ⟨(LinearEquiv.ofBijective linear.toLinearMap ⟨full point member, onto⟩).toContinuousLinearEquiv, ?_⟩
    exact ((smooth.contDiffAt (slab_open.mem_nhds member)).differentiableAt (by simp [Round.smoothOrder])).hasFDerivAt
  obtain ⟨imageOpen,inverseSmooth⟩ := NormalTube.contDiffOn_inverse_of_injOn slab_open smooth localRank (fun _ hp => left hp)
  exact ⟨imageOpen,read,left,inverseSmooth⟩

end Cartan.Proof
