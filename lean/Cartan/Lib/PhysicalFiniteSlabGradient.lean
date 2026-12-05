import Cartan.Lib.PhysicalFiniteSlabInverse
import Cartan.Lib.PhysicalDistanceBochnerForms

noncomputable section

open Set Filter Topology Manifold
open scoped ContDiff Manifold InnerProductSpace

namespace Cartan.PhysicalFiniteSlabGradient

open PhysicalFiniteSlabInverse PhysicalSignedTube PhysicalTubeTransfer TransverseRayFrame
open TransverseRayEstimates TransverseTubeVelocity PhysicalDistanceBochnerForms

variable {dim : ℕ} {base : Parametrization dim} {normal : AmbientField dim}

abbrev angle (reader : Reader base normal) (point : Vec (dim + 6)) := (reader.read point).2

theorem angle_regular (reader : Reader base normal) {pair : Sphere (dim + 4) × ℝ} (small : |pair.2| < 1 / 1024) :
    ContDiffAt ℝ 3 (angle reader) (rayMap base normal pair) :=
  contMDiffAt_iff_contDiffAt.mp (contMDiffAt_snd.comp _ (reader.regular pair small))

set_option maxHeartbeats 800000 in
theorem angle_gradient (frame : NormalEmbedding 4 3 base normal) (reader : Reader base normal)
    (pair : Sphere (dim + 4) × ℝ) (small : |pair.2| < 1 / 1024) :
    gradient (angle reader) (rayMap base normal pair) = rayDirection base normal pair := by
  let point := rayMap base normal pair
  let ray := rayDirection base normal pair
  have pointUnit : ‖point‖ = 1 := mem_sphere_zero_iff_norm.mp (sphereRay frame pair).property
  have rayUnit : ‖ray‖ = 1 := direction_unit frame pair.1 pair.2
  have rayRadial : ⟪ray, point⟫_ℝ = 0 := (real_inner_comm _ _).trans
    (frame_inner (TransverseRayFrame.frame frame pair.1).1 (TransverseRayFrame.frame frame pair.1).2.1
      (TransverseRayFrame.frame frame pair.1).2.2 pair.2).2
  apply ext_inner_right ℝ
  intro vector
  let line := fun time : ℝ => point + time • vector
  have origin : line 0 = point := by simp [line]
  have along : HasDerivAt line vector 0 := by
    simpa [line] using ((hasDerivAt_id (0 : ℝ)).smul_const vector).const_add point
  let incoming := reader.read ∘ line
  let foot := Prod.fst ∘ incoming
  let height := Prod.snd ∘ incoming
  have atPair : incoming 0 = pair := by change reader.read (line 0) = pair; rw [origin, reader.reads pair small]
  have incomingDiff : MDifferentiableAt 𝓘(ℝ, ℝ) (sourceModel dim) incoming 0 := by
    apply MDifferentiableAt.comp 0 _ (mdifferentiableAt_iff_differentiableAt.mpr along.differentiableAt)
    rw [origin]; exact (reader.regular pair small).mdifferentiableAt (by decide)
  have footDiff : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 (dim + 4)) foot 0 := mdifferentiableAt_fst.comp 0 incomingDiff
  have heightDiff : DifferentiableAt ℝ height 0 := mdifferentiableAt_iff_differentiableAt.mp
    (mdifferentiableAt_snd.comp 0 incomingDiff)
  let pos := position base ∘ foot
  let nor := field base normal ∘ foot
  obtain ⟨dp, dn, pp, pn, np, nn⟩ := frame_along frame (by decide) (by decide) footDiff
  let spatial := Round.normalPoint (deriv pos 0) (deriv nor 0) (height 0)
  have ds := hasDerivAt_point dp dn heightDiff.hasDerivAt
  have startDir : Round.normalDirection (pos 0) (nor 0) (height 0) = ray := congrArg (rayDirection base normal) atPair
  have startPoint : Round.normalPoint (pos 0) (nor 0) (height 0) = point := congrArg (rayMap base normal) atPair
  have raySpatial : ⟪ray, spatial⟫_ℝ = 0 := startDir ▸ tangent_orthogonal pp pn np nn (height 0)
  let radius := fun time => ‖line time‖
  have radiusDiff : DifferentiableAt ℝ radius 0 := along.differentiableAt.norm ℝ
    (norm_ne_zero_iff.mp (by rw [origin, pointUnit]; exact one_ne_zero))
  have eqNear : (fun time => radius time • Round.normalPoint (pos time) (nor time) (height time)) =ᶠ[𝓝 0] line := by
    have tend : Tendsto line (𝓝 0) (𝓝 point) := origin ▸ along.continuousAt.tendsto
    exact tend.eventually (reader.recovers pair small)
  have derivativeEq := along.unique ((radiusDiff.hasDerivAt.smul ds).congr_of_eventuallyEq eqNear.symm)
  change vector = ‖line 0‖ • (spatial + deriv height 0 • Round.normalDirection (pos 0) (nor 0) (height 0)) +
    deriv radius 0 • Round.normalPoint (pos 0) (nor 0) (height 0) at derivativeEq
  rw [origin, pointUnit, one_smul, startDir, startPoint] at derivativeEq
  have slope : fderiv ℝ (angle reader) point vector = deriv height 0 := by
    have rate := ((angle_regular reader small).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq 0 along origin.symm
    exact rate.deriv.symm
  rw [inner_gradient_left]
  change fderiv ℝ (angle reader) point vector = ⟪ray, vector⟫_ℝ
  rw [slope]
  conv_rhs => rw [derivativeEq, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, rayUnit, rayRadial, raySpatial]
  ring

theorem exists_coordinate {center : PhysicalCenter} (frame : NormalEmbedding 4 3 base normal)
    (covers : range base = surface dim center) (rank : FullRank base normal)
    (injective : InjOn (rayMap base normal) (slab dim)) :
    ∃ distance, TubeCoordinate dim center normal distance := by
  obtain ⟨reader⟩ := exists_reader frame rank injective
  let innerSlab := (univ : Set (Sphere (dim + 4))) ×ˢ Icc (-(1 / 4096 : ℝ)) (1 / 4096)
  let compactSet := rayMap base normal '' innerSlab
  have compact : IsCompact compactSet := (isCompact_univ.prod isCompact_Icc).image
    (continuous_subtype_val.comp ((sphereRaySmooth frame (by decide : (3 : ℕ∞ω) ≤ 4) le_rfl).continuous))
  have small (pair) (inside : pair ∈ innerSlab) : |pair.2| < 1 / 1024 :=
    (abs_le.mpr inside.2).trans_lt (by norm_num)
  have regular : ∀ point ∈ compactSet, ContDiffAt ℝ 3 (angle reader) point := by
    rintro _ ⟨pair, inside, rfl⟩; exact angle_regular reader (small pair inside)
  obtain ⟨distance, smooth, agrees⟩ := exists_global_germ compact regular
  refine ⟨distance, smooth, ?_⟩
  rintro _ ⟨target, member, rfl⟩ time short
  obtain ⟨source, rfl⟩ := covers.symm ▸ member
  let pair := (source, time)
  have inside : pair ∈ innerSlab := ⟨mem_univ _, abs_le.mp short.le⟩
  have equal := agrees _ (mem_image_of_mem (rayMap base normal) inside)
  exact ⟨equal.self_of_nhds.trans (congrArg Prod.snd (reader.reads pair (small pair inside))),
    equal.gradient_eq.trans (angle_gradient frame reader pair (small pair inside))⟩

end Cartan.PhysicalFiniteSlabGradient
