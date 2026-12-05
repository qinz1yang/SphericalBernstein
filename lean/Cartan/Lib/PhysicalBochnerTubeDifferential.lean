import Cartan.Lib.PhysicalDistanceBochnerForms

noncomputable section

open Set Filter Topology InnerProductSpace
open scoped InnerProductSpace ContDiff

namespace Cartan.PhysicalBochnerTubeDifferential

open EuclidVar.Analysis.GeometricMeasure.Submanifold Round PhysicalDistanceBochnerForms

theorem gradient_regular {ambient : ℕ} {field : Vec ambient → ℝ} (regular : ContDiff ℝ 3 field) :
    ContDiff ℝ 2 (gradient field) :=
  (toDual ℝ (Vec ambient)).symm.toContinuousLinearEquiv.contDiff.comp (regular.fderiv_right (by norm_num))

theorem hessian_pairing {ambient : ℕ} {field : Vec ambient → ℝ} (regular : ContDiff ℝ 3 field)
    (point left right : Vec ambient) :
    fderiv ℝ (fderiv ℝ field) point left right = ⟪fderiv ℝ (gradient field) point left, right⟫_ℝ := by
  have chain := (toDual ℝ (Vec ambient)).symm.toContinuousLinearEquiv.hasFDerivAt.comp point
    ((regular.fderiv_right (m := 1) (by norm_num)).differentiable (by decide) point).hasFDerivAt
  change HasFDerivAt (gradient field) _ point at chain
  rw [chain.fderiv]
  exact (toDual_symm_apply (𝕜 := ℝ) ..).symm

theorem tangent_derivatives_agree {ambient : ℕ} {target : Type*} [NormedAddCommGroup target]
    [NormedSpace ℝ target] {surface : Set (Vec ambient)} {point velocity : Vec ambient}
    {first second : Vec ambient → target} {firstRate secondRate : Vec ambient →L[ℝ] target}
    (firstDeriv : HasFDerivAt first firstRate point) (secondDeriv : HasFDerivAt second secondRate point)
    (agrees : EqOn first second surface) (tangent : velocity ∈ tangentSpaceT surface point) :
    firstRate velocity = secondRate velocity := by
  have incl : tangentSpaceT surface point ≤ LinearMap.ker (firstRate - secondRate).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro direction ⟨curve, _, lands, start, speed⟩
    have near : first ∘ curve =ᶠ[𝓝 0] second ∘ curve := by
      filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with time inside
      exact agrees (lands inside)
    have fstRate := firstDeriv.comp_hasDerivAt_of_eq 0 speed start.symm
    have sndRate := secondDeriv.comp_hasDerivAt_of_eq 0 speed start.symm
    exact sub_eq_zero.mpr ((fstRate.congr_of_eventuallyEq near.symm).unique sndRate)
  exact sub_eq_zero.mp (incl tangent : (firstRate - secondRate) velocity = 0)

variable {dim : ℕ} {center : PhysicalCenter} {normal : Vec (dim + 6) → Vec (dim + 6)}
  {distance : Vec (dim + 6) → ℝ}

theorem center_read (coord : TubeCoordinate dim center normal distance) {base : Vec (dim + 6)}
    (member : base ∈ inSpace (PhysicalSignedTube.surface dim center)) :
    distance base = 0 ∧ gradient distance base = normal base := by
  simpa [normalPoint, normalDirection] using coord.2 base member 0 (by norm_num)

theorem ray_rate (coord : TubeCoordinate dim center normal distance) {base : Vec (dim + 6)}
    (member : base ∈ inSpace (PhysicalSignedTube.surface dim center)) {angle : ℝ}
    (inside : |angle| < 1 / 4096) :
    fderiv ℝ (gradient distance) (normalPoint base (normal base) angle)
      (normalDirection base (normal base) angle) = -normalPoint base (normal base) angle := by
  have position : HasDerivAt (normalPoint base (normal base)) (normalDirection base (normal base) angle) angle :=
    ((Real.hasDerivAt_cos _).smul_const _).add ((Real.hasDerivAt_sin _).smul_const _)
  have velocity : HasDerivAt (normalDirection base (normal base)) (-normalPoint base (normal base) angle) angle := by
    convert (((Real.hasDerivAt_sin angle).neg.smul_const base).add
      ((Real.hasDerivAt_cos angle).smul_const (normal base))) using 1
    · funext time; simp [normalDirection, neg_smul]
    · simp [normalPoint, neg_smul, add_comm]
  have chain := ((gradient_regular coord.1).differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt angle position
  apply (chain.congr_of_eventuallyEq _).unique velocity
  filter_upwards [continuous_abs.continuousAt.eventually_lt continuousAt_const inside] with time ht
  exact (coord.2 base member time ht).2.symm

theorem leaf_rate (coord : TubeCoordinate dim center normal distance) {base velocity : Vec (dim + 6)}
    (member : base ∈ inSpace (PhysicalSignedTube.surface dim center))
    (tangent : velocity ∈ tangentSpaceT (inSpace (PhysicalSignedTube.surface dim center)) base)
    {angle : ℝ} (inside : |angle| < 1 / 4096) :
    fderiv ℝ (gradient distance) (normalPoint base (normal base) angle)
      (normalPoint velocity (fderiv ℝ (gradient distance) base velocity) angle) =
      normalDirection velocity (fderiv ℝ (gradient distance) base velocity) angle := by
  let grad := gradient distance
  have smooth := (gradient_regular coord.1).differentiable (by decide)
  have position := ((hasFDerivAt_id base).const_smul (Real.cos angle)).add
    ((smooth base).hasFDerivAt.const_smul (Real.sin angle))
  have velocityDeriv := ((hasFDerivAt_id base).const_smul (-Real.sin angle)).add
    ((smooth base).hasFDerivAt.const_smul (Real.cos angle))
  have eqn := tangent_derivatives_agree ((smooth _).hasFDerivAt.comp base position) velocityDeriv
    (surface := inSpace (PhysicalSignedTube.surface dim center)) (velocity := velocity) (by
      intro point hp
      change grad (normalPoint point (grad point) angle) = normalDirection point (grad point) angle
      rw [show grad point = normal point from (center_read coord hp).2]
      exact (coord.2 point hp angle inside).2) tangent
  change fderiv ℝ (gradient distance) (normalPoint base (gradient distance base) angle)
    (normalPoint velocity (fderiv ℝ (gradient distance) base velocity) angle) = _ at eqn
  rwa [(center_read coord member).2] at eqn

end Cartan.PhysicalBochnerTubeDifferential
