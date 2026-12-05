import Cartan.Lib.PhysicalTubeDefiningFunction

noncomputable section

open Set Manifold Filter InnerProductSpace
open scoped ContDiff Manifold Topology InnerProductSpace

namespace Cartan.PhysicalTubeGradientNormal

open PhysicalTubeTransfer PhysicalTubeDefiningFunction PhysicalTubeGraphEmbedding Round

variable {dim : ℕ} {base : Parametrization dim} {baseNormal : AmbientField dim}
    {radius : ℝ} {height : Sphere (dim+4) → ℝ} {level : Vec (dim+6) → ℝ}

def field (level : Vec (dim+6) → ℝ) (point : Vec (dim+6)) := direction (gradient level point)

theorem gradient_ray (data : Defines base baseNormal radius height level) (point : Sphere (dim+4))
    {time : ℝ} (small : |time| < radius) : inner ℝ (gradient level (offset base baseNormal point time))
      (normalDirection (base point).val (baseNormal (base point).val) time) = 1 := by
  have path : HasDerivAt (offset base baseNormal point) (normalDirection (base point).val (baseNormal (base point).val) time) time :=
    ((Real.hasDerivAt_cos time).smul_const _).add ((Real.hasDerivAt_sin time).smul_const _)
  have deriv := ((data.regular _ _ small).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt time path
  rw [inner_gradient_left]
  apply deriv.unique
  apply ((hasDerivAt_id time).sub_const (height point)).congr_of_eventuallyEq
  filter_upwards [continuous_abs.continuousAt.eventually_lt continuousAt_const small] with arg bound
  change level (offset base baseNormal point arg) = arg-height point
  simpa only [one_smul] using data.reads point arg bound 1 zero_lt_one

theorem gradient_radial (data : Defines base baseNormal radius height level) (point : Sphere (dim+4))
    {time : ℝ} (small : |time| < radius) : inner ℝ (gradient level (offset base baseNormal point time))
      (offset base baseNormal point time) = 0 := by
  let target := offset base baseNormal point time
  have path : HasDerivAt (fun scale : ℝ => scale • target) target 1 := by
    have rate := (hasDerivAt_id (1:ℝ)).smul_const target
    rw [one_smul] at rate
    exact rate
  have atPoint : ContDiffAt ℝ 4 level ((1:ℝ) • target) := by simpa only [one_smul] using data.regular _ _ small
  have deriv := (atPoint.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt 1 path
  rw [inner_gradient_left]
  rw [one_smul] at deriv
  apply deriv.unique
  apply (hasDerivAt_const 1 (time-height point)).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds zero_lt_one] with scale pos using data.reads point time small scale pos

theorem grad_nonzero (data : Defines base baseNormal radius height level) (point : Sphere (dim+4))
    {time : ℝ} (small : |time| < radius) : gradient level (offset base baseNormal point time) ≠ 0 := by
  intro zero
  simpa [zero] using gradient_ray data point small

theorem field_regular (data : Defines base baseNormal radius height level) (point : Sphere (dim+4))
    {time : ℝ} (small : |time| < radius) : ContDiffAt ℝ 3 (field level) (offset base baseNormal point time) := by
  have gradReg : ContDiffAt ℝ 3 (gradient level) (offset base baseNormal point time) :=
    (toDual ℝ (Vec (dim+6))).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp _
      ((data.regular _ _ small).fderiv_right (by norm_num))
  have nz := grad_nonzero data point small
  exact ((gradReg.norm ℝ nz).inv (norm_ne_zero_iff.mpr nz)).smul gradReg

theorem field_pair_pos (data : Defines base baseNormal radius height level) (point : Sphere (dim+4))
    {time : ℝ} (small : |time| < radius) : 0 < inner ℝ (field level (offset base baseNormal point time))
      (normalDirection (base point).val (baseNormal (base point).val) time) := by
  rw [field, direction, real_inner_smul_left, gradient_ray data point small, mul_one]
  exact inv_pos.mpr (norm_pos_iff.mpr (grad_nonzero data point small))

theorem normal_embedding (frame : NormalEmbedding ∞ ∞ base baseNormal) (tube : TubeCoordinates (range base) baseNormal radius)
    (data : Defines base baseNormal radius height level) (smooth : ContMDiff (𝓡 (dim+4)) 𝓘(ℝ, ℝ) 4 height)
    (small : ∀ point, |height point| < radius) : NormalEmbedding 4 3 (graphMap frame height) (field level) := by
  let : Fact (Module.finrank ℝ (Vec (dim+6)) = dim+5+1) := ⟨finrank_euclideanSpace_fin⟩
  let raw := fun point => (graphMap frame height point).val
  have rs : ContMDiff (𝓡 (dim+4)) 𝓘(ℝ, Vec (dim+6)) 4 raw :=
    (contMDiff_coe_sphere (n := dim+5) (E := Vec (dim+6))).comp (graphMap_smooth frame smooth)
  refine ⟨graphMap_embedding frame tube smooth small, ?_, ?_, ?_⟩
  · intro point
    change ContMDiffAt _ _ 3 (field level ∘ raw) point
    exact (field_regular data point (small point)).contMDiffAt.comp (f := raw) point
      (rs.contMDiffAt.of_le (by norm_num : (3 : ℕ∞ω) ≤ 4))
  · rintro _ ⟨_, ⟨point, rfl⟩, rfl⟩
    change ‖direction (gradient level (offset base baseNormal point _))‖ = 1 ∧ _
    constructor
    · exact norm_smul_inv_norm (𝕜 := ℝ) (grad_nonzero data point (small point))
    · change inner ℝ (offset base baseNormal point _) (field level (offset base baseNormal point _)) = 0
      rw [real_inner_comm, field, direction, real_inner_smul_left, gradient_radial data point (small point), mul_zero]
  · intro point velocity
    have vanish : level ∘ raw = fun _ => 0 := by
      funext source
      change level (offset base baseNormal source (height source)) = 0
      simpa only [one_smul, sub_self] using data.reads source _ (small source) 1 zero_lt_one
    have chain := mfderiv_comp (I := 𝓡 (dim+4)) (I' := 𝓘(ℝ, Vec (dim+6))) (I'' := 𝓘(ℝ, ℝ)) point
      ((data.regular _ _ (small point)).contMDiffAt.mdifferentiableAt (by decide)) (rs.mdifferentiableAt (by decide))
    change mfderiv _ _ (level ∘ raw) point = _ at chain
    rw [vanish, mfderiv_const, mfderiv_eq_fderiv] at chain
    let tangent : Vec (dim+6) := mfderiv (𝓡 (dim+4)) 𝓘(ℝ, Vec (dim+6)) raw point velocity
    change inner ℝ (field level (raw point)) tangent = 0
    rw [field, direction, real_inner_smul_left, inner_gradient_left]
    rw [show fderiv ℝ level (raw point) tangent = 0 from
      (DFunLike.congr_fun chain velocity).symm, mul_zero]

def Transports (base : Parametrization dim) (baseNormal : AmbientField dim) (height : Sphere (dim+4) → ℝ)
    (motion : Vec (dim+6) →ₗᵢ[ℝ] Vec (dim+6)) (sign : ℝ) : Prop :=
  ∀ source, ∃ target, height target = sign * height source ∧ ∀ time,
    motion (offset base baseNormal source time) = offset base baseNormal target (sign*time)

theorem field_transport (data : Defines base baseNormal radius height level)
    {motion : Vec (dim+6) →ₗᵢ[ℝ] Vec (dim+6)} {sign : ℝ} (signUnit : |sign| = 1)
    (transport : Transports base baseNormal height motion sign) (point : Sphere (dim+4)) {time : ℝ} (small : |time| < radius) :
    field level (motion (offset base baseNormal point time)) = sign • motion (field level (offset base baseNormal point time)) := by
  let target := offset base baseNormal point time
  have inside (angle : ℝ) (bound : |angle| < radius) : |sign*angle| < radius := by simpa [abs_mul, signUnit] using bound
  have germ : (level ∘ motion) =ᶠ[𝓝 target] (fun arg => sign * level arg) := by
    filter_upwards [data.nearby point time small] with input represented
    obtain ⟨source, angle, bound, scale, positive, rfl⟩ := represented
    obtain ⟨other, hs, same⟩ := transport source
    rw [Function.comp_apply, map_smul, same, data.reads _ _ (inside _ bound) _ positive, data.reads _ _ bound _ positive, hs, mul_sub]
  obtain ⟨other, _, same⟩ := transport point
  have leftReg : DifferentiableAt ℝ level (motion target) := (same time).symm ▸ (data.regular _ _ (inside _ small)).differentiableAt (by decide)
  have rightReg : DifferentiableAt ℝ level target := (data.regular _ _ small).differentiableAt (by decide)
  have lhs := leftReg.hasFDerivAt.comp target motion.toContinuousLinearMap.hasFDerivAt
  have rhs := rightReg.hasFDerivAt.const_smul sign
  have rates := (lhs.congr_of_eventuallyEq germ.symm).unique rhs
  have onto : Function.Surjective motion := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl
    (f := motion.toLinearMap)).mp motion.injective
  have grads : gradient level (motion target) = sign • motion (gradient level target) := by
    apply ext_inner_right ℝ
    intro vec
    obtain ⟨pre, rfl⟩ := onto vec
    rw [real_inner_smul_left, motion.inner_map_map, inner_gradient_left, inner_gradient_left]
    exact DFunLike.congr_fun rates pre
  change direction (gradient level (motion target)) = sign • motion (direction (gradient level target))
  rw [grads, direction, norm_smul, Real.norm_eq_abs, signUnit, one_mul, motion.norm_map, direction, motion.map_smul, smul_comm]

end Cartan.PhysicalTubeGradientNormal
