import Cartan.Lib.PhysicalTubeTransfer

noncomputable section

open Manifold Set Metric
open scoped ContDiff Manifold InnerProductSpace

namespace Cartan.PhysicalOffsetRayDifferential

open PhysicalTubeTransfer

private instance sphereDimension (dim : ℕ) : Fact (Module.finrank ℝ (Vec (dim + 1)) = dim + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

theorem parallel_margin {time : ℝ} (small : |time| ≤ 1 / 1024) :
    67 * |Real.sin time| < Real.cos time := by
  have ends := abs_le.mp small
  have sine := Real.abs_sin_le_abs.trans small
  nlinarith only [sine, Real.one_sub_sq_div_two_le_cos (x := time),
    mul_nonneg (sub_nonneg.mpr ends.2) (sub_nonneg.mpr ends.1)]

private theorem spatial_kernel {velocity normalVelocity : Type*} [NormedAddCommGroup velocity]
    [NormedSpace ℝ velocity] [NormedAddCommGroup normalVelocity] [NormedSpace ℝ normalVelocity]
    {position derivative : velocity →L[ℝ] normalVelocity} {bound time : ℝ}
    (rank : Function.Injective position) (bound_nonneg : 0 ≤ bound)
    (estimate : ∀ vec, ‖derivative vec‖ ≤ bound * ‖position vec‖)
    (margin : bound * |Real.sin time| < Real.cos time) (vec : velocity)
    (vanish : Real.cos time • position vec + Real.sin time • derivative vec = 0) : vec = 0 := by
  have cosine := (mul_nonneg bound_nonneg (abs_nonneg _)).trans_lt margin
  have equal := congrArg norm (eq_neg_of_add_eq_zero_left vanish)
  rw [norm_neg, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos cosine] at equal
  apply rank
  rw [map_zero, ← norm_eq_zero]
  by_contra nonzero
  have pos := lt_of_le_of_ne (norm_nonneg (position vec)) (Ne.symm nonzero)
  nlinarith only [equal, mul_lt_mul_of_pos_right margin pos,
    mul_le_mul_of_nonneg_left (estimate vec) (abs_nonneg (Real.sin time))]

variable {dim : ℕ} {parametrize : Parametrization dim} {normal : AmbientField dim}

private abbrev position (parametrize : Parametrization dim) := fun foot => (parametrize foot).val
private abbrev pulled (parametrize : Parametrization dim) (normal : AmbientField dim) :=
  fun foot => normal (parametrize foot).val

set_option backward.isDefEq.respectTransparency false in
private theorem ray_differential (parametrize : Parametrization dim) (normal : AmbientField dim)
    (foot : Sphere (dim + 4)) (time : ℝ)
    (regPos : MDifferentiableAt (𝓡 (dim + 4)) 𝓘(ℝ, Vec (dim + 6)) (position parametrize) foot)
    (regNorm : MDifferentiableAt (𝓡 (dim + 4)) 𝓘(ℝ, Vec (dim + 6)) (pulled parametrize normal) foot)
    (vel : TangentSpace (𝓡 (dim + 4)) foot) (rate : ℝ) :
    mfderiv ((𝓡 (dim + 4)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Vec (dim + 6))
        (PhysicalSignedTube.rayMap parametrize normal) (foot, time) (vel, rate) =
      (Real.cos time • mvfderiv (𝓡 (dim + 4)) (position parametrize) foot vel +
        (-Real.sin time * rate) • position parametrize foot) +
      (Real.sin time • mvfderiv (𝓡 (dim + 4)) (pulled parametrize normal) foot vel +
        (Real.cos time * rate) • pulled parametrize normal foot) := by
  let model := (𝓡 (dim + 4)).prod 𝓘(ℝ, ℝ)
  let pair := (foot, time)
  have fstReg := mdifferentiableAt_fst (I := 𝓡 (dim + 4)) (I' := 𝓘(ℝ, ℝ)) (x := pair)
  have sndReg := mdifferentiableAt_snd (I := 𝓡 (dim + 4)) (I' := 𝓘(ℝ, ℝ)) (x := pair)
  have cosReg := (Real.contDiff_cos (n := 1)).contMDiff.mdifferentiableAt (by decide) (x := time)
  have sinReg := (Real.contDiff_sin (n := 1)).contMDiff.mdifferentiableAt (by decide) (x := time)
  change mvfderiv model (((Real.cos ∘ @Prod.snd (Sphere (dim + 4)) ℝ) •
    (position parametrize ∘ @Prod.fst (Sphere (dim + 4)) ℝ)) +
    ((Real.sin ∘ @Prod.snd (Sphere (dim + 4)) ℝ) •
    (pulled parametrize normal ∘ @Prod.fst (Sphere (dim + 4)) ℝ))) pair (vel, rate) = _
  rw [mvfderiv_add ((cosReg.comp pair sndReg).smul (regPos.comp pair fstReg))
    ((sinReg.comp pair sndReg).smul (regNorm.comp pair fstReg)),
    mvfderiv_smul (cosReg.comp pair sndReg) (regPos.comp pair fstReg),
    mvfderiv_smul (sinReg.comp pair sndReg) (regNorm.comp pair fstReg),
    mvfderiv_comp pair regPos fstReg, mvfderiv_comp pair regNorm fstReg,
    mvfderiv_comp pair cosReg sndReg, mvfderiv_comp pair sinReg sndReg,
    mfderiv_fst, mfderiv_snd, mvfderiv_eq_fderiv, mvfderiv_eq_fderiv,
    (Real.hasDerivAt_cos time).hasFDerivAt.fderiv, (Real.hasDerivAt_sin time).hasFDerivAt.fderiv]
  change Real.cos time • mvfderiv (𝓡 (dim + 4)) (position parametrize) foot vel +
    (rate * -Real.sin time) • position parametrize foot +
    (Real.sin time • mvfderiv (𝓡 (dim + 4)) (pulled parametrize normal) foot vel +
      (rate * Real.cos time) • pulled parametrize normal foot) = _
  rw [mul_comm rate (-Real.sin time), mul_comm rate (Real.cos time)]

theorem rank_of_shapeBound {bound time : ℝ} (frame : NormalEmbedding 4 3 parametrize normal)
    (estimate : ShapeBound parametrize normal bound) (bound_nonneg : 0 ≤ bound)
    (margin : bound * |Real.sin time| < Real.cos time) (foot : Sphere (dim + 4)) :
    Function.Injective (mfderiv ((𝓡 (dim + 4)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Vec (dim + 6))
      (PhysicalSignedTube.rayMap parametrize normal) (foot, time)) := by
  let model := 𝓡 (dim + 4)
  let pos := position parametrize
  let field := pulled parametrize normal
  have reg := frame.embedded.contMDiff.mdifferentiableAt (by norm_num) (x := foot)
  have inc := (contMDiff_coe_sphere (n := dim + 5) (E := Vec (dim + 6)) (m := 1)).mdifferentiableAt
    (by decide) (x := parametrize foot)
  have posReg : MDifferentiableAt model 𝓘(ℝ, Vec (dim + 6)) pos foot := inc.comp foot reg
  have normReg : MDifferentiableAt model 𝓘(ℝ, Vec (dim + 6)) field foot :=
    frame.smoothNormal.mdifferentiableAt (by norm_num)
  have rank : Function.Injective (mvfderiv model pos foot) := by
    change Function.Injective (mfderiv model 𝓘(ℝ, Vec (dim + 6)) (Subtype.val ∘ parametrize) foot)
    rw [mfderiv_comp foot inc reg]
    exact (mfderiv_coe_sphere_injective _).comp (frame.embedded.isImmersion.mfderiv_injective (by norm_num) foot)
  have unit (base : Sphere (dim + 4)) := frame.unit (parametrize base).val
    ⟨parametrize base, mem_range_self base, rfl⟩
  have normSquare : (fun vec : Vec (dim + 6) => ‖vec‖ ^ 2) ∘ field = fun _ => (1 : ℝ) := by
    funext base
    simp only [Function.comp_apply, field, pulled, (unit base).1, one_pow]
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨vel, rate⟩ vanish
  have vanish := (ray_differential parametrize normal foot time posReg normReg vel rate).symm.trans vanish
  have orthField : inner ℝ (field foot) (mvfderiv model field foot vel) = 0 := by
    have derivative := mvfderiv_comp_apply (I' := model) foot
      ((hasStrictFDerivAt_norm_sq (field foot)).hasFDerivAt.differentiableAt.mdifferentiableAt) normReg vel
    rw [normSquare, mvfderiv_const, mvfderiv_eq_fderiv, fderiv_norm_sq_apply] at derivative
    change (0 : ℝ) = 2 • inner ℝ (field foot) (mvfderiv model field foot vel) at derivative
    simpa [two_nsmul] using derivative.symm
  have orthPos := frame.perpendicular foot vel
  have tangent := congrArg (inner ℝ (field foot)) vanish
  change inner ℝ (field foot) (mvfderiv model pos foot vel) = 0 at orthPos
  change inner ℝ (field foot) (_ + _ + (_ + _)) = inner ℝ (field foot) 0 at tangent
  have cross : inner ℝ (field foot) (pos foot) = 0 := (real_inner_comm ..).trans (unit foot).2
  have self : inner ℝ (field foot) (field foot) = 1 := by rw [real_inner_self_eq_norm_sq, (unit foot).1, one_pow]
  change inner ℝ (field foot) ((Real.cos time • mvfderiv model pos foot vel +
    (-Real.sin time * rate) • pos foot) + (Real.sin time • mvfderiv model field foot vel +
    (Real.cos time * rate) • field foot)) = _ at tangent
  simp only [inner_add_right, real_inner_smul_right, orthPos, orthField, cross, self, mul_zero, zero_add,
    add_zero, mul_one, inner_zero_right] at tangent
  have cosPos := (mul_nonneg bound_nonneg (abs_nonneg _)).trans_lt margin
  have rateZero : rate = 0 := (mul_eq_zero.mp tangent).resolve_left cosPos.ne'
  subst rate
  simp only [mul_zero, zero_smul, add_zero] at vanish
  exact Prod.ext (spatial_kernel (derivative := mvfderiv model field foot) rank bound_nonneg
    (estimate foot) margin vel vanish) rfl

theorem fullRank_of_shapeBound (frame : NormalEmbedding 4 3 parametrize normal)
    (estimate : ShapeBound parametrize normal 67) : FullRank parametrize normal := by
  rintro ⟨foot, time⟩ member
  exact rank_of_shapeBound frame estimate (by norm_num) (parallel_margin (abs_le.mpr member.2)) foot

end Cartan.PhysicalOffsetRayDifferential
