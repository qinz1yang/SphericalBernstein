import Cartan.Lib.PhysicalTubeTransfer

open Manifold
open scoped Manifold ContDiff InnerProductSpace

namespace Cartan.Proof.BoundedShapeRay

private theorem weighted_field_derivative {dim ambient : ℕ}
    (field : Sphere dim → Vec ambient) (weight : ℝ → ℝ) (pair : Sphere dim × ℝ)
    (fieldDiff : MDifferentiableAt (𝓡 dim) 𝓘(ℝ, Vec ambient) field pair.1)
    {rate : ℝ} (weightDiff : HasDerivAt weight rate pair.2)
    (velocity : TangentSpace ((𝓡 dim).prod 𝓘(ℝ, ℝ)) pair) :
    mfderiv ((𝓡 dim).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Vec ambient)
      (fun arg : Sphere dim × ℝ => weight arg.2 • field arg.1) pair velocity =
      weight pair.2 • mvfderiv (𝓡 dim) field pair.1 velocity.1 +
        (velocity.2 * rate) • field pair.1 := by
  have scalarRule := weightDiff.hasFDerivAt.hasMFDerivAt.comp pair
    (hasMFDerivAt_snd (I := 𝓡 dim) (I' := 𝓘(ℝ, ℝ)) pair)
  have vectorRule := fieldDiff.hasMFDerivAt.comp pair
    (hasMFDerivAt_fst (I := 𝓡 dim) (I' := 𝓘(ℝ, ℝ)) pair)
  have vectorValue : mvfderiv ((𝓡 dim).prod 𝓘(ℝ, ℝ)) (field ∘ Prod.fst) pair velocity =
      mvfderiv (𝓡 dim) field pair.1 velocity.1 :=
    DFunLike.congr_fun vectorRule.mfderiv velocity
  have scalarValue : mvfderiv ((𝓡 dim).prod 𝓘(ℝ, ℝ)) (weight ∘ Prod.snd) pair velocity =
      velocity.2 * rate := DFunLike.congr_fun scalarRule.mfderiv velocity
  change mvfderiv ((𝓡 dim).prod 𝓘(ℝ, ℝ))
    ((weight ∘ (Prod.snd : Sphere dim × ℝ → ℝ)) • (field ∘ (Prod.fst : Sphere dim × ℝ → Sphere dim)))
      pair velocity = _
  rw [mvfderiv_smul scalarRule.mdifferentiableAt vectorRule.mdifferentiableAt]
  change weight pair.2 • mvfderiv ((𝓡 dim).prod 𝓘(ℝ, ℝ)) (field ∘ Prod.fst) pair velocity +
    mvfderiv ((𝓡 dim).prod 𝓘(ℝ, ℝ)) (weight ∘ Prod.snd) pair velocity • field pair.1 = _
  rw [vectorValue, scalarValue]

theorem ray_formula {dim ambient : ℕ} (position normal : Sphere dim → Vec ambient)
    (pair : Sphere dim × ℝ)
    (positionDiff : MDifferentiableAt (𝓡 dim) 𝓘(ℝ, Vec ambient) position pair.1)
    (normalDiff : MDifferentiableAt (𝓡 dim) 𝓘(ℝ, Vec ambient) normal pair.1)
    (velocity : TangentSpace ((𝓡 dim).prod 𝓘(ℝ, ℝ)) pair) :
    mfderiv ((𝓡 dim).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Vec ambient)
      (fun arg : Sphere dim × ℝ => Round.normalPoint (position arg.1) (normal arg.1) arg.2)
      pair velocity =
      (Real.cos pair.2 • mvfderiv (𝓡 dim) position pair.1 velocity.1 +
        (velocity.2 * -Real.sin pair.2) • position pair.1) +
      (Real.sin pair.2 • mvfderiv (𝓡 dim) normal pair.1 velocity.1 +
        (velocity.2 * Real.cos pair.2) • normal pair.1) := by
  have heightDiff := (hasMFDerivAt_snd (I := 𝓡 dim) (I' := 𝓘(ℝ, ℝ)) pair).mdifferentiableAt
  have footDiff := (hasMFDerivAt_fst (I := 𝓡 dim) (I' := 𝓘(ℝ, ℝ)) pair).mdifferentiableAt
  have cosDiff := ((Real.hasDerivAt_cos pair.2).differentiableAt.mdifferentiableAt.comp
    pair heightDiff).smul (positionDiff.comp pair footDiff)
  have sinDiff := ((Real.hasDerivAt_sin pair.2).differentiableAt.mdifferentiableAt.comp
    pair heightDiff).smul (normalDiff.comp pair footDiff)
  exact (DFunLike.congr_fun (mfderiv_add cosDiff sinDiff) velocity).trans
    (congrArg₂ (fun left right : Vec ambient => left + right)
      (weighted_field_derivative position Real.cos pair positionDiff
      (Real.hasDerivAt_cos _) velocity) (weighted_field_derivative normal Real.sin pair normalDiff
      (Real.hasDerivAt_sin _) velocity))

theorem unit_field_perpendicular {dim ambient : ℕ} (field : Sphere dim → Vec ambient)
    (unit : ∀ site, ‖field site‖ = 1) (foot : Sphere dim)
    (fieldDiff : MDifferentiableAt (𝓡 dim) 𝓘(ℝ, Vec ambient) field foot)
    (velocity : TangentSpace (𝓡 dim) foot) :
    inner ℝ (field foot) (mfderiv (𝓡 dim) 𝓘(ℝ, Vec ambient) field foot velocity) = 0 := by
  have deriv := (hasStrictFDerivAt_norm_sq (field foot)).hasFDerivAt.hasMFDerivAt.comp foot
    fieldDiff.hasMFDerivAt
  have constant : (fun value : Vec ambient => ‖value‖ ^ 2) ∘ field = fun _ => (1 : ℝ) := by
    funext site
    simp [unit]
  have equality := deriv.mfderiv
  rw [constant, mfderiv_const] at equality
  have eval := DFunLike.congr_fun equality velocity
  simp only [two_smul] at eval
  change (0 : ℝ) = inner ℝ (field foot) (mvfderiv (𝓡 dim) field foot velocity) +
    inner ℝ (field foot) (mvfderiv (𝓡 dim) field foot velocity) at eval
  change inner ℝ (field foot) (mvfderiv (𝓡 dim) field foot velocity) = 0
  linarith

end Cartan.Proof.BoundedShapeRay
