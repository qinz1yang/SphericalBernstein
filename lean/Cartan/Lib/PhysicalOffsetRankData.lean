import Cartan.Lib.PhysicalTubeTransfer

noncomputable section

open Manifold Set
open scoped Manifold

namespace Cartan.PhysicalOffsetRankData

open PhysicalTubeTransfer

def sourceReflection (dim : ℕ) : Vec (dim + 5) ≃ₗᵢ[ℝ] Vec (dim + 5) :=
  ((split dim 5).trans (.withLpProdCongr 2 (.refl ℝ (Vec dim)) (.neg ℝ))).trans
    (split dim 5).symm

def reflectFoot {dim : ℕ} (foot : Sphere (dim + 4)) : Sphere (dim + 4) :=
  ⟨sourceReflection dim foot.val, mem_sphere_zero_iff_norm.mpr <|
    ((sourceReflection dim).norm_map _).trans (mem_sphere_zero_iff_norm.mp foot.property)⟩

def SourceCover (dim : ℕ) : Prop :=
  ∀ foot : Sphere (dim + 4),
    ∃ beta ∈ Icc (0 : ℝ) (Real.pi / 2), ∃ label ∈ Icc (0 : ℝ) (Real.pi / 6),
      ∃ rotation, ∃ axis : Vec dim, ‖axis‖ = 1 ∧
        (foot.val = PhysicalSignedTube.sourceSample rotation axis beta label ∨
          (reflectFoot foot).val = PhysicalSignedTube.sourceSample rotation axis beta label)

def positionDiff {dim : ℕ} (parametrize : Parametrization dim) (foot : Sphere (dim + 4)) :
    Vec (dim + 4) →L[ℝ] Vec (dim + 6) :=
  mfderiv (𝓡 (dim + 4)) 𝓘(ℝ, Vec (dim + 6)) (fun source => (parametrize source).val) foot

def normalDiff {dim : ℕ} (parametrize : Parametrization dim) (normal : AmbientField dim)
    (foot : Sphere (dim + 4)) : Vec (dim + 4) →L[ℝ] Vec (dim + 6) :=
  mfderiv (𝓡 (dim + 4)) 𝓘(ℝ, Vec (dim + 6))
    (fun source => normal (parametrize source).val) foot

def ChamberEnergyBound {dim : ℕ} (center : PhysicalCenter) (parametrize : Parametrization dim)
    (normal : AmbientField dim) : Prop :=
  ∀ beta label, interior beta label → ∀ rotation (axis : Vec dim), ‖axis‖ = 1 →
    ∀ foot : Sphere (dim + 4), foot.val = PhysicalSignedTube.sourceSample rotation axis beta label →
      ∀ velocity,
        ‖normalDiff parametrize normal foot velocity‖ ^ 2 ≤
          ((physicalGeometry dim (physicalPoint center) beta label).potential - (dim + 4 : ℕ)) *
            ‖positionDiff parametrize foot velocity‖ ^ 2

structure RayDifferential {dim : ℕ} (parametrize : Parametrization dim)
    (normal : AmbientField dim) : Prop where
  positionInjective : ∀ foot, Function.Injective (positionDiff parametrize foot)
  formula : ∀ (pair : Sphere (dim + 4) × ℝ) (velocity : Vec (dim + 4)) (timeVelocity : ℝ),
    let point := (parametrize pair.1).val
    let ray := Round.normalDirection point (normal point) pair.2
    mfderiv ((𝓡 (dim + 4)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Vec (dim + 6))
        (PhysicalSignedTube.rayMap parametrize normal) pair (velocity, timeVelocity) =
      Real.cos pair.2 • positionDiff parametrize pair.1 velocity +
        Real.sin pair.2 • normalDiff parametrize normal pair.1 velocity + timeVelocity • ray
  unitDirection : ∀ (foot : Sphere (dim + 4)) (time : ℝ),
    let point := (parametrize foot).val
    ‖Round.normalDirection point (normal point) time‖ = 1
  perpendicular : ∀ (foot : Sphere (dim + 4)) (time : ℝ) (velocity : Vec (dim + 4)),
    let point := (parametrize foot).val
    let ray := Round.normalDirection point (normal point) time
    inner ℝ ray (positionDiff parametrize foot velocity) = 0 ∧
      inner ℝ ray (normalDiff parametrize normal foot velocity) = 0

end Cartan.PhysicalOffsetRankData
