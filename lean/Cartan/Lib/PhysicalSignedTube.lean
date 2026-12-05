import Cartan.Lib.FoldedSmoothCenters
import Cartan.Lib.RoundNormalTube

noncomputable section

open Manifold Set
open scoped ContDiff Manifold Matrix.Norms.Frobenius

namespace Cartan.PhysicalSignedTube

abbrev surface (dim : ℕ) (center : PhysicalCenter) :=
  Folded.orbitImage dim (physicalPoint center)

def sourceSample {dim : ℕ} (rotation : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (axis : Vec dim) (beta label : ℝ) : Vec (dim + 5) :=
  let sample := sourceSection beta label
  let matrix := frame !₂[sample 0, sample 1, 0, 0, 0]
  (split dim 5).symm <| WithLp.toLp 2 (sample 2 • axis, frame.symm (conjugate rotation matrix))

def rayMap {dim : ℕ} (parametrize : Sphere (dim + 4) → Sphere (dim + 5))
    (normal : Vec (dim + 6) → Vec (dim + 6)) (pair : Sphere (dim + 4) × ℝ) : Vec (dim + 6) :=
  let point := (parametrize pair.1).val
  Round.normalPoint point (normal point) pair.2

structure SignedTube (dim : ℕ) (center : PhysicalCenter) (normal : Vec (dim + 6) → Vec (dim + 6)) : Prop where
  invariantImage : invariant (surface dim center)
  reflectedImage : sigma '' surface dim center = surface dim center
  unit : ∀ point ∈ Round.inSpace (surface dim center), ‖normal point‖ = 1 ∧ inner ℝ point (normal point) = 0
  rotatedNormal : ∀ rotation orthogonal point, point ∈ Round.inSpace (surface dim center) →
    normal (act rotation orthogonal point) = act rotation orthogonal (normal point)
  reflectedNormal : ∀ point ∈ Round.inSpace (surface dim center),
    normal (reflection dim point) = -reflection dim (normal point)
  sectionNormal : ∀ beta label, interior beta label → ∀ axis : Vec dim, ‖axis‖ = 1 →
    normal (Folded.meridianPoint axis (physicalPoint center beta label)) =
      Folded.meridianPoint axis (compactNormal (physicalPoint center) beta label)
  parametrization : ∃ parametrize : Sphere (dim + 4) → Sphere (dim + 5),
    IsSmoothEmbedding (𝓡 (dim + 4)) (𝓡 (dim + 5)) 4 parametrize ∧ range parametrize = surface dim center ∧
    (∀ beta ∈ Icc (0 : ℝ) (Real.pi / 2), ∀ label ∈ Icc (-(Real.pi / 6)) (Real.pi / 6),
      ∀ rotation (axis : Vec dim), ‖axis‖ = 1 → ∀ foot : Sphere (dim + 4),
        foot.val = sourceSample rotation axis beta label → (parametrize foot).val =
          act rotation 1 (Folded.meridianPoint axis (physicalPoint center beta label))) ∧
    ContMDiff (𝓡 (dim + 4)) 𝓘(ℝ, Vec (dim + 6)) 3 (fun foot => normal (parametrize foot).val) ∧
    let slab := (univ : Set (Sphere (dim + 4))) ×ˢ Icc (-(1 / 1024 : ℝ)) (1 / 1024)
    InjOn (rayMap parametrize normal) slab ∧ ∀ pair ∈ slab,
      Function.Injective (mfderiv ((𝓡 (dim + 4)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Vec (dim + 6))
        (rayMap parametrize normal) pair)

def ShortSignedHeight (dim : ℕ) (center : PhysicalCenter) (height : Vec (dim + 6) → ℝ) : Prop :=
  let domain := Round.inSpace (surface dim center)
  ContinuousOn height domain ∧ (∀ point ∈ domain, |height point| < 1 / 320000) ∧
    (∀ rotation orthogonal point, point ∈ domain → height (act rotation orthogonal point) = height point) ∧
    ∀ point ∈ domain, height (reflection dim point) = -height point

end Cartan.PhysicalSignedTube
