import Cartan.Lib.PhysicalSignedTube

noncomputable section

open Manifold Set
open scoped ContDiff Manifold Matrix.Norms.Frobenius

namespace Cartan.PhysicalTubeTransfer

abbrev Parametrization (dim : ℕ) := Sphere (dim + 4) → Sphere (dim + 5)

abbrev AmbientField (dim : ℕ) := Vec (dim + 6) → Vec (dim + 6)

def Samples {dim : ℕ} (sectionMap : Field (Vec 4)) (values : Sphere (dim + 4) → Vec (dim + 6)) : Prop :=
  ∀ beta ∈ Icc (0 : ℝ) (Real.pi / 2), ∀ label ∈ Icc (-(Real.pi / 6)) (Real.pi / 6),
    ∀ rotation (axis : Vec dim), ‖axis‖ = 1 → ∀ foot : Sphere (dim + 4),
      foot.val = PhysicalSignedTube.sourceSample rotation axis beta label →
      values foot = act rotation 1 (Folded.meridianPoint axis (sectionMap beta label))

structure NormalEmbedding {dim : ℕ} (mapOrder normalOrder : WithTop ℕ∞)
    (parametrize : Parametrization dim) (normal : AmbientField dim) : Prop where
  embedded : IsSmoothEmbedding (𝓡 (dim + 4)) (𝓡 (dim + 5)) mapOrder parametrize
  smoothNormal : ContMDiff (𝓡 (dim + 4)) 𝓘(ℝ, Vec (dim + 6)) normalOrder
    (fun foot => normal (parametrize foot).val)
  unit : ∀ point ∈ Round.inSpace (range parametrize), ‖normal point‖ = 1 ∧ inner ℝ point (normal point) = 0
  perpendicular : ∀ foot velocity, inner ℝ (normal (parametrize foot).val)
    (mfderiv (𝓡 (dim + 4)) 𝓘(ℝ, Vec (dim + 6)) (fun source => (parametrize source).val) foot velocity) = 0

def ShapeBound {dim : ℕ} (parametrize : Parametrization dim) (normal : AmbientField dim) (bound : ℝ) : Prop :=
  let length (value : Vec (dim + 6)) := ‖value‖
  ∀ foot velocity, length (mfderiv (𝓡 (dim + 4)) 𝓘(ℝ, Vec (dim + 6))
      (fun source => normal (parametrize source).val) foot velocity) ≤
    bound * length (mfderiv (𝓡 (dim + 4)) 𝓘(ℝ, Vec (dim + 6))
      (fun source => (parametrize source).val) foot velocity)

structure BaseFrame (dim : ℕ) (center : PhysicalCenter)
    (base : Parametrization dim) (normal : AmbientField dim) : Prop extends NormalEmbedding ∞ ∞ base normal where
  pointSamples : Samples (fun beta label => (physicalFrame center beta label).1) (fun foot => (base foot).val)
  normalSamples : Samples (fun beta label => (physicalFrame center beta label).2) (fun foot => normal (base foot).val)
  curvature : ShapeBound base normal 48

def OrderedSupport (center : PhysicalCenter) : Prop :=
  ∀ beta ∈ Icc (0 : ℝ) (Real.pi / 2), ∀ label ∈ Icc (-(Real.pi / 6)) (Real.pi / 6),
    ∀ otherBeta ∈ Icc (0 : ℝ) (Real.pi / 2), ∀ otherLabel ∈ Icc (-(Real.pi / 6)) (Real.pi / 6),
      let anchor := physicalFrame center beta label
      let chord := (physicalFrame center otherBeta otherLabel).1 - anchor.1
      chord ≠ 0 → 2 * |inner ℝ anchor.2 chord| < 49 * ‖chord‖ ^ 2

structure CenterFrame (dim : ℕ) (center : PhysicalCenter)
    (parametrize : Parametrization dim) (normal : AmbientField dim) : Prop extends NormalEmbedding 4 3 parametrize normal where
  image : range parametrize = PhysicalSignedTube.surface dim center
  pointSamples : Samples (physicalPoint center) (fun foot => (parametrize foot).val)
  invariantImage : invariant (PhysicalSignedTube.surface dim center)
  reflectedImage : sigma '' PhysicalSignedTube.surface dim center = PhysicalSignedTube.surface dim center
  rotatedNormal : ∀ rotation orthogonal point, point ∈ Round.inSpace (PhysicalSignedTube.surface dim center) →
    normal (act rotation orthogonal point) = act rotation orthogonal (normal point)
  reflectedNormal : ∀ point ∈ Round.inSpace (PhysicalSignedTube.surface dim center),
    normal (reflection dim point) = -reflection dim (normal point)
  sectionNormal : ∀ beta label, interior beta label → ∀ axis : Vec dim, ‖axis‖ = 1 →
    normal (Folded.meridianPoint axis (physicalPoint center beta label)) =
      Folded.meridianPoint axis (compactNormal (physicalPoint center) beta label)

def TransverseGraph {dim : ℕ} (base : Parametrization dim) (baseNormal : AmbientField dim)
    (parametrize : Parametrization dim) (normal : AmbientField dim) : Prop :=
  ∀ foot, ∃ height : ℝ, |height| ≤ 17 / 1000 ∧
    (parametrize foot).val = Round.normalPoint (base foot).val (baseNormal (base foot).val) height ∧
    3 / 4 ≤ inner ℝ (normal (parametrize foot).val)
      (Round.normalDirection (base foot).val (baseNormal (base foot).val) height)

def slab (dim : ℕ) := (univ : Set (Sphere (dim + 4))) ×ˢ Icc (-(1 / 1024 : ℝ)) (1 / 1024)

def FullRank {dim : ℕ} (parametrize : Parametrization dim) (normal : AmbientField dim) : Prop :=
  ∀ pair ∈ slab dim, Function.Injective (mfderiv ((𝓡 (dim + 4)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Vec (dim + 6))
    (PhysicalSignedTube.rayMap parametrize normal) pair)

end Cartan.PhysicalTubeTransfer
