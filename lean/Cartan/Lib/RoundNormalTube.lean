import Cartan.Lib.RoundPatchCalculus

noncomputable section

open Set Manifold
open scoped ContDiff InnerProductSpace Manifold

namespace Cartan.Round

abbrev Embedding {dim : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Space dim) M]
    (map : M → Cartan.Sphere (dim + 1)) := IsSmoothEmbedding 𝓘(ℝ, Space dim) (𝓡 (dim + 1)) ∞ map

def tubeRegion {dim : ℕ} (surface : Set (Cartan.Sphere (dim + 1)))
    (normal : Space (dim + 2) → Space (dim + 2)) (radius : ℝ) : Set (Cartan.Sphere (dim + 1)) :=
  {target | ∃ point ∈ inSpace surface, ∃ angle : ℝ, |angle| < radius ∧
    target.val = normalPoint point (normal point) angle}

def TubeCoordinates {dim : ℕ} (surface : Set (Cartan.Sphere (dim + 1)))
    (normal : Space (dim + 2) → Space (dim + 2)) (radius : ℝ) : Prop :=
  let region := tubeRegion surface normal radius
  IsOpen region ∧ ∃ (foot : Cartan.Sphere (dim + 1) → Space (dim + 2)) (distance : Cartan.Sphere (dim + 1) → ℝ),
    ContMDiffOn (𝓡 (dim + 1)) 𝓘(ℝ, Space (dim + 2)) ∞ foot region ∧
    ContMDiffOn (𝓡 (dim + 1)) 𝓘(ℝ, ℝ) ∞ distance region ∧
    ∀ point ∈ inSpace surface, ∀ angle : ℝ, |angle| < radius → ∀ target : Cartan.Sphere (dim + 1),
      target.val = normalPoint point (normal point) angle → foot target = point ∧ distance target = angle

def AmbientGraph {dim : ℕ} (surface : Set (Cartan.Sphere (dim + 1)))
    (normal : Space (dim + 2) → Space (dim + 2)) (radius : ℝ) : Prop :=
  ∀ height : Space (dim + 2) → ℝ, SmoothAlong dim (inSpace surface) height →
    (∀ point ∈ inSpace surface, |height point| < radius) →
    ∃ map : Diffeomorph (𝓡 (dim + 1)) (𝓡 (dim + 1)) (Cartan.Sphere (dim + 1)) (Cartan.Sphere (dim + 1)) ∞,
      (∀ point ∈ surface, (map point).val = normalPoint point.val (normal point.val) (height point.val)) ∧
      map '' surface = graph surface normal height

def graphChart {dim amb : ℕ} (chart normal : Space dim → Space amb) (height : Space dim → ℝ)
    (base : Space dim) := normalPoint (chart base) (normal base) (height base)

def graphNormal {dim amb : ℕ} (chart normal : Space dim → Space amb) (height : Space dim → ℝ)
    (base : Space dim) : Space amb :=
  let ray := normalDirection (chart base) (normal base) (height base)
  let projected := ray - tangentPart (graphChart chart normal height) base ray
  ‖projected‖⁻¹ • projected

def graphTrace {dim amb : ℕ} (chart normal : Space dim → Space amb) (height : Space dim → ℝ)
    (base : Space dim) := mean (graphChart chart normal height) base (graphNormal chart normal height base)

def graphSymbol {dim amb : ℕ} (chart normal : Space dim → Space amb) (height : Space dim → ℝ)
    (base : Space dim) : Square dim :=
  let ray := normalDirection (chart base) (normal base) (height base)
  ⟪graphNormal chart normal height base, ray⟫_ℝ • (metric (graphChart chart normal height) base)⁻¹

def EllipticGraphAt {dim amb : ℕ} (chart normal : Space dim → Space amb) (base : Space dim) (radius : ℝ) : Prop :=
  ∀ height : Space dim → ℝ, ContDiffAt ℝ ∞ height base → |height base| < radius →
    (graphSymbol chart normal height base).PosDef ∧
    ∀ other : Space dim → ℝ, ContDiffAt ℝ ∞ other base → height base = other base →
      fderiv ℝ height base = fderiv ℝ other base →
      graphTrace chart normal height base - graphTrace chart normal other base =
        ∑ row, ∑ col, graphSymbol chart normal height base row col *
          (second height base row col - second other base row col)

end Cartan.Round
