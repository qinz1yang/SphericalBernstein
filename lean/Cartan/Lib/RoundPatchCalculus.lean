import Cartan.Defs

noncomputable section

open Set MeasureTheory
open scoped ContDiff InnerProductSpace Matrix

namespace Cartan.Round

abbrev Space (dim : ℕ) := EuclideanSpace ℝ (Fin dim)

abbrev smoothOrder : ℕ∞ω := ∞

def axis {dim : ℕ} (index : Fin dim) : Space dim := EuclideanSpace.single index 1

def first {dim : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (field : Space dim → E) (point : Space dim) (index : Fin dim) : E :=
  fderiv ℝ field point (axis index)

def second {dim : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (field : Space dim → E) (point : Space dim) (row col : Fin dim) : E :=
  first (fun base => first field base col) point row

abbrev Square (dim : ℕ) := Matrix (Fin dim) (Fin dim) ℝ

def metric {dim amb : ℕ} (chart : Space dim → Space amb) (base : Space dim) : Square dim :=
  fun row col => ⟪first chart base row, first chart base col⟫_ℝ

def secondForm {dim amb : ℕ} (chart : Space dim → Space amb) (base : Space dim)
    (normal : Space amb) : Square dim := fun row col => ⟪second chart base row col, normal⟫_ℝ

def shape {dim amb : ℕ} (chart : Space dim → Space amb) (base : Space dim)
    (normal : Space amb) : Square dim := (metric chart base)⁻¹ * secondForm chart base normal

def mean {dim amb : ℕ} (chart : Space dim → Space amb) (base : Space dim)
    (normal : Space amb) : ℝ := (shape chart base normal).trace

def tangentCoeffs {dim amb : ℕ} (chart : Space dim → Space amb) (base : Space dim)
    (vector : Space amb) : Fin dim → ℝ :=
  (metric chart base)⁻¹.mulVec (fun col => ⟪first chart base col, vector⟫_ℝ)

def tangentPart {dim amb : ℕ} (chart : Space dim → Space amb) (base : Space dim)
    (vector : Space amb) : Space amb :=
  ∑ index, tangentCoeffs chart base vector index • first chart base index

def laplace {dim amb : ℕ} (chart : Space dim → Space amb) (base : Space dim)
    (height : Space dim → ℝ) : ℝ :=
  ∑ row, ∑ col, (metric chart base)⁻¹ row col * (second height base row col -
    ∑ index, tangentCoeffs chart base (second chart base row col) index * first height base index)

def jacobi {dim amb : ℕ} (chart : Space dim → Space amb) (base : Space dim)
    (normal : Space amb) (height : Space dim → ℝ) : ℝ :=
  let operator := shape chart base normal
  laplace chart base height + ((operator * operator).trace + dim) * height base

def inSpace {dim : ℕ} (surface : Set (Cartan.Sphere (dim + 1))) : Set (Space (dim + 2)) :=
  Subtype.val '' surface

def ParametrizesOn {dim amb : ℕ} (surface : Set (Space amb)) (chart : Space dim → Space amb)
    (domain : Set (Space dim)) : Prop :=
  IsOpen domain ∧ ContDiffOn ℝ ∞ chart domain ∧
    (∀ base ∈ domain, Function.Injective (fderiv ℝ chart base)) ∧
    Topology.IsEmbedding (fun base : domain => chart base) ∧
    ∃ neighborhood : Set (Space amb), IsOpen neighborhood ∧ chart '' domain = surface ∩ neighborhood

structure Patch (dim amb : ℕ) where
  chart : Space dim → Space amb
  base : Space dim

def Patch.At {dim amb : ℕ} (patch : Patch dim amb) (surface : Set (Space amb)) (point : Space amb) : Prop :=
  patch.chart patch.base = point ∧ ∃ domain, patch.base ∈ domain ∧ ParametrizesOn surface patch.chart domain

def Regular (dim : ℕ) {amb : ℕ} (surface : Set (Space amb)) : Prop :=
  ∀ point ∈ surface, ∃ patch : Patch dim amb, patch.At surface point

def ClosedSurface (dim : ℕ) (surface : Set (Cartan.Sphere (dim + 1))) : Prop :=
  surface.Nonempty ∧ IsCompact surface ∧ Regular dim (inSpace surface)

def SmoothAlong (dim : ℕ) {amb : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (surface : Set (Space amb)) (field : Space amb → E) : Prop :=
  ∀ (point : Space amb) (patch : Patch dim amb), patch.At surface point →
    ContDiffAt ℝ ∞ (field ∘ patch.chart) patch.base

def NormalAt {dim amb : ℕ} (patch : Patch dim amb) (normal : Space amb) : Prop :=
  ‖normal‖ = 1 ∧ ⟪patch.chart patch.base, normal⟫_ℝ = 0 ∧
    ∀ index, ⟪first patch.chart patch.base index, normal⟫_ℝ = 0

def UnitNormal (dim : ℕ) {amb : ℕ} (surface : Set (Space amb)) (normal : Space amb → Space amb) : Prop :=
  SmoothAlong dim surface normal ∧ ∀ point (patch : Patch dim amb), patch.At surface point →
    NormalAt patch (normal point)

def Minimal (dim : ℕ) {amb : ℕ} (surface : Set (Space amb)) : Prop :=
  ∀ point (patch : Patch dim amb), patch.At surface point → ∀ normal, NormalAt patch normal →
    mean patch.chart patch.base normal = 0

def StationarityCriterion : Prop :=
  ∀ (dim : ℕ) (surface : Set (Cartan.Sphere (dim + 5))), ClosedSurface (dim + 4) surface →
    (Cartan.stationary surface ↔ Minimal (dim + 4) (inSpace surface))

def patchAt (dim : ℕ) {amb : ℕ} (surface : Set (Space amb)) (point : Space amb) : Patch dim amb :=
  open Classical in
  if existsPatch : ∃ patch : Patch dim amb, patch.At surface point then existsPatch.choose else ⟨0, 0⟩

def normalPoint {amb : ℕ} (point normal : Space amb) (height : ℝ) : Space amb :=
  Real.cos height • point + Real.sin height • normal

def normalDirection {amb : ℕ} (point normal : Space amb) (height : ℝ) : Space amb :=
  -(Real.sin height) • point + Real.cos height • normal

def graph {dim : ℕ} (surface : Set (Cartan.Sphere (dim + 1))) (normal : Space (dim + 2) → Space (dim + 2))
    (height : Space (dim + 2) → ℝ) : Set (Cartan.Sphere (dim + 1)) :=
  Subtype.val ⁻¹' ((fun point => normalPoint point (normal point) (height point)) '' inSpace surface)

def normalArea {dim : ℕ} (surface : Set (Cartan.Sphere (dim + 5)))
    (normal : Space (dim + 6) → Space (dim + 6)) (speed : Space (dim + 6) → ℝ) (time : ℝ) : ℝ :=
  (Cartan.area (graph surface normal (fun point => time * speed point))).toReal

def firstVariation {dim : ℕ} (surface : Set (Cartan.Sphere (dim + 5)))
    (normal : Space (dim + 6) → Space (dim + 6)) (speed : Space (dim + 6) → ℝ) : ℝ :=
  -∫ point in surface, (let patch := patchAt (dim + 4) (inSpace surface) point.val
                        speed point.val * mean patch.chart patch.base (normal point.val)) ∂μH[(dim : ℝ) + 4]

def jacobiVariation {dim : ℕ} (surface : Set (Cartan.Sphere (dim + 5)))
    (normal : Space (dim + 6) → Space (dim + 6)) (speed : Space (dim + 6) → ℝ) : ℝ :=
  -∫ point in surface, (let patch := patchAt (dim + 4) (inSpace surface) point.val
                        speed point.val * jacobi patch.chart patch.base (normal point.val) (speed ∘ patch.chart))
    ∂μH[(dim : ℝ) + 4]

end Cartan.Round
