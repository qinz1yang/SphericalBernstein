import Cartan.Defs
import Cartan.Lib.SpectralFormIndex

noncomputable section

open Set
open scoped ContDiff

namespace Cartan.PhysicalChamberForms

def chamber : Set (ℝ × ℝ) := Ioo (0 : ℝ) (Real.pi / 2) ×ˢ Ioo (0 : ℝ) (Real.pi / 6)

abbrev geometry (dim : ℕ) (center : PhysicalCenter) := physicalGeometry dim (physicalPoint center)

def sourceDensity (dim : ℕ) (beta label : ℝ) :=
  Real.sin beta ^ 4 * Real.cos beta ^ (dim - 1) * Real.cos (3 * label)

def calibration (dim : ℕ) : ℝ := if dim = 4 then 16 * Real.pi ^ 4 else 8 * Real.pi ^ 5

structure ChamberBounds (dim : ℕ) (center : PhysicalCenter) : Prop where
  regular : ContinuousOn (fun pair : ℝ × ℝ => (geometry dim center pair.1 pair.2).density) chamber ∧
    ContinuousOn (fun pair : ℝ × ℝ => (geometry dim center pair.1 pair.2).metric⁻¹) chamber ∧
    ContinuousOn (fun pair : ℝ × ℝ => (geometry dim center pair.1 pair.2).potential) chamber
  comparison : ∃ lower upper : ℝ, 0 < lower ∧ 0 < upper ∧ ∀ beta label, interior beta label →
    let geom := geometry dim center beta label
    let density := sourceDensity dim beta label
    lower * density ≤ geom.density ∧ geom.density ≤ upper * density ∧ ∀ jet : Coords 2,
      let square := jet 0 ^ 2 + (jet 1 / Real.sin beta) ^ 2
      lower * square ≤ quadratic geom.metric⁻¹ jet ∧ quadratic geom.metric⁻¹ jet ≤ upper * square
  curvature : ∀ beta label, interior beta label → let geom := geometry dim center beta label
    (dim + 4 : ℕ) ≤ geom.potential ∧ geom.potential ≤ (if dim = 4 then 4393 else 1346) ∧
      |geom.trace| ≤ (if dim = 4 then 1 / 2500000000 else 1 / 10^8)
  volume : calibration dim * chamberIntegral (fun beta label => (geometry dim center beta label).density) ≤
    (if dim = 4 then 60 else 42)
  traceSquare : calibration dim * chamberIntegral (fun beta label => let geom := geometry dim center beta label
    geom.density * geom.trace ^ 2) < ((if dim = 4 then 4 else 3) / 10 ^ 12 : ℝ) ^ 2

def tests : Submodule ℝ (ℝ × ℝ → ℝ) :=
  Submodule.span ℝ {test | ContDiff ℝ ∞ test ∧ HasCompactSupport test ∧ tsupport test ⊆ chamber}

def form (dim : ℕ) (center : PhysicalCenter) (alpha shift : ℝ) (test : tests) : ℝ :=
  let height : Field ℝ := fun beta label => test.val (beta, label)
  chamberIntegral fun beta label =>
    let geom := geometry dim center beta label
    let jet : Coords 2 := fun axis => derivAxis axis height beta label
    geom.density * (quadratic geom.metric⁻¹ jet - (alpha * geom.potential + shift) * height beta label ^ 2)

def UpperCounts (dim : ℕ) (center : PhysicalCenter) : Prop :=
  Spectral.IndexAtMost (form dim center (257 / 255) 2) 2 ∧
    Spectral.IndexAtMost (form dim center (65 / 63) 0) 2

def LowerCounts (dim : ℕ) (center : PhysicalCenter) : Prop :=
  Spectral.HasNegativePlane (form dim center (255 / 257) (-2)) 2 ∧
    Spectral.HasNegativePlane (form dim center (63 / 65) 0) 2

end Cartan.PhysicalChamberForms
