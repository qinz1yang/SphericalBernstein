import Cartan.Lib.PhysicalDistanceHomotopy

noncomputable section

open scoped ContDiff BigOperators

namespace Cartan.PhysicalDistanceMassForms

open PhysicalDistanceHomotopy

def signedHeights (dim : ℕ) (center : PhysicalCenter) : Submodule ℝ (Height dim) where
  carrier := {height | SignedC2 dim center height}
  zero_mem' := ⟨contDiff_const, by simp, by simp⟩
  add_mem' := by
    intro first second hfirst hsecond
    change SignedC2 dim center first at hfirst
    change SignedC2 dim center second at hsecond
    exact ⟨hfirst.regular.add hsecond.regular,
      fun rotation orthogonal point hp => by
        simp only [Pi.add_apply, hfirst.rotated rotation orthogonal point hp,
          hsecond.rotated rotation orthogonal point hp],
      fun point hp => by
        simp only [Pi.add_apply, hfirst.reflected point hp, hsecond.reflected point hp, neg_add]⟩
  smul_mem' := by
    intro scalar height hheight
    change SignedC2 dim center height at hheight
    exact ⟨contDiff_const.smul hheight.regular,
      fun rotation orthogonal point hp => by
        simp only [Pi.smul_apply, hheight.rotated rotation orthogonal point hp],
      fun point hp => by simp only [Pi.smul_apply, hheight.reflected point hp, smul_neg]⟩

abbrev SignedHeight (dim : ℕ) (center : PhysicalCenter) := ↥(signedHeights dim center)

def sectionJet (dim : ℕ) (center : PhysicalCenter) (height : Height dim)
    (beta label : ℝ) : Coords 2 :=
  fun axis => derivAxis axis (sectionHeight dim center height) beta label

def weightedIntegral (dim : ℕ) (center : PhysicalCenter) (field : Field ℝ) : ℝ :=
  PhysicalChamberForms.calibration dim * chamberIntegral (fun beta label =>
    (PhysicalChamberForms.geometry dim center beta label).density * field beta label)

def gradientEnergy {dim : ℕ} {center : PhysicalCenter} (height : SignedHeight dim center) : ℝ :=
  weightedIntegral dim center fun beta label =>
    quadratic (PhysicalChamberForms.geometry dim center beta label).metric⁻¹
      (sectionJet dim center height.val beta label)

def potentialEnergy {dim : ℕ} {center : PhysicalCenter} (height : SignedHeight dim center) : ℝ :=
  weightedIntegral dim center fun beta label =>
    (PhysicalChamberForms.geometry dim center beta label).potential *
      sectionHeight dim center height.val beta label ^ 2

def massPair {dim : ℕ} {center : PhysicalCenter} (left right : SignedHeight dim center) : ℝ :=
  weightedIntegral dim center fun beta label =>
    sectionHeight dim center left.val beta label * sectionHeight dim center right.val beta label

def traceLoad {dim : ℕ} {center : PhysicalCenter} (height : SignedHeight dim center) : ℝ :=
  weightedIntegral dim center fun beta label =>
    (PhysicalChamberForms.geometry dim center beta label).trace *
      sectionHeight dim center height.val beta label

def traceBound (dim : ℕ) : ℝ := (if dim = 4 then 4 else 3) / 10 ^ 12

abbrev Slope (size : ℕ) := EuclideanSpace ℝ (Fin size)
abbrev Jet (size : ℕ) := ℝ × Slope size

def parallelFactor {size : ℕ} (curv : Fin size → ℝ) (height : ℝ) (index : Fin size) : ℝ :=
  Real.cos height - curv index * Real.sin height

def parallelSlopeSquare {size : ℕ} (curv : Fin size → ℝ) (jet : Jet size) : ℝ :=
  ∑ index, (jet.2.ofLp index / parallelFactor curv jet.1 index) ^ 2

def areaRatio {size : ℕ} (curv : Fin size → ℝ) (jet : Jet size) : ℝ :=
  (∏ index, parallelFactor curv jet.1 index) * Real.sqrt (1 + parallelSlopeSquare curv jet)

def gaugeSquare {size : ℕ} (curv : Fin size → ℝ) (jet : Jet size) : ℝ :=
  parallelSlopeSquare curv jet / (1 + parallelSlopeSquare curv jet) + (160 * jet.1) ^ 2

def fiberPotential {size : ℕ} (curv : Fin size → ℝ) : ℝ :=
  (size : ℝ) + ∑ index, curv index ^ 2

def fiberTrace {size : ℕ} (curv : Fin size → ℝ) : ℝ := ∑ index, curv index

structure FiberModel (dim : ℕ) where
  curv : Field (Fin (dim + 4) → ℝ)
  liftSlope : Field (Coords 2 →ₗ[ℝ] Slope (dim + 4))

def FiberModel.jet {dim : ℕ} (model : FiberModel dim) (center : PhysicalCenter)
    (height : Height dim) (beta label : ℝ) : Jet (dim + 4) :=
  (sectionHeight dim center height beta label,
    model.liftSlope beta label (sectionJet dim center height beta label))

def ModelAgrees {dim : ℕ} (model : FiberModel dim) (center : PhysicalCenter) : Prop :=
  ∀ beta label, interior beta label →
    let geom := PhysicalChamberForms.geometry dim center beta label
    let curv := model.curv beta label
    fiberPotential curv = geom.potential ∧ fiberTrace curv = geom.trace ∧
    (∀ slope, ‖model.liftSlope beta label slope‖ ^ 2 = quadratic geom.metric⁻¹ slope) ∧
    ∀ height : SignedHeight dim center,
      |sectionHeight dim center height.val beta label| ≤ 1 / 100000 →
      let jet := model.jet center height.val beta label
      (physicalGeometry dim (displacedSection dim center height.val) beta label).density =
        geom.density * areaRatio curv jet ∧
      distanceSquare dim center height.val beta label = gaugeSquare curv jet

def HasFiberEstimates (size : ℕ) : Prop :=
  ∀ curv : Fin size → ℝ, fiberPotential curv ≤ 4393 → |fiberTrace curv| ≤ 1 / 10 ^ 8 →
    ∀ jet : Jet size, |jet.1| ≤ 1 / 320000 → gaugeSquare curv jet ≤ (1 / 2000 : ℝ) ^ 2 →
      (∀ scale : ℝ, scale ∈ Set.Icc 0 1 → ∀ direction : Jet size,
        |iteratedFDeriv ℝ 2 (areaRatio curv) (scale • jet) ![direction, direction] -
          (‖direction.2‖ ^ 2 - fiberPotential curv * direction.1 ^ 2)| ≤
        (15 * scale / 1995 + (fiberTrace curv) ^ 2 / fiberPotential curv) *
          (‖direction.2‖ ^ 2 + fiberPotential curv * direction.1 ^ 2)) ∧
      areaRatio curv jet * gaugeSquare curv jet ≤
        (33 / 32) * ((1000 / 999 : ℝ) ^ 2 * ‖jet.2‖ ^ 2 + 160 ^ 2 * jet.1 ^ 2)

end Cartan.PhysicalDistanceMassForms
