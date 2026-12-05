import Cartan.Lib.PhysicalDistanceMassForms
import Cartan.Lib.PhysicalSchauderAtlas

noncomputable section

open MeasureTheory
open scoped ContDiff

namespace Cartan.PhysicalHessianEnergyCore

open PhysicalDistanceHomotopy PhysicalDistanceSchauder

abbrev Test (dim : ℕ) (center : PhysicalCenter) := PhysicalDistanceMassForms.SignedHeight dim center

abbrev Form (Space : Type*) [AddCommGroup Space] [Module ℝ Space] :=
  Space →ₗ[ℝ] Space →ₗ[ℝ] ℝ

abbrev CenterAtlas (dim : ℕ) (center : PhysicalCenter) :=
  PhysicalSchauderAtlas.Atlas (dim + 4) (dim + 6) (centerSet dim center)

def energySq {dim : ℕ} {center : PhysicalCenter} (field : Test dim center) : ℝ :=
  PhysicalDistanceMassForms.gradientEnergy field + massPair dim center field.val field.val

def asTest {dim : ℕ} {center : PhysicalCenter} (strong : TraceSpace dim center 2)
    (field : strong.Carrier) : Test dim center :=
  ⟨strong.rep field, by
    obtain ⟨constant, _, bound⟩ := strong.extensionBound
    exact ⟨contDiffOn_univ.mp (bound field).regular, (strong.signed field).1, (strong.signed field).2⟩⟩

@[simp] theorem asTest_val {dim : ℕ} {center : PhysicalCenter} (strong : TraceSpace dim center 2)
    (field : strong.Carrier) : (asTest strong field).val = strong.rep field := rfl

def EnergyCauchy {Space : Type*} [Sub Space] (energy : Space → ℝ) (sequence : ℕ → Space) : Prop :=
  ∀ tolerance : ℝ, 0 < tolerance → ∃ start : ℕ, ∀ first ≥ start, ∀ second ≥ start,
    energy (sequence first - sequence second) < tolerance

def EnergyLimit {Space : Type*} [Sub Space] (energy : Space → ℝ) (sequence : ℕ → Space)
    (value : Space) : Prop :=
  Filter.Tendsto (fun index => energy (sequence index - value)) Filter.atTop (nhds 0)

open PhysicalSchauderAtlas (ball)

def ballEnergy {dim : ℕ} (radius : ℝ) (field : Vec dim → ℝ) : ℝ :=
  ∫ point in ball dim radius, field point ^ 2 + ‖gradient field point‖ ^ 2

structure AtlasEnergy {dim : ℕ} {center : PhysicalCenter} (atlas : CenterAtlas dim center) : Prop where
  nonneg : ∀ field : Test dim center, 0 ≤ energySq field
  detects : ∀ field : Test dim center, energySq field = 0 → Set.EqOn field.val 0 (centerSet dim center)
  restriction : ∀ index, ∃ bound : ℝ, 0 < bound ∧ ∀ field : Test dim center,
    ballEnergy 2 (field.val ∘ (atlas.patch index).chart) ≤ bound * energySq field
  cover : ∃ bound : ℝ, 0 < bound ∧ ∀ field : Test dim center,
    energySq field ≤ bound * ∑ index, ballEnergy 1 (field.val ∘ (atlas.patch index).chart)

def MassDual {dim : ℕ} {center : PhysicalCenter} (target : TraceSpace dim center 0) : Prop :=
  ∃ load : target.Carrier →ₗ[ℝ] Test dim center →ₗ[ℝ] ℝ, Function.Injective load ∧
    (∀ value, ∃ bound : ℝ, 0 ≤ bound ∧ ∀ test, (load value test) ^ 2 ≤ bound * energySq test) ∧
    ∀ value field, Set.EqOn (target.rep value) field (centerSet dim center) → ∀ test,
      load value test = massPair dim center field test.val

structure ShiftedForm {dim : ℕ} {center : PhysicalCenter} (height : Height dim) (shift : ℝ)
    (form : Form (Test dim center)) : Prop where
  symmetric : ∀ first second, form first second = form second first
  bounds : ∃ lower upper : ℝ, 0 < lower ∧ 0 < upper ∧ ∀ field,
    lower * energySq field ≤ form field field ∧ form field field ≤ upper * energySq field
  variation : ∀ direction test : Test dim center,
    HasDerivAt (fun step : ℝ => firstArea dim center (height + step • direction.val) test.val)
      (form direction test - shift * massPair dim center direction.val test.val) 0

structure BallCoefficients (dim : ℕ) where
  principal : Vec dim → Vec dim →L[ℝ] Vec dim
  potential : Vec dim → ℝ
  weight : Vec dim → ℝ
  symmetric : ∀ point ∈ ball dim 2, ∀ first second,
    inner ℝ (principal point first) second = inner ℝ first (principal point second)
  elliptic : ∃ lower upper : ℝ, 0 < lower ∧ ∀ point ∈ ball dim 2, ∀ vector,
    lower * ‖vector‖ ^ 2 ≤ inner ℝ (principal point vector) vector ∧
      inner ℝ (principal point vector) vector ≤ upper * ‖vector‖ ^ 2
  regular : ∃ bound : ℝ,
    EllipticRegularity.HolderJetBound (ball dim 2) 1 (1 / 8) bound principal ∧
    EllipticRegularity.HolderJetBound (ball dim 2) 0 (1 / 8) bound potential ∧
    EllipticRegularity.HolderJetBound (ball dim 2) 0 (1 / 8) bound weight

def BallCoefficients.action {dim : ℕ} (coeff : BallCoefficients dim)
    (field probe : Vec dim → ℝ) : ℝ :=
  ∫ point in ball dim 2, inner ℝ (coeff.principal point (gradient field point)) (gradient probe point) +
    coeff.potential point * field point * probe point

def ballLoad {dim : ℕ} (rhs probe : Vec dim → ℝ) : ℝ :=
  ∫ point in ball dim 2, rhs point * probe point

def BallProbe {dim : ℕ} (probe : Vec dim → ℝ) : Prop :=
  ContDiff ℝ ∞ probe ∧ HasCompactSupport probe ∧ tsupport probe ⊆ ball dim 2

def Localizes {dim : ℕ} {center : PhysicalCenter} (atlas : CenterAtlas dim center)
    (form : Form (Test dim center)) : Prop :=
  ∀ index, ∃ coeff : BallCoefficients (dim + 4), ∀ probe, BallProbe probe →
    ∃ test : Test dim center,
      (∀ direction, form direction test = coeff.action (direction.val ∘ (atlas.patch index).chart) probe) ∧
      ∀ field, SignedTrace dim center field → HasHolderTrace dim center 0 field →
        massPair dim center field test.val =
          ballLoad (fun point => coeff.weight point * field ((atlas.patch index).chart point)) probe

end Cartan.PhysicalHessianEnergyCore
