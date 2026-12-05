import Cartan.Lib.PhysicalDistanceHomotopy
import Cartan.Lib.EllipticInteriorRegularity

noncomputable section

namespace Cartan.PhysicalDistanceSchauder

open PhysicalDistanceHomotopy

abbrev centerSet (dim : ℕ) (center : PhysicalCenter) :=
  Round.inSpace (PhysicalSignedTube.surface dim center)

def SignedTrace (dim : ℕ) (center : PhysicalCenter) (field : Height dim) : Prop :=
  (∀ rotation orthogonal point, point ∈ centerSet dim center →
    field (act rotation orthogonal point) = field point) ∧
  ∀ point ∈ centerSet dim center, field (reflection dim point) = -field point

abbrev jetBound (dim order : ℕ) (bound : ℝ) (field : Height dim) :=
  EllipticRegularity.HolderJetBound (dim := dim + 6) Set.univ order (1 / 8) bound field

def HasHolderTrace (dim : ℕ) (center : PhysicalCenter) (order : ℕ) (field : Height dim) : Prop :=
  ∃ representative bound, Set.EqOn representative field (centerSet dim center) ∧
    jetBound dim order bound representative

structure TraceSpace (dim : ℕ) (center : PhysicalCenter) (order : ℕ) where
  Carrier : Type
  [normedGroup : NormedAddCommGroup Carrier]
  [normedSpace : NormedSpace ℝ Carrier]
  [complete : CompleteSpace Carrier]
  rep : Carrier →ₗ[ℝ] Height dim
  signed : ∀ field, SignedTrace dim center (rep field)
  faithful : ∀ field, Set.EqOn (rep field) 0 (centerSet dim center) → field = 0
  extensionBound : ∃ constant : ℝ, 0 < constant ∧ ∀ field,
    jetBound dim order (constant * ‖field‖) (rep field)
  traceBound : ∃ constant : ℝ, 0 < constant ∧ ∀ field bound, SignedTrace dim center field →
    jetBound dim order bound field → ∃ value : Carrier,
      Set.EqOn (rep value) field (centerSet dim center) ∧ ‖value‖ ≤ constant * bound

attribute [instance] TraceSpace.normedGroup TraceSpace.normedSpace TraceSpace.complete

theorem TraceSpace.firstJetBound {dim : ℕ} {center : PhysicalCenter}
    (strong : TraceSpace dim center 2) : ∃ constant : ℝ, 0 < constant ∧ ∀ field point,
      |strong.rep field point| ≤ constant * ‖field‖ ∧
      ‖fderiv ℝ (strong.rep field) point‖ ≤ constant * ‖field‖ := by
  obtain ⟨constant, positive, control⟩ := strong.extensionBound
  refine ⟨constant, positive, fun field point => ⟨?_, ?_⟩⟩
  · simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using
      (control field).bounded 0 (by decide) point (Set.mem_univ _)
  · simpa only [norm_iteratedFDeriv_one] using
      (control field).bounded 1 (by decide) point (Set.mem_univ _)

def massPair (dim : ℕ) (center : PhysicalCenter) (field test : Height dim) : ℝ :=
  PhysicalChamberForms.calibration dim * chamberIntegral fun beta label =>
    (PhysicalChamberForms.geometry dim center beta label).density *
      sectionHeight dim center field beta label * sectionHeight dim center test beta label

def RepresentsEulerValue (dim : ℕ) (center : PhysicalCenter) (time : ℝ)
    (height residual : Height dim) : Prop :=
  ∀ test, SignedC2 dim center test →
    HasDerivAt (fun step : ℝ => graphArea dim center (height + step • test))
      (massPair dim center residual test + (1 - time) * firstArea dim center 0 test) 0

def RepresentsHessian {dim : ℕ} {center : PhysicalCenter} (height : Height dim)
    (strong : TraceSpace dim center 2) (target : TraceSpace dim center 0)
    (linearization : strong.Carrier →L[ℝ] target.Carrier) : Prop :=
  ∀ direction test, SignedC2 dim center test →
    HasDerivAt (fun step : ℝ => firstArea dim center (height + step • strong.rep direction) test)
      (massPair dim center (target.rep (linearization direction)) test) 0

end Cartan.PhysicalDistanceSchauder
