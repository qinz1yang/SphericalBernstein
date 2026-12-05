import Cartan.Proof.physical_trace_mass_bounded_load

noncomputable section

open Set MeasureTheory

namespace Cartan.PhysicalEulerTestMass

open PhysicalDistanceHomotopy PhysicalDistanceSchauder PhysicalHessianEnergyCore
open PhysicalAreaChamberMeasure PhysicalTraceChamberMass

theorem exists_test_mass_functional {dim : ℕ} {center : PhysicalCenter}
    {normal : Vec (dim + 6) → Vec (dim + 6)} (dimension : dim = 4 ∨ dim = 6)
    (tube : PhysicalSignedTube.SignedTube dim center normal)
    (bounds : PhysicalChamberForms.ChamberBounds dim center) (target : TraceSpace dim center 0)
    {test : Height dim} (signed : SignedC2 dim center test) :
    ∃ functional : target.Carrier →L[ℝ] ℝ, ∀ value,
      functional value = massPair dim center (target.rep value) test := by
  letI : NeZero dim := ⟨by omega⟩
  letI := finite_measure bounds
  obtain ⟨load, represents, _, _⟩ :=
    Proof.physical_trace_mass_bounded_load dim center normal dimension tube bounds target
  let probe : Test dim center := ⟨test, signed⟩
  let linear := load.flip probe
  have linear_eq (value : target.Carrier) : linear value = massPair dim center (target.rep value) test :=
    represents value (target.rep value) (fun _ _ => rfl) probe
  obtain ⟨constant, positive, control⟩ := target.extensionBound
  have testGood := sample_bounded tube signed.regular.continuous
  obtain ⟨testBound, testBoundAt⟩ := testGood.bound
  refine ⟨linear.mkContinuous (constant * testBound * (measure dim center).real univ) ?_, linear_eq⟩
  intro value
  have valueGood := sample_bounded tube (contDiffOn_univ.mp (control value).regular).continuous
  have valueBound (site : Site) : ‖sample dim center (target.rep value) site‖ ≤ constant * ‖value‖ := by
    let point := Polar.sectionPoint dim (physicalPoint center site.val.1 site.val.2)
    change ‖target.rep value point‖ ≤ _
    simpa only [norm_iteratedFDeriv_zero] using (control value).bounded 0 (by decide) point (mem_univ _)
  have productBound (site : Site) : ‖sample dim center (target.rep value) site * sample dim center test site‖ ≤
      constant * ‖value‖ * testBound := by
    rw [norm_mul]
    exact mul_le_mul (valueBound site) (testBoundAt site) (norm_nonneg _) (mul_nonneg positive.le (norm_nonneg _))
  rw [linear_eq, PhysicalTraceChamberMass.mass_integral bounds _ _ valueGood testGood]
  calc
    _ ≤ (constant * ‖value‖ * testBound) * (measure dim center).real univ :=
      norm_integral_le_of_norm_le_const (ae_of_all _ productBound)
    _ = _ := by ring

end Cartan.PhysicalEulerTestMass
