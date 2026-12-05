import Cartan.Spec.cartan_physical_distance_graph_energy_comparison
import Cartan.Lib.GatedPhysicalFiberBounds
import Cartan.Lib.PhysicalDistanceEnergyIntegration
import Cartan.Lib.PhysicalDistanceSectionNormal

noncomputable section

open MeasureTheory

namespace Cartan.Proof

open PhysicalChamberForms PhysicalDistanceHomotopy PhysicalDistanceMassForms
  PhysicalTrialQuadrature PhysicalDistanceEnergyIntegration

theorem cartan_physical_distance_graph_energy_comparison : Cartan.Spec.cartan_physical_distance_graph_energy_comparison := by
  intro dim center normal dim_cases tube bounds model agrees estimates height gate
  have dim_ge : 2 ≤ dim := by omega
  let : NeZero dim := ⟨by omega⟩
  let value (point : ℝ × ℝ) := sectionHeight dim center height.val point.1 point.2
  let geom (point : ℝ × ℝ) := geometry dim center point.1 point.2
  let slope (point : ℝ × ℝ) := sectionJet dim center height.val point.1 point.2
  let mass (point : ℝ × ℝ) := (geom point).density * value point ^ 2
  let energy (point : ℝ × ℝ) := (geom point).density * quadratic (geom point).metric⁻¹ (slope point)
  let potential (point : ℝ × ℝ) := (geom point).density * ((geom point).potential * value point ^ 2)
  let graph (point : ℝ × ℝ) :=
    (physicalGeometry dim (displacedSection dim center height.val) point.1 point.2).density *
      distanceSquare dim center height.val point.1 point.2
  obtain ⟨cap, capNonneg, density⟩ := density_bounds dim_ge bounds
  have comparisons (point : ℝ × ℝ) (inside : point ∈ chamber) :
      (0 ≤ mass point ∧ mass point ≤ cap) ∧ (0 ≤ energy point ∧ energy point ≤ cap * 4) ∧
      (0 ≤ potential point ∧ potential point ≤ 4393 * mass point) ∧
      (0 ≤ graph point ∧ graph point ≤ (33 / 32) * ((1000 / 999 : ℝ) ^ 2 * energy point + 160 ^ 2 * mass point)) := by
    obtain ⟨denNonneg, denBound⟩ := density point.1 point.2 inside
    obtain ⟨potLower, potUpper, traceUpper⟩ := bounds.curvature point.1 point.2 inside
    have potBound : (geom point).potential ≤ 4393 := potUpper.trans (by split <;> norm_num)
    have traceBound : |(geom point).trace| ≤ 1 / 10 ^ 8 := traceUpper.trans (by split <;> norm_num)
    have small : |value point| ≤ 1 / 320000 := by
      have onSurface := (PhysicalDistanceSectionNormal.section_data tube inside).1
      have heightBound : 160 * |value point| ≤ 1 / 2000 := gate.1 _ onSurface
      linarith
    have squareBound : value point ^ 2 ≤ 1 := by
      simpa using sq_le_sq' (a := value point) (b := (1 : ℝ))
        (by linarith [(abs_le.mp small).1]) (by linarith [(abs_le.mp small).2])
    let curv := model.curv point.1 point.2
    let jet := model.jet center height.val point.1 point.2
    obtain ⟨fiberPot, fiberTraceEq, metricEq, graphEq⟩ := agrees point.1 point.2 inside
    obtain ⟨graphDensity, graphGauge⟩ := graphEq height (small.trans (by norm_num))
    have fiberBound : fiberPotential curv ≤ 4393 := fiberPot.le.trans potBound
    have gaugeBound : gaugeSquare curv jet ≤ (1 / 2000 : ℝ) ^ 2 :=
      graphGauge.ge.trans (gate.2 point.1 point.2 inside)
    obtain ⟨areaPos, gaugePos, slopeBound⟩ := GatedPhysicalFiberBounds.gated_bounds fiberBound small gaugeBound
    have fiberComparison := (estimates curv fiberBound (fiberTraceEq ▸ traceBound) jet small gaugeBound).2
    have normEq : ‖jet.2‖ ^ 2 = quadratic (geom point).metric⁻¹ (slope point) := metricEq _
    have graphProduct : graph point = (geom point).density * (areaRatio curv jet * gaugeSquare curv jet) := by
      dsimp only [graph]
      rw [graphDensity, graphGauge, mul_assoc]
    have potNonneg : 0 ≤ (geom point).potential := (Nat.cast_nonneg (α := ℝ) (dim + 4)).trans potLower
    refine ⟨⟨mul_nonneg denNonneg (sq_nonneg _),
      (mul_le_of_le_one_right denNonneg squareBound).trans denBound⟩, ?_, ?_, ?_⟩
    · change 0 ≤ (geom point).density * quadratic _ _ ∧ _ ≤ cap * 4
      dsimp only [energy]
      rw [← normEq]
      exact ⟨mul_nonneg denNonneg (sq_nonneg _), mul_le_mul denBound slopeBound (sq_nonneg _) capNonneg⟩
    · refine ⟨mul_nonneg denNonneg (mul_nonneg potNonneg (sq_nonneg _)), ?_⟩
      calc
        potential point ≤ (geom point).density * (4393 * value point ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right potBound (sq_nonneg _)) denNonneg
        _ = 4393 * mass point := by dsimp only [mass]; ring
    · rw [graphProduct]
      refine ⟨mul_nonneg denNonneg (mul_nonneg areaPos gaugePos), ?_⟩
      apply (mul_le_mul_of_nonneg_left fiberComparison denNonneg).trans_eq
      change _ * ((33 / 32) * ((1000 / 999 : ℝ) ^ 2 * ‖jet.2‖ ^ 2 + 160 ^ 2 * value point ^ 2)) = _
      rw [normEq]
      dsimp only [mass, energy]
      ring
  obtain ⟨massCont, energyCont⟩ := center_integrands_continuous tube bounds height
  have massInt : Integrable mass rectangle := integrable_of_chamber_bound massCont fun point inside =>
    (comparisons point inside).1
  have energyInt : Integrable energy rectangle := integrable_of_chamber_bound energyCont fun point inside =>
    (comparisons point inside).2.1
  have massEq : massPair height height = calibration dim * ∫ point, mass point ∂rectangle := by
    change _ = calibration dim * PhysicalTrialQuadrature.integral mass
    rw [PhysicalTrialQuadrature.integral_eq massInt]
    simp only [massPair, weightedIntegral, mass, geom, value, pow_two]
  have energyEq : gradientEnergy height = calibration dim * ∫ point, energy point ∂rectangle := by
    change _ = calibration dim * PhysicalTrialQuadrature.integral energy
    rw [PhysicalTrialQuadrature.integral_eq energyInt]
    rfl
  have calibrationNonneg : 0 ≤ calibration dim := by unfold calibration; split <;> positivity
  rw [massEq, energyEq]
  constructor
  · have comparison := chamber_le_integral (massInt.const_mul 4393) fun point inside =>
      (comparisons point inside).2.2.1
    calc
      potentialEnergy height ≤ calibration dim * ∫ point, 4393 * mass point ∂rectangle :=
        mul_le_mul_of_nonneg_left comparison calibrationNonneg
      _ = _ := by rw [integral_const_mul]; ring
  · have gradInt := energyInt.const_mul ((1000 / 999 : ℝ) ^ 2)
    have scaledMassInt := massInt.const_mul (160 ^ 2)
    have comparison := chamber_le_integral ((gradInt.add scaledMassInt).const_mul (33 / 32)) fun point inside =>
      (comparisons point inside).2.2.2
    calc
      distanceMass dim center height.val ≤ calibration dim * ∫ point, (33 / 32 : ℝ) *
          ((1000 / 999 : ℝ) ^ 2 * energy point + 160 ^ 2 * mass point) ∂rectangle :=
        mul_le_mul_of_nonneg_left comparison calibrationNonneg
      _ = _ := by
        rw [integral_const_mul, integral_add gradInt scaledMassInt, integral_const_mul, integral_const_mul]
        ring

end Cartan.Proof
