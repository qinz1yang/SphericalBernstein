import Cartan.Spec.physical_gated_chamber_graph_area_cap
import Cartan.Proof.cartan_physical_distance_fiber_coordinates
import Cartan.Proof.physical_displaced_density_integrable_on_chamber
import Cartan.Lib.PhysicalParallelGateEstimates
import Cartan.Lib.PhysicalAreaChamberMeasure
import Cartan.Lib.PhysicalHeightSection

open Set MeasureTheory
open scoped BigOperators

namespace Cartan.Proof

open PhysicalDistanceHomotopy PhysicalDistanceMassForms PhysicalChamberForms
open PhysicalParallelGateEstimates PhysicalAreaChamberMeasure

private theorem gatedAreaRatio_le {size : ℕ} {curv : Fin size → ℝ} {jet : Jet size}
    (sizeBound : size ≤ 10) (potential : fiberPotential curv ≤ 4393)
    (short : |jet.1| ≤ 1 / 320000) (gate : gaugeSquare curv jet ≤ (1 / 2000 : ℝ) ^ 2) :
    areaRatio curv jet ≤ 33 / 32 := by
  have jacobian : (∏ slot, parallelFactor curv jet.1 slot) ≤ (1001 / 1000 : ℝ) ^ 10 := calc
    _ ≤ ∏ _ : Fin size, (1001 / 1000 : ℝ) := Finset.prod_le_prod₀
      (fun slot _ => (by norm_num : (0 : ℝ) ≤ 999 / 1000).trans
        (factor_bounds potential short slot).1)
      (fun slot _ => (factor_bounds potential short slot).2)
    _ ≤ _ := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      gcongr <;> norm_num
  have rootBound : √(1 + parallelSlopeSquare curv jet) ≤ 1001 / 1000 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · norm_num
    · linarith only [(normalized_gate potential short gate).1]
  exact (mul_le_mul jacobian rootBound (Real.sqrt_nonneg _) (by norm_num)).trans (by norm_num)

theorem physical_gated_chamber_graph_area_cap :
    Cartan.Spec.physical_gated_chamber_graph_area_cap := by
  intro dim center normal height row tube bounds signed gate
  letI : NeZero dim := ⟨by omega⟩
  have sizeBound : dim + 4 ≤ 10 := by omega
  obtain ⟨model, agrees⟩ := cartan_physical_distance_fiber_coordinates dim center normal row tube bounds
  let signedHeight : SignedHeight dim center := ⟨height, signed⟩
  let displaced : Field ℝ := fun beta label =>
    (physicalGeometry dim (displacedSection dim center height) beta label).density
  let original : Field ℝ := fun beta label => (geometry dim center beta label).density
  obtain ⟨upper, densityBound⟩ := density_bounds bounds
  have pointwise (site : Site) : restrictField displaced site ≤ (33 / 32 : ℝ) * restrictField original site := by
    have inside : interior site.1.1 site.1.2 := site.2
    have member := PhysicalHeightSection.section_mem tube
      ⟨inside.1.1.le, inside.1.2.le⟩ ⟨by linarith [inside.2.1, Real.pi_pos], inside.2.2.le⟩
    have short : |sectionHeight dim center height site.1.1 site.1.2| ≤ 1 / 320000 := by
      have heightBound := gate.1 _ member
      change 160 * |sectionHeight dim center height site.1.1 site.1.2| ≤ _ at heightBound
      linarith
    obtain ⟨potentialEq, _, _, graph⟩ := agrees site.1.1 site.1.2 inside
    have potential : fiberPotential (model.curv site.1.1 site.1.2) ≤ 4393 := by
      rw [potentialEq]
      exact (bounds.curvature _ _ inside).2.1.trans (by split <;> norm_num)
    obtain ⟨densityEq, gaugeEq⟩ := graph signedHeight (short.trans (by norm_num))
    have fiberGate := gate.2 _ _ inside
    change distanceSquare dim center signedHeight.val site.1.1 site.1.2 ≤ _ at fiberGate
    rw [gaugeEq] at fiberGate
    rw [show restrictField displaced site = _ from densityEq, mul_comm (33 / 32 : ℝ)]
    exact mul_le_mul_of_nonneg_left (gatedAreaRatio_le sizeBound potential short fiberGate) (densityBound site).1
  have displacedFinite : Integrable (restrictField displaced) baseMeasure :=
    (integrableOn_iff_comap_subtypeVal chamber_measurable).mp
      (physical_displaced_density_integrable_on_chamber dim center normal row tube bounds height signed.regular)
  have originalFinite : Integrable (restrictField original) baseMeasure := by
    apply bounded_integrable (density_continuous bounds).measurable
    exact ⟨upper, fun site => by
      rw [Real.norm_eq_abs, abs_of_nonneg (densityBound site).1]
      exact (densityBound site).2⟩
  have integralBound : chamberIntegral displaced ≤ (33 / 32 : ℝ) * chamberIntegral original := by
    rw [chamberIntegral_eq _ displacedFinite, chamberIntegral_eq _ originalFinite, ← integral_const_mul]
    exact integral_mono displacedFinite (originalFinite.const_mul _) pointwise
  change calibration dim * chamberIntegral displaced ≤ PhysicalChordGauge.areaCap dim
  calc
    _ ≤ calibration dim * ((33 / 32 : ℝ) * chamberIntegral original) :=
      mul_le_mul_of_nonneg_left integralBound (calibration_nonneg dim)
    _ = (33 / 32 : ℝ) * (calibration dim * chamberIntegral original) := by ring
    _ ≤ PhysicalChordGauge.areaCap dim := mul_le_mul_of_nonneg_left bounds.volume (by norm_num)

end Cartan.Proof
