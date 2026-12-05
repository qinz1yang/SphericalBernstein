import Cartan.Lib.FoldedPreparedContactCalculus
import Cartan.Lib.FoldedPrescribedEnergyTests
import Cartan.Spec.folded_center_first_variation_test_bound

noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace Cartan.FoldedCenterEnergyLoad

open Folded SharpContinuation FoldedCenterPreparation FoldedEnergyTesting FoldedPrescribedVolumePairing
open FoldedGatedEnergyIntegrability FoldedContactWeakVariation

def load (param : ℝ) (sectionMap : Field (Vec 4)) (site : ℝ × ℝ) :=
  sliceMass param sectionMap site * contactTrace (sectionSlice sectionMap) param 0 site.1 site.2 / √(mass param sectionMap site)

def IntegratedLoad (param : ℝ) (sectionMap : Field (Vec 4)) : Prop :=
  let squared := fun site => load param sectionMap site ^ 2
  Integrable squared stripMeasure ∧ (∫ site, squared site ∂stripMeasure) ≤ (1 / 2 ^ 52) ^ 2

theorem test_bound {moving : MovingData} {param : ℝ} {rows : BandRows} (positive : 0 < param)
    (tube : BufferedTube moving param) (caps : SmoothCapRows (fittedRows moving param) rows)
    (buffer : SectionBuffer (roundSection moving rows)) (loadBound : IntegratedLoad param (roundSection moving rows))
    {test : chamberTests} (unit : UnitTest param (roundSection moving rows) test) :
    |firstVariation param (roundSection moving rows) 0 test| ≤ 1 / 2 ^ 52 := by
  let sectionMap := roundSection moving rows
  let points := sectionSlice sectionMap
  let squared := fun site => load param sectionMap site ^ 2
  let density := energyDensity param sectionMap (testField test)
  let pairing := fun site : ℝ × ℝ => sliceMass param sectionMap site * contactTrace points param 0 site.1 site.2 * test.val site
  obtain ⟨finite, cap⟩ := loadBound
  have testFinite := test_integrable positive.le tube (fun band => (caps band).1) buffer test
  have regular := FoldedPreparedContactCalculus.prepared_regular positive tube caps buffer
    (show ChamberSmooth (0 : Field ℝ) from contDiffOn_const) (by intro site member; norm_num)
  have weak := (contactTrace_test_integral positive buffer regular test).2
  change firstVariation param sectionMap 0 test = -∫ site, pairing site ∂stripMeasure at weak
  have posMass {site : ℝ × ℝ} (inside : site.2 ∈ Ioo (0 : ℝ) (Real.pi / 6)) : 0 < mass param sectionMap site := by
    have cPos : 0 < Real.cos (3 * site.2) := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [inside.1, Real.pi_pos], by linarith [inside.2]⟩
    exact mul_pos (mul_pos (mul_pos (div_pos (CylinderTailWeight.weight_pos positive.le _)
      (zero_lt_one.trans_le (CylinderTailWeight.rate_ge_one positive.le _))) (mul_pos (by norm_num) cPos))
      (FoldedBufferedEnergyMass.jac_positive buffer param _ inside)) (Real.sqrt_pos.mpr (by positivity))
  have pointNonneg : ∀ᵐ site ∂stripMeasure, 0 ≤ density site := ae_interior.mono fun site inside =>
    mul_nonneg (posMass inside).le (add_nonneg (sq_nonneg _) (FoldedBufferedEnergyMass.slopeSq_nonneg ..))
  have factor : ∀ᵐ site ∂stripMeasure, |pairing site| ≤ 1 * (√(squared site) * √(density site)) := by
    filter_upwards [ae_interior] with site inside
    have mPos := posMass inside
    have testLe : √(mass param sectionMap site) * |test.val site| ≤ √(density site) := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul mPos.le]
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (FoldedBufferedEnergyMass.slopeSq_nonneg ..)) mPos.le)
    have prod : pairing site = load param sectionMap site * (√(mass param sectionMap site) * test.val site) := by
      dsimp only [pairing, load, points]
      field_simp [(Real.sqrt_pos.mpr mPos).ne']
    rw [prod, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), one_mul,
      show √(squared site) = |load param sectionMap site| from Real.sqrt_sq_eq_abs _]
    exact mul_le_mul_of_nonneg_left testLe (abs_nonneg _)
  have bound := integral_le_energy_product zero_le_one finite testFinite (Filter.Eventually.of_forall fun site => sq_nonneg _) pointNonneg factor
  have loadSmall : √(∫ site, squared site ∂stripMeasure) ≤ (1 / 2 ^ 52 : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, cap⟩
  have testSmall : √(∫ site, density site ∂stripMeasure) ≤ 1 := by
    change √(energySq param sectionMap (testField test)) ≤ 1 at unit
    rwa [← energySq_eq_integral testFinite]
  rw [weak, abs_neg]
  rw [one_mul] at bound
  exact bound.trans ((mul_le_of_le_one_right (Real.sqrt_nonneg _) testSmall).trans loadSmall)

theorem fine_test_bound_of_integrated_load
    (budget : ∀ (moving : MovingData) (dim : ℕ), 8 ≤ dim → let param := parameter dim
      compactForceBounds moving param → BufferedTube moving param → CylinderBounds moving param →
        FineCenters moving dim (fun rows _ => IntegratedLoad param (roundSection moving rows))) :
    Spec.folded_center_first_variation_test_bound := by
  intro moving dim dimension param force tube cylinder
  obtain ⟨accuracy, positive, stable⟩ := (FoldedPrescribedEnergyTests.fine_sectionBuffer moving dim dimension tube).and
    (budget moving dim dimension force tube cylinder)
  refine ⟨accuracy, positive, ?_⟩
  intro rows prescription ready sectionMap test unit
  have dimGe : (8 : ℝ) ≤ dim := by exact_mod_cast dimension
  have paramPos : 0 < param := div_pos (by norm_num) (by linarith)
  obtain ⟨buffer, bound⟩ := stable rows prescription ready
  exact test_bound paramPos tube (fun band => ⟨(ready.1 band).1, (ready.1 band).2.1⟩) buffer bound unit

end Cartan.FoldedCenterEnergyLoad
