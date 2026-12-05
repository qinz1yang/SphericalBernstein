import Cartan.Spec.physical_trace_mass_bounded_load
import Cartan.Lib.PhysicalTraceChamberMass

noncomputable section

open MeasureTheory

namespace Cartan.Proof

open PhysicalAreaChamberMeasure PhysicalAreaEnergyIntegrals PhysicalDistanceHomotopy
open PhysicalDistanceSchauder PhysicalHessianEnergyCore PhysicalTraceChamberMass

theorem physical_trace_mass_bounded_load : Cartan.Spec.physical_trace_mass_bounded_load := by
  intro dim center normal dimension tube bounds target
  let : NeZero dim := ⟨by omega⟩
  let := finite_measure bounds
  let source := (sample dim center).comp target.rep
  let probe := (sample dim center).comp (PhysicalDistanceMassForms.signedHeights dim center).subtype
  have sourceGood (value : target.Carrier) : BoundedMeasurable (source value) := by
    obtain ⟨_, _, bound⟩ := target.extensionBound
    exact sample_bounded tube (contDiffOn_univ.mp (bound value).regular).continuous
  have probeGood (test : Test dim center) : BoundedMeasurable (probe test) :=
    sample_bounded tube (show SignedC2 dim center test.val from test.property).regular.continuous
  have productFinite {first second : Site → ℝ} (left : BoundedMeasurable first) (right : BoundedMeasurable second) :
      Integrable (fun site => first site * second site) (measure dim center) :=
    bounded_integrable (left.mul right).meas (left.mul right).bound
  let load : target.Carrier →ₗ[ℝ] Test dim center →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ
    (fun value test => ∫ site, source value site * probe test site ∂measure dim center)
    (fun first second test => by
      simp only [map_add, Pi.add_apply, add_mul]
      exact integral_add (productFinite (sourceGood first) (probeGood test))
        (productFinite (sourceGood second) (probeGood test)))
    (fun scalar value test => by
      simp only [map_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
      exact integral_const_mul ..)
    (fun value first second => by
      simp only [map_add, Pi.add_apply, mul_add]
      exact integral_add (productFinite (sourceGood value) (probeGood first))
        (productFinite (sourceGood value) (probeGood second)))
    (fun scalar value test => by
      simp only [map_smul, Pi.smul_apply, smul_eq_mul]
      simp_rw [mul_left_comm _ scalar]
      exact integral_const_mul ..)
  have diagonal (value : target.Carrier) : 0 ≤ massPair dim center (target.rep value) (target.rep value) := by
    rw [PhysicalTraceChamberMass.mass_integral bounds (target.rep value) (target.rep value) (sourceGood value) (sourceGood value)]
    exact integral_nonneg fun _ => mul_self_nonneg _
  refine ⟨load, ?_, diagonal, ?_⟩
  · intro value field agrees test
    exact (PhysicalTraceChamberMass.mass_integral bounds _ _ (sourceGood value) (probeGood test)).symm.trans
      (mass_congr_left tube agrees test.val)
  · intro value test
    calc
      (load value test) ^ 2 ≤ massPair dim center (target.rep value) (target.rep value) *
          massPair dim center test.val test.val := by
        rw [PhysicalTraceChamberMass.mass_integral bounds (target.rep value) (target.rep value) (sourceGood value) (sourceGood value),
          PhysicalTraceChamberMass.mass_integral bounds test.val test.val (probeGood test) (probeGood test)]
        apply AngularForcingWeightedCauchyAux.sq_integral_le_of_sq_le_mul
          (G := fun site => source value site * probe test site)
          (productFinite (sourceGood value) (sourceGood value)) (productFinite (probeGood test) (probeGood test))
          (ae_of_all _ fun _ => mul_self_nonneg _) (ae_of_all _ fun _ => mul_self_nonneg _)
        exact ae_of_all _ fun site => le_of_eq (by ring)
      _ ≤ massPair dim center (target.rep value) (target.rep value) * energySq test :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (gradientEnergy_nonneg bounds test)) (diagonal value)

end Cartan.Proof
