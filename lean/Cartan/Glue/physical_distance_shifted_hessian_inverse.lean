import Cartan.Spec.physical_distance_shifted_hessian_inverse
import Cartan.Spec.physical_schauder_finite_graph_atlas
import Cartan.Spec.physical_distance_chart_energy_and_mass_tests
import Cartan.Spec.physical_distance_hessian_coercive_test_form
import Cartan.Spec.physical_distance_hessian_local_weak_coefficients
import Cartan.Spec.coercive_form_riesz_test_sequence
import Cartan.Spec.physical_distance_localized_energy_limit_holder_trace

namespace Cartan.Glue

open PhysicalHessianEnergyCore PhysicalDistanceSchauder

theorem physical_distance_shifted_hessian_inverse :
    Cartan.Spec.physical_schauder_finite_graph_atlas →
    Cartan.Spec.physical_distance_chart_energy_and_mass_tests →
    Cartan.Spec.physical_distance_hessian_coercive_test_form →
    Cartan.Spec.physical_distance_hessian_local_weak_coefficients →
    Cartan.Spec.coercive_form_riesz_test_sequence →
    Cartan.Spec.physical_distance_localized_energy_limit_holder_trace →
    Cartan.Spec.physical_distance_shifted_hessian_inverse := by
  intro charts energies forms coefficients riesz regularity dim center normal dimension tube chamber
    height signed gate holder strong target inclusion linearization included represents
  obtain ⟨atlas⟩ := charts dim center normal tube
  obtain ⟨energy, load, separates, loadBound, mass⟩ := energies dim center normal dimension tube chamber atlas target
  obtain ⟨shift, positive, form, properties⟩ := forms dim center normal dimension tube chamber height signed gate holder
  have localized := coefficients dim center normal dimension tube chamber height shift form atlas signed gate holder properties
  let operator := linearization + shift • inclusion
  have pairing (field : strong.Carrier) (test : Test dim center) :
      load (operator field) test = form (asTest strong field) test := by
    have hderiv := (represents field test.val test.property).unique (properties.variation (asTest strong field) test)
    change load (linearization field + shift • inclusion field) test = _
    rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      mass (linearization field) _ (fun _ _ => rfl) test, mass (inclusion field) _ (included field) test]
    simpa [asTest_val] using (eq_sub_iff_add_eq.mp hderiv)
  refine ⟨shift, positive, ContinuousLinearEquiv.ofBijective operator ?_ ?_, ?_⟩
  · apply LinearMap.ker_eq_bot'.mpr
    intro field vanished
    have zeroForm := (pairing field (asTest strong field)).symm
    change operator field = 0 at vanished
    rw [vanished, map_zero] at zeroForm
    obtain ⟨lower, _, lowerPos, _, bounds⟩ := properties.bounds
    have small := (bounds (asTest strong field)).1
    have zeroEnergy : energySq (asTest strong field) = 0 := by
      change form (asTest strong field) (asTest strong field) = 0 at zeroForm
      rw [zeroForm] at small
      exact le_antisymm (le_of_not_gt fun pos => (not_lt_of_ge small) (mul_pos lowerPos pos)) (energy.nonneg _)
    exact strong.faithful field (energy.detects _ zeroEnergy)
  · apply LinearMap.range_eq_top.mpr
    intro rhs
    obtain ⟨seq, cauchy, tested, finish⟩ := riesz _ energySq form (load rhs) energy.nonneg
      properties.symmetric properties.bounds (loadBound rhs)
    obtain ⟨constant, _, bound⟩ := target.extensionBound
    have trace : HasHolderTrace dim center 0 (target.rep rhs) :=
      ⟨target.rep rhs, constant * ‖rhs‖, (fun _ _ => rfl), bound rhs⟩
    obtain ⟨field, limit⟩ := regularity dim center normal dimension tube atlas form strong (target.rep rhs)
      seq energy localized (target.signed rhs) trace cauchy (fun test => by
        rw [← mass rhs (target.rep rhs) (fun _ _ => rfl) test]
        exact tested test)
    refine ⟨field, separates ?_⟩
    apply LinearMap.ext
    intro test
    exact (pairing field test).trans (finish _ limit test)
  · exact ContinuousLinearEquiv.coe_ofBijective ..

end Cartan.Glue
