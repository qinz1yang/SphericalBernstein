import Cartan.Proof.physical_base_normal_orbit_bounds.Curves
import Cartan.Proof.physical_base_normal_orbit_bounds.Plane

noncomputable section

open scoped ContDiff Matrix.Norms.Frobenius InnerProductSpace

namespace Cartan.Proof

open PhysicalChamberOrbitChords PhysicalNormalOrbitCurves PhysicalNormalOrbitPlane

private theorem axial_circle {dim : ℕ} (dimension : 2 ≤ dim) :
    ∃ (axis : ℝ → Vec dim) (velocity : Vec dim), (∀ time, ‖axis time‖ = 1) ∧
      ContDiff ℝ 1 axis ∧ HasDerivAt axis velocity 0 ∧ velocity ≠ 0 := by
  let first : Fin dim := ⟨0, by omega⟩
  let second : Fin dim := ⟨1, by omega⟩
  let initial : Vec dim := EuclideanSpace.single first 1
  let velocity : Vec dim := EuclideanSpace.single second 1
  have hi : ‖initial‖ = 1 := by simp [initial]
  have hv : ‖velocity‖ = 1 := by simp [velocity]
  have orth : ⟪initial, velocity⟫_ℝ = 0 := by
    have distinct : first ≠ second := Fin.ne_of_val_ne (by decide : (0 : ℕ) ≠ 1)
    simp [initial, velocity, EuclideanSpace.inner_single_left, EuclideanSpace.single_apply, distinct]
  refine ⟨fun time => Real.cos time • initial + Real.sin time • velocity, velocity, ?_, ?_, ?_, ?_⟩
  · intro time
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, orth, norm_smul, norm_smul, hi, hv]
    simpa [Real.norm_eq_abs, sq_abs, add_comm] using Real.sin_sq_add_cos_sq time
  · fun_prop
  · simpa [Pi.add_def] using (((Real.hasDerivAt_cos 0).smul_const initial).add
      ((Real.hasDerivAt_sin 0).smul_const velocity))
  · exact norm_ne_zero_iff.mp (hv.trans_ne one_ne_zero)

theorem physical_base_normal_orbit_bounds : Cartan.Spec.physical_base_normal_orbit_bounds := by
  intro dim center base normal dimension geometry site inside
  let pair := physicalFrame center site.1 site.2
  obtain ⟨axis, velocity, unit, smooth, axisDeriv, nonzero⟩ := axial_circle dimension
  constructor
  · have bound := curve_bound geometry inside (fun _ => 1) axis unit smooth velocity axisDeriv
      (fun coord => contDiff_const) (fun _ => 0) (fun coord => hasDerivAt_const 0 _)
    have moving : (velocity, (0 : Vec 5), (0 : ℝ)) ≠ 0 := fun vanish => nonzero (congrArg Prod.fst vanish)
    apply cancel_speed velocity 0 moving
    simpa only [smul_zero] using bound
  · intro row col
    by_cases equal : row = col
    · simp [equal]
    obtain ⟨rot, matSmooth, matDeriv⟩ := gap_curve row col equal
    let gap := fun coord : Vec 4 => Polar.eigenvalues coord row - Polar.eigenvalues coord col
    have bound := curve_bound geometry inside rot (fun _ => axis 0) (fun _ => unit 0) contDiff_const 0
      (hasDerivAt_const 0 _) matSmooth (fun coord => gap coord • offDirection) matDeriv
    have moving : ((0 : Vec dim), offDirection, (0 : ℝ)) ≠ 0 :=
      fun vanish => offDirection_ne (congrArg (fun triple : Vec dim × Vec 5 × ℝ => triple.2.1) vanish)
    apply cancel_speed (0 : Vec dim) offDirection moving (left := gap pair.2) (right := gap pair.1)
    simpa only [smul_zero] using bound

end Cartan.Proof
