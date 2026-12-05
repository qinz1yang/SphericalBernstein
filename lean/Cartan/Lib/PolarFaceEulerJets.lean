import Cartan.Lib.AxialFocalWeightedEuler

noncomputable section

open scoped ContDiff

namespace Cartan.PolarFaceEulerJets

open AxialFocalWeightedEuler

private theorem paramDeriv {Space : Type*} [NormedAddCommGroup Space] [NormedSpace ℝ Space]
    {grade : ℕ∞ω} {family : Space → ℝ → ℝ} {argument : Space → ℝ} {point : Space}
    (joint : ContDiffAt ℝ (grade + 1) (Function.uncurry family) (point, argument point))
    (argSmooth : ContDiffAt ℝ grade argument point) :
    ContDiffAt ℝ grade (fun base => deriv (family base) (argument base)) point :=
  (joint.fderiv_succ argSmooth).clm_apply (g := fun _ => (1 : ℝ)) contDiffAt_const

theorem slope_contDiffAt {field : Plane → ℝ} {point : Plane} {grade : ℕ∞ω}
    (smooth : ContDiffAt ℝ (grade + 1) field point) : ContDiffAt ℝ grade (slope field) point := by
  apply ContDiffAt.prodMk
  · apply paramDeriv (family := fun (base : Plane) radial => field (radial, base.2))
      (argument := Prod.fst) _ contDiffAt_fst
    exact smooth.comp _ (f := fun pair : Plane × ℝ => (pair.2, pair.1.2)) (by fun_prop)
  · apply paramDeriv (family := fun (base : Plane) angular => field (base.1, angular))
      (argument := Prod.snd) _ contDiffAt_snd
    exact smooth.comp _ (f := fun pair : Plane × ℝ => (pair.1.1, pair.2)) (by fun_prop)

abbrev Jet := Plane × ℝ × Plane

theorem momentum_contDiffAt {density : Density} {jet : Jet} {grade : ℕ∞ω}
    (smooth : ContDiffAt ℝ (grade + 1) density jet) :
    ContDiffAt ℝ grade (fun state : Jet => momentum density state.1 state.2.1 state.2.2) jet := by
  apply ContDiffAt.prodMk
  · apply paramDeriv (family := fun (state : Jet) radial =>
        density (state.1, state.2.1, radial, state.2.2.2))
      (argument := fun state => state.2.2.1) _ (by fun_prop)
    exact smooth.comp _ (f := fun pair : Jet × ℝ =>
      (pair.1.1, pair.1.2.1, pair.2, pair.1.2.2.2)) (by fun_prop)
  · apply paramDeriv (family := fun (state : Jet) angular =>
        density (state.1, state.2.1, state.2.2.1, angular))
      (argument := fun state => state.2.2.2) _ (by fun_prop)
    exact smooth.comp _ (f := fun pair : Jet × ℝ =>
      (pair.1.1, pair.1.2.1, pair.1.2.2.1, pair.2)) (by fun_prop)

theorem direct_contDiffAt {density : Density} {jet : Jet} {grade : ℕ∞ω}
    (smooth : ContDiffAt ℝ (grade + 1) density jet) :
    ContDiffAt ℝ grade (fun state : Jet => deriv (fun height => density (state.1, height, state.2.2))
      state.2.1) jet := by
  apply paramDeriv (argument := fun state : Jet => state.2.1) _ (by fun_prop)
  exact smooth.comp _ (f := fun pair : Jet × ℝ => (pair.1.1, pair.2, pair.1.2.2)) (by fun_prop)

theorem slope_fst_fderiv {field : Plane → ℝ} {point : Plane}
    (diff : DifferentiableAt ℝ field point) :
    (slope field point).1 = fderiv ℝ field point (1, 0) :=
  (diff.hasFDerivAt.comp_hasDerivAt_of_eq point.1 ((hasDerivAt_id' point.1).prodMk
    (hasDerivAt_const point.1 point.2)) rfl).deriv

theorem slope_snd_fderiv {field : Plane → ℝ} {point : Plane}
    (diff : DifferentiableAt ℝ field point) :
    (slope field point).2 = fderiv ℝ field point (0, 1) :=
  (diff.hasFDerivAt.comp_hasDerivAt_of_eq point.2 ((hasDerivAt_const point.2 point.1).prodMk
    (hasDerivAt_id' point.2)) rfl).deriv

private theorem even_deriv_zero {field : ℝ → ℝ} (even : ∀ arg, field (-arg) = field arg) :
    deriv field 0 = 0 := by
  have reflected := deriv_comp_neg field (0 : ℝ)
  rw [funext even, neg_zero] at reflected
  linarith

theorem slope_fst_zero {field : Plane → ℝ} (even : EvenAxes field) {point : Plane}
    (face : point.1 = 0) : (slope field point).1 = 0 := by
  change deriv (fun radial => field (radial, point.2)) point.1 = 0
  rw [face]
  exact even_deriv_zero (fun radial => even.1 radial point.2)

theorem slope_snd_zero {field : Plane → ℝ} (even : EvenAxes field) {point : Plane}
    (face : point.2 = 0) : (slope field point).2 = 0 := by
  change deriv (fun angular => field (point.1, angular)) point.2 = 0
  rw [face]
  exact even_deriv_zero (even.2 point.1)

end Cartan.PolarFaceEulerJets
