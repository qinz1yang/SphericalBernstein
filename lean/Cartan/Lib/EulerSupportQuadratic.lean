import Cartan.Lib.CurveSecondDerivatives
import Cartan.Lib.RegularLevelTangentCurves

noncomputable section

open Set Filter Topology

namespace Cartan.EulerSupportQuadratic

variable {Space : Type*} [NormedAddCommGroup Space] [NormedSpace ℝ Space]

abbrev hess (field : Space → ℝ) (site : Space) := fderiv ℝ (fderiv ℝ field) site

theorem signed_first {upper trial : Space → ℝ} {site : Space} {amp : ℝ} (nonzero : amp ≠ 0)
    (maximum : IsLocalMax (fun arg => amp * (upper arg - trial arg)) site)
    (upperDiff : DifferentiableAt ℝ upper site) (trialDiff : DifferentiableAt ℝ trial site) :
    fderiv ℝ upper site = fderiv ℝ trial site := by
  have flat := maximum.fderiv_eq_zero
  change fderiv ℝ (fun arg => amp * (upper - trial) arg) site = 0 at flat
  rw [fderiv_const_mul (upperDiff.sub trialDiff), fderiv_sub upperDiff trialDiff] at flat
  exact sub_eq_zero.mp ((smul_eq_zero.mp flat).resolve_left nonzero)

theorem signed_second {upper trial : Space → ℝ} {site : Space} {amp : ℝ}
    (maximum : IsLocalMax (fun arg => amp * (upper arg - trial arg)) site)
    (upperSmooth : ContDiffAt ℝ 2 upper site) (trialSmooth : ContDiffAt ℝ 2 trial site) (velocity : Space) :
    amp * (hess upper site velocity velocity - hess trial site velocity velocity) ≤ 0 := by
  let line := fun step : ℝ => site + step • velocity
  have atZero : line 0 = site := by simp [line]
  have continuous : Continuous line := continuous_const.add (continuous_id.smul continuous_const)
  have onLine : IsLocalMax (fun step => amp * (upper (line step) - trial (line step))) 0 :=
    (atZero.symm ▸ maximum).comp_continuous continuous.continuousAt
  have cont : ContinuousAt (fun step => amp * (upper (line step) - trial (line step))) 0 :=
    continuousAt_const.mul (((atZero.symm ▸ upperSmooth.continuousAt).comp continuous.continuousAt).sub
      ((atZero.symm ▸ trialSmooth.continuousAt).comp continuous.continuousAt))
  obtain ⟨upperLine, upperSecond⟩ := Calculus.line_second' upper site velocity upperSmooth
  obtain ⟨trialLine, trialSecond⟩ := Calculus.line_second' trial site velocity trialSmooth
  have first : deriv (fun step => amp * (upper (line step) - trial (line step))) =ᶠ[𝓝 0]
      fun step => amp * (fderiv ℝ upper (line step) velocity - fderiv ℝ trial (line step) velocity) := by
    filter_upwards [upperLine, trialLine] with step hu ht using ((hu.sub ht).const_mul amp).deriv
  have sign := RegularLevel.second_deriv_nonpos onLine cont
  rw [first.deriv_eq] at sign
  exact (((upperSecond.sub trialSecond).const_mul amp).deriv ▸ sign : _)

theorem contraction_nonpos {Index : Type*} [Fintype Index] {base : Index → Space}
    (coefficient : Matrix Index Index ℝ) (positive : coefficient.PosSemidef)
    (form : Space →L[ℝ] Space →L[ℝ] ℝ) (negative : ∀ velocity, form velocity velocity ≤ 0) :
    ∑ row, ∑ col, coefficient row col * form (base row) (base col) ≤ 0 := by
  classical
  obtain ⟨count, vectors, rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp positive
  simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, star_trivial, Finset.sum_mul]
  simp_rw [Finset.sum_comm (s := Finset.univ (α := Index)) (t := Finset.univ (α := Fin count))]
  apply Finset.sum_nonpos
  intro component _
  have bound := negative (∑ index, vectors component index • base index)
  rw [Finset.sum_comm]
  simpa only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum,
    mul_assoc, mul_left_comm] using bound

end Cartan.EulerSupportQuadratic
