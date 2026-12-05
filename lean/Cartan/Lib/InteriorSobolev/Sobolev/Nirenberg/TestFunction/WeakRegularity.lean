import Mathlib
import Cartan.Lib.InteriorSobolev.Sobolev.Nirenberg.TestFunction.CutoffDiffQuot
import Cartan.Lib.InteriorSobolev.Sobolev.Nirenberg.TestFunction.Defs
import Cartan.Lib.InteriorSobolev.Sobolev.Tools.DifferenceQuotient
import Cartan.Lib.InteriorSobolev.Sobolev.Tools.DifferenceQuotient.WeakDerivative
import Cartan.Lib.ScalarElliptic.Moser.SobolevSpace.WeakDerivatives

noncomputable section

open MeasureTheory Metric Filter Topology Set Function
open Cartan.TraceRegularity.Analysis.Sobolev
open scoped ENNReal NNReal Convolution Pointwise BigOperators

namespace Cartan.TraceRegularity.Analysis.Sobolev.NirenbergTestFunction

variable {d : ℕ} [NeZero d]

local notation "EuclN" => EuclideanSpace ℝ (Fin d)

omit [NeZero d] in
private lemma locallyIntegrable_continuous_mul
    {η f : EuclN → ℝ} (hη : Continuous η)
    (hf_localInt : LocallyIntegrable f (volume : Measure EuclN)) :
    LocallyIntegrable (fun x => η x * f x) (volume : Measure EuclN) := by
  rw [← locallyIntegrableOn_univ] at hf_localInt ⊢
  have hcl : IsLocallyClosed (Set.univ : Set EuclN) :=
    isClosed_univ.isLocallyClosed
  exact LocallyIntegrableOn.continuousOn_mul hf_localInt hη.continuousOn hcl

omit [NeZero d] in
private lemma locallyIntegrable_of_restrict_univ
    {f : EuclN → ℝ}
    (hf : LocallyIntegrable f ((volume : Measure EuclN).restrict Set.univ)) :
    LocallyIntegrable f (volume : Measure EuclN) := by
  rwa [Measure.restrict_univ] at hf

omit [NeZero d] in
private lemma locallyIntegrable_to_restrict_univ
    {f : EuclN → ℝ} (hf : LocallyIntegrable f (volume : Measure EuclN)) :
    LocallyIntegrable f ((volume : Measure EuclN).restrict Set.univ) := by
  rwa [Measure.restrict_univ]

omit [NeZero d] in
theorem hasWeakPartialDeriv_nirenbergTestFunction
    (k j : Fin d) (h : ℝ) {η u g_j : EuclN → ℝ}
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hu_localInt :
      LocallyIntegrable u ((volume : Measure EuclN).restrict Set.univ))
    (hg_j_localInt :
      LocallyIntegrable g_j ((volume : Measure EuclN).restrict Set.univ))
    (hwp : DeGiorgi.HasWeakPartialDeriv (d := d) j g_j u Set.univ) :
    DeGiorgi.HasWeakPartialDeriv (d := d) j
      (diffQuot k (-h)
        (fun y =>
          (η y)^2 * diffQuot k h g_j y +
          2 * η y * (fderiv ℝ η y) (EuclideanSpace.single j 1) *
            diffQuot k h u y))
      (nirenbergTestFunction k h η u) Set.univ := by
  have hη_cont : Continuous η := hη.continuous
  have hη_sq_cont : Continuous (fun y : EuclN => (η y)^2) := hη_cont.pow 2
  have hη_diff : Differentiable ℝ η := hη.differentiable (by simp)
  have hpartial_η_cont : Continuous
      (fun y : EuclN => (fderiv ℝ η y) (EuclideanSpace.single j 1)) :=
    (hη.continuous_fderiv (by simp)).clm_apply continuous_const
  have h_2η_partial_cont : Continuous
      (fun y : EuclN => 2 * η y * (fderiv ℝ η y) (EuclideanSpace.single j 1)) :=
    (continuous_const.mul hη_cont).mul hpartial_η_cont
  have hu_localInt' : LocallyIntegrable u (volume : Measure EuclN) :=
    locallyIntegrable_of_restrict_univ (d := d) hu_localInt
  have hg_j_localInt' : LocallyIntegrable g_j (volume : Measure EuclN) :=
    locallyIntegrable_of_restrict_univ (d := d) hg_j_localInt
  have h_dq_u_localInt : LocallyIntegrable (diffQuot k h u)
      (volume : Measure EuclN) :=
    locallyIntegrable_diffQuot (d := d) k h hu_localInt'
  have h_dq_g_localInt : LocallyIntegrable (diffQuot k h g_j)
      (volume : Measure EuclN) :=
    locallyIntegrable_diffQuot (d := d) k h hg_j_localInt'
  have h_F_localInt : LocallyIntegrable
      (fun y => (η y)^2 * diffQuot k h u y) (volume : Measure EuclN) :=
    locallyIntegrable_continuous_mul (d := d) hη_sq_cont h_dq_u_localInt
  have h_F_localInt_restrict : LocallyIntegrable
      (fun y => (η y)^2 * diffQuot k h u y)
      ((volume : Measure EuclN).restrict Set.univ) :=
    locallyIntegrable_to_restrict_univ (d := d) h_F_localInt
  have h_term1_localInt : LocallyIntegrable
      (fun y => (η y)^2 * diffQuot k h g_j y) (volume : Measure EuclN) :=
    locallyIntegrable_continuous_mul (d := d) hη_sq_cont h_dq_g_localInt
  have h_term2_localInt : LocallyIntegrable
      (fun y => 2 * η y * (fderiv ℝ η y) (EuclideanSpace.single j 1) *
          diffQuot k h u y)
      (volume : Measure EuclN) :=
    locallyIntegrable_continuous_mul (d := d) h_2η_partial_cont h_dq_u_localInt
  have h_partial_localInt : LocallyIntegrable
      (fun y => (η y)^2 * diffQuot k h g_j y +
        2 * η y * (fderiv ℝ η y) (EuclideanSpace.single j 1) *
          diffQuot k h u y)
      (volume : Measure EuclN) :=
    h_term1_localInt.add h_term2_localInt
  have h_partial_localInt_restrict : LocallyIntegrable
      (fun y => (η y)^2 * diffQuot k h g_j y +
        2 * η y * (fderiv ℝ η y) (EuclideanSpace.single j 1) *
          diffQuot k h u y)
      ((volume : Measure EuclN).restrict Set.univ) :=
    locallyIntegrable_to_restrict_univ (d := d) h_partial_localInt
  have h_inner_wp :
      DeGiorgi.HasWeakPartialDeriv (d := d) j
        (fun y => (η y)^2 * diffQuot k h g_j y +
          ((fderiv ℝ (fun z => (η z)^2) y) (EuclideanSpace.single j 1)) *
            diffQuot k h u y)
        (fun y => (η y)^2 * diffQuot k h u y) Set.univ :=
    hasWeakPartialDeriv_cutoff_sq_mul_diffQuot (d := d) k j h hη
      hu_localInt hg_j_localInt hwp
  have h_eq :
      (fun y : EuclN =>
        (η y)^2 * diffQuot k h g_j y +
          ((fderiv ℝ (fun z => (η z)^2) y) (EuclideanSpace.single j 1)) *
            diffQuot k h u y) =
      (fun y : EuclN =>
        (η y)^2 * diffQuot k h g_j y +
          2 * η y * (fderiv ℝ η y) (EuclideanSpace.single j 1) *
            diffQuot k h u y) := by
    funext y
    rw [fderiv_fun_pow 2 (hη_diff y)]
    rw [smul_apply]
    have h1 : (η y) ^ ((2 : ℕ) - 1) = η y := by norm_num
    rw [h1]
    have h_two : ((2 : ℕ) • η y) = 2 * η y := by
      rw [two_smul]; ring
    rw [h_two, smul_eq_mul]
  rw [h_eq] at h_inner_wp
  unfold nirenbergTestFunction
  exact hasWeakPartialDeriv_diffQuot (d := d) k j (-h)
    h_F_localInt_restrict h_partial_localInt_restrict h_inner_wp

end Cartan.TraceRegularity.Analysis.Sobolev.NirenbergTestFunction
