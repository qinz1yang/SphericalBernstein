import Mathlib
import Cartan.Lib.InteriorSobolev.Elliptic.Coercivity
import Cartan.Lib.InteriorSobolev.Sobolev.Nirenberg.CrossTermBoundsNonSmooth.CrossBoundsNonSmooth
import Cartan.Lib.InteriorSobolev.Sobolev.Nirenberg.H2Regularity.Defs
import Cartan.Lib.InteriorSobolev.Sobolev.Tools.DifferenceQuotient
import Cartan.Lib.ScalarElliptic.Moser.EllipticCoefficients

noncomputable section

open MeasureTheory Metric Filter Topology Set Function
open Cartan.TraceRegularity.Analysis.Sobolev
open Cartan.TraceRegularity.Analysis.Sobolev.NirenbergEuclidean
open Cartan.TraceRegularity.Analysis.Sobolev.NirenbergCrossBounds
open Cartan.TraceRegularity.Analysis.Sobolev.NirenbergCrossBoundsNonSmooth
open scoped ENNReal NNReal Convolution Pointwise BigOperators InnerProductSpace
  RealInnerProductSpace

namespace Cartan.TraceRegularity.Analysis.Sobolev.NirenbergSubstitutionNonSmooth

variable {d : ℕ} [NeZero d]

local notation "EuclN" => EuclideanSpace ℝ (Fin d)

private lemma ellipticity_sum
    {Ω : Set EuclN} (B : SmoothEllipticBilinearForm d Ω)
    (y : EuclN) (hy : y ∈ Ω) (V : Fin d → ℝ) :
    B.lam * ∑ i : Fin d, (V i)^2 ≤
      ∑ i : Fin d, ∑ j : Fin d, B.a y i j * V i * V j := by
  classical
  set ξ : EuclN := WithLp.toLp 2 V with hξ_def
  have hξ_ofLp : ξ.ofLp = V := by
    change (WithLp.toLp 2 V : EuclN).ofLp = V
    rfl
  have hξ_norm_sq : ‖ξ‖ ^ 2 = ∑ i : Fin d, (V i)^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl ?_
    intro i _
    change ‖(WithLp.toLp 2 V : EuclN) i‖ ^ 2 = _
    rw [show (WithLp.toLp 2 V : EuclN) i = V i from rfl, Real.norm_eq_abs, sq_abs]
  have hcoer : B.lam * ‖ξ‖ ^ 2 ≤ ⟪ξ, DeGiorgi.matMulE (B.a y) ξ⟫_ℝ :=
    B.coercive y hy ξ
  have h_inner :
      ⟪ξ, DeGiorgi.matMulE (B.a y) ξ⟫_ℝ =
        ∑ i : Fin d, ∑ j : Fin d, B.a y i j * V i * V j := by
    have hmat_ofLp : (DeGiorgi.matMulE (B.a y) ξ).ofLp = (B.a y).mulVec V := by
      rw [DeGiorgi.matMulE_ofLp, hξ_ofLp]
    change (DeGiorgi.matMulE (B.a y) ξ).ofLp ⬝ᵥ star ξ.ofLp = _
    rw [hmat_ofLp, hξ_ofLp]
    have hstarV : (star V : Fin d → ℝ) = V := by funext i; simp
    rw [hstarV]
    change ∑ i : Fin d, (B.a y).mulVec V i * V i = _
    refine Finset.sum_congr rfl ?_
    intro i _
    change (∑ j : Fin d, B.a y i j * V j) * V i = _
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro j _
    ring
  rw [h_inner] at hcoer
  rw [← hξ_norm_sq]
  exact hcoer

theorem principal_term_ge_lambda_norm_sq_nonsmooth
    {Ω : Set EuclN} (B : SmoothEllipticBilinearForm d Ω)
    {g : Fin d → EuclN → ℝ}
    (hg_l2 : ∀ i, MemLp (g i) 2 (volume : Measure EuclN))
    {η : EuclN → ℝ} (hη_smooth : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_support : HasCompactSupport η)
    {Ω' : Set EuclN}
    (hΩ'_in_Ω : closure Ω' ⊆ Ω)
    {R₀ : ℝ}
    (hh_support_in_Ω' : ∀ {h : ℝ}, |h| ≤ R₀ →
      Metric.cthickening |h| (tsupport η) ⊆ Ω')
    (k : Fin d) {h : ℝ} (hh_le : |h| ≤ R₀) :
    B.lam *
      ∫ x, (η x)^2 *
        ∑ i : Fin d, (Cartan.TraceRegularity.Analysis.Sobolev.diffQuot k h (g i) x)^2
        ∂(volume : Measure EuclN)
    ≤ ∫ x, ∑ i : Fin d, ∑ j : Fin d,
        (Cartan.TraceRegularity.Analysis.Sobolev.translate k h
          (fun y : EuclN => B.a y i j)) x *
        (η x)^2 *
        Cartan.TraceRegularity.Analysis.Sobolev.diffQuot k h (g i) x *
        Cartan.TraceRegularity.Analysis.Sobolev.diffQuot k h (g j) x
      ∂(volume : Measure EuclN) := by
  have hmain :=
    Cartan.TraceRegularity.Analysis.Elliptic.integral_translate_mul_diffQuot_self_ge
      (Ω := closure Ω') isClosed_closure.measurableSet
      (fun i => (hg_l2 i).mono_measure Measure.restrict_le_self)
      (fun i j => (B.continuous_a i j).continuousOn)
      (fun y hy ξ => ellipticity_sum B y (hΩ'_in_Ω hy) ξ)
      hη_smooth.continuous hη_support k h
      ((hh_support_in_Ω' hh_le).trans subset_closure)
  have hη2_support : HasCompactSupport (fun x : EuclN => η x ^ 2) := by
    have heq : (fun x : EuclN => η x ^ 2) = fun x => η x * η x := by
      funext x; ring
    rw [heq]
    exact hη_support.mul_right
  have hcoef : ∀ i j : Fin d, MemLp (fun x : EuclN =>
      Cartan.TraceRegularity.Analysis.Sobolev.translate k h
        (fun y : EuclN => B.a y i j) x * η x ^ 2) ∞ volume := by
    intro i j
    have htrans : Continuous (fun x : EuclN =>
        Cartan.TraceRegularity.Analysis.Sobolev.translate k h
          (fun y : EuclN => B.a y i j) x) := by
      unfold Cartan.TraceRegularity.Analysis.Sobolev.translate
      exact (B.continuous_a i j).comp (continuous_id.add continuous_const)
    have hcont : Continuous (fun x : EuclN =>
        Cartan.TraceRegularity.Analysis.Sobolev.translate k h
          (fun y : EuclN => B.a y i j) x * η x ^ 2) :=
      htrans.mul (hη_smooth.continuous.pow 2)
    exact hcont.memLp_of_hasCompactSupport hη2_support.mul_left
  have hdq : ∀ i : Fin d, MemLp
      (Cartan.TraceRegularity.Analysis.Sobolev.diffQuot k h (g i)) 2 volume :=
    fun i => memLp_diffQuot_two k h (hg_l2 i)
  have hint : ∀ i j : Fin d, Integrable (fun x : EuclN =>
      Cartan.TraceRegularity.Analysis.Sobolev.translate k h
        (fun y : EuclN => B.a y i j) x * η x ^ 2 *
        Cartan.TraceRegularity.Analysis.Sobolev.diffQuot k h (g i) x *
        Cartan.TraceRegularity.Analysis.Sobolev.diffQuot k h (g j) x) volume := by
    intro i j
    exact ((hcoef i j).fun_mul (r := 2) (hdq i)).integrable_mul (hdq j)
  calc
    B.lam *
        ∫ x, (η x)^2 *
          ∑ i : Fin d, (Cartan.TraceRegularity.Analysis.Sobolev.diffQuot k h (g i) x)^2
          ∂(volume : Measure EuclN)
        ≤ ∑ i : Fin d, ∑ j : Fin d, ∫ x,
            Cartan.TraceRegularity.Analysis.Sobolev.translate k h
              (fun y : EuclN => B.a y i j) x * (η x)^2 *
              Cartan.TraceRegularity.Analysis.Sobolev.diffQuot k h (g i) x *
              Cartan.TraceRegularity.Analysis.Sobolev.diffQuot k h (g j) x
          ∂(volume : Measure EuclN) := hmain
    _ = ∫ x, ∑ i : Fin d, ∑ j : Fin d,
          Cartan.TraceRegularity.Analysis.Sobolev.translate k h
            (fun y : EuclN => B.a y i j) x * (η x)^2 *
            Cartan.TraceRegularity.Analysis.Sobolev.diffQuot k h (g i) x *
            Cartan.TraceRegularity.Analysis.Sobolev.diffQuot k h (g j) x
        ∂(volume : Measure EuclN) := by
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint i j))]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [integral_finsetSum _ (fun j _ => hint i j)]

end Cartan.TraceRegularity.Analysis.Sobolev.NirenbergSubstitutionNonSmooth
