import Cartan.Spec.cartan_unit_interval_parametric_smooth
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
Smoothness of parametric integrals over `[0, 1]`.

Differentiation under the integral, for `ContDiff` with the integration variable first.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff Interval

namespace Cartan.Proof.UnitIntervalParametricSmooth

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

/-- The partial derivative in the parameter of a jointly smooth integrand is jointly smooth. -/
theorem contDiff_partial_fderiv {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ → E → F) (hf : ContDiff ℝ ∞ (fun p : ℝ × E => f p.1 p.2)) :
    ContDiff ℝ ∞ (fun p : ℝ × E => fderiv ℝ (f p.1) p.2) := by
  have huncurry : ContDiff ℝ ∞ (Function.uncurry (fun (p : ℝ × E) (y : E) => f p.1 y)) :=
    hf.comp (contDiff_fst.fst.prodMk contDiff_snd)
  exact ContDiff.fderiv (f := fun (p : ℝ × E) (y : E) => f p.1 y) (g := fun p => p.2)
    huncurry contDiff_snd (by simp)

/-- Differentiation under the integral sign over `[0, 1]`. -/
theorem hasFDerivAt_unitInterval {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (f : ℝ → E → F) (hf : ContDiff ℝ ∞ (fun p : ℝ × E => f p.1 p.2))
    (x₀ : E) :
    HasFDerivAt (fun x => ∫ s in (0 : ℝ)..1, f s x)
      (∫ s in (0 : ℝ)..1, fderiv ℝ (f s) x₀) x₀ := by
  have hpc : Continuous (fun p : ℝ × E => fderiv ℝ (f p.1) p.2) :=
    (contDiff_partial_fderiv f hf).continuous
  have hfc : Continuous (fun p : ℝ × E => f p.1 p.2) := hf.continuous
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_closedBall x₀ 1) |>.exists_bound_of_continuousOn hpc.continuousOn
  have hslice : ∀ x : E, Continuous (fun s : ℝ => f s x) := fun x =>
    hfc.comp (continuous_id.prodMk continuous_const)
  have hslice' : Continuous (fun s : ℝ => fderiv ℝ (f s) x₀) :=
    hpc.comp (continuous_id.prodMk continuous_const)
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (s := Metric.ball x₀ 1) (bound := fun _ => M) (F := fun x s => f s x)
    (F' := fun x s => fderiv ℝ (f s) x)
    (Metric.ball_mem_nhds x₀ one_pos) ?_ ?_ ?_ ?_ intervalIntegrable_const ?_
  · exact Eventually.of_forall fun x => (hslice x).aestronglyMeasurable
  · exact (hslice x₀).intervalIntegrable _ _
  · exact hslice'.aestronglyMeasurable
  · refine Eventually.of_forall fun t ht x hx => ?_
    have ht' : t ∈ Icc (0 : ℝ) 1 := by
      rw [uIoc_of_le zero_le_one] at ht
      exact ⟨ht.1.le, ht.2⟩
    exact hM (t, x) ⟨ht', Metric.ball_subset_closedBall hx⟩
  · refine Eventually.of_forall fun t _ x _ => ?_
    have hft : ContDiff ℝ ∞ (f t) :=
      hf.comp (contDiff_const.prodMk contDiff_id)
    exact ((hft.differentiable (by simp)) x).hasFDerivAt

theorem contDiff_nat_unitInterval (n : ℕ) : ∀ {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (f : ℝ → E → F),
    ContDiff ℝ ∞ (fun p : ℝ × E => f p.1 p.2) →
    ContDiff ℝ n (fun x => ∫ s in (0 : ℝ)..1, f s x) := by
  induction n with
  | zero =>
    intro F _ _ _ f hf
    exact contDiff_zero.mpr
      (Differentiable.continuous fun x => (hasFDerivAt_unitInterval f hf x).differentiableAt)
  | succ n ih =>
    intro F _ _ _ f hf
    have hd := hasFDerivAt_unitInterval f hf
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (hd x).differentiableAt, fun h => absurd h (by simp), ?_⟩
    have heq : fderiv ℝ (fun x => ∫ s in (0 : ℝ)..1, f s x) =
        fun x => ∫ s in (0 : ℝ)..1, fderiv ℝ (f s) x :=
      funext fun x => (hd x).fderiv
    rw [heq]
    exact ih (fun s x => fderiv ℝ (f s) x) (contDiff_partial_fderiv f hf)

theorem contDiff_unitInterval {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (f : ℝ → E → F) (hf : ContDiff ℝ ∞ (fun p : ℝ × E => f p.1 p.2)) :
    ContDiff ℝ ∞ (fun x => ∫ s in (0 : ℝ)..1, f s x) :=
  contDiff_infty.mpr fun n => contDiff_nat_unitInterval n f hf

end Cartan.Proof.UnitIntervalParametricSmooth

namespace Cartan.Proof

theorem cartan_unit_interval_parametric_smooth :
    Cartan.Spec.cartan_unit_interval_parametric_smooth := by
  intro aux integrand h
  exact UnitIntervalParametricSmooth.contDiff_unitInterval integrand h

end Cartan.Proof
