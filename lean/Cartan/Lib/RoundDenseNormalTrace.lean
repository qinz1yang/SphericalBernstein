import Cartan.Lib.RoundNormalPatchShell
import Cartan.Lib.AngularAreaRegularity

noncomputable section

open Filter Set
open scoped Topology ContDiff Matrix InnerProductSpace
open Cartan.Round

namespace Cartan.RoundDenseNormalTrace

private def traceVector {dim amb : ℕ} (chart : Space dim → Space amb) (coord : Space dim) :=
  ∑ row, ∑ col, (metric chart coord)⁻¹ row col • second chart coord col row

private theorem traceVector_inner {dim amb : ℕ} (chart : Space dim → Space amb)
    (coord : Space dim) (normal : Space amb) :
    ⟪traceVector chart coord, normal⟫_ℝ = mean chart coord normal := by
  simp [traceVector, sum_inner, real_inner_smul_left, mean, shape, Matrix.trace, Matrix.mul_apply,
    secondForm]

private theorem smooth_first {dim amb : ℕ} {chart : Space dim → Space amb} {base : Space dim}
    (hs : ContDiffAt ℝ ∞ chart base) (idx : Fin dim) :
    ContDiffAt ℝ ∞ (fun coord => first chart coord idx) base :=
  (hs.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

private theorem continuousAt_traceVector {dim amb : ℕ} {chart : Space dim → Space amb} {base : Space dim}
    (hs : ContDiffAt ℝ ∞ chart base) (hinj : Function.Injective (fderiv ℝ chart base)) :
    ContinuousAt (traceVector chart) base := by
  have hmetric (row col : Fin dim) : ContDiffAt ℝ ∞ (fun coord => metric chart coord row col) base :=
    (smooth_first hs row).inner ℝ (smooth_first hs col)
  apply ContDiffAt.continuousAt (n := ∞) (𝕜 := ℝ)
  apply ContDiffAt.sum
  intro row _
  apply ContDiffAt.sum
  intro col _
  exact (Angular.contDiffAt_coordinateInv hmetric (Angular.metric_det_pos hinj).ne' row col).smul
    (smooth_first (smooth_first hs row) col)

private theorem span_le_perp {dim amb : ℕ} {family : Fin dim → Space amb} {test : Space amb}
    (hperp : ∀ idx, ⟪family idx, test⟫_ℝ = 0) :
    Submodule.span ℝ (range family) ≤ LinearMap.ker (innerₗ _ test) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨idx, rfl⟩
  exact (real_inner_comm _ _).trans (hperp idx)

private theorem independent_cons_of_pairing {dim amb : ℕ} {family : Fin dim → Space amb}
    (hindep : LinearIndependent ℝ family) (vec test : Space amb)
    (hpair : ⟪vec, test⟫_ℝ ≠ 0) (hperp : ∀ idx, ⟪family idx, test⟫_ℝ = 0) :
    LinearIndependent ℝ (Fin.cons vec family) := by
  apply hindep.finCons
  intro hmem
  exact hpair ((real_inner_comm _ _).trans (span_le_perp hperp hmem))

theorem mean_zero_of_frequently_normal {dim : ℕ} {chart : Space dim → Space (dim + 2)}
    {base : Space dim} (hs : ContDiffAt ℝ ∞ chart base)
    (hinj : Function.Injective (fderiv ℝ chart base)) (hunit : ∀ᶠ coord in 𝓝 base, ‖chart coord‖ = 1)
    (hfreq : ∃ᶠ coord in 𝓝 base, ∃ normal : Space (dim + 2),
      NormalAt ⟨chart, coord⟩ normal ∧ mean chart coord normal = 0)
    (normal : Space (dim + 2)) (hn : NormalAt ⟨chart, base⟩ normal) : mean chart base normal = 0 := by
  classical
  by_contra hmean
  let frame : Space dim → Fin (dim + 2) → Space (dim + 2) :=
    fun coord => Fin.cons (traceVector chart coord) (Fin.cons (chart coord) (first chart coord))
  have htan : LinearIndependent ℝ (first chart base) :=
    Matrix.linearIndependent_of_det_gram_ne_zero (𝕜 := ℝ) (Angular.metric_det_pos hinj).ne'
  have hrad : LinearIndependent ℝ (Fin.cons (chart base) (first chart base)) := by
    apply independent_cons_of_pairing htan _ (chart base)
    · simp [hunit.self_of_nhds]
    · exact fun idx => tangent_orthogonal_to_radius (hs.differentiableAt (by simp)) hunit (axis idx)
  have hfull : LinearIndependent ℝ (frame base) := by
    apply independent_cons_of_pairing hrad _ normal
    · rwa [traceVector_inner]
    · exact Fin.forall_fin_succ.mpr ⟨hn.2.1, hn.2.2⟩
  have hcont : ContinuousAt frame base :=
    (continuousAt_traceVector hs hinj).finCons (hs.continuousAt.finCons
      (continuousAt_pi.mpr fun idx => (smooth_first hs idx).continuousAt))
  have hevent : ∀ᶠ coord in 𝓝 base, LinearIndependent ℝ (frame coord) :=
    hcont hfull.eventually
  obtain ⟨coord, ⟨test, htest, htrace⟩, hframe⟩ := (hfreq.and_eventually hevent).exists
  have hperp : ∀ idx, ⟪frame coord idx, test⟫_ℝ = 0 := by
    intro idx
    refine Fin.cases ((traceVector_inner _ _ _).trans htrace) (fun rest => ?_) idx
    exact Fin.cases htest.2.1 htest.2.2 rest
  have htop := hframe.span_eq_top_of_card_eq_finrank' (by simp)
  have hmem : test ∈ Submodule.span ℝ (range (frame coord)) := htop ▸ Submodule.mem_top
  have hvan : ⟪test, test⟫_ℝ = 0 := span_le_perp hperp hmem
  simp [real_inner_self_eq_norm_sq, htest.1] at hvan

end Cartan.RoundDenseNormalTrace
