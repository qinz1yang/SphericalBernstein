import Cartan.Lib.PhysicalJetSmoothness
import Cartan.Lib.WeakDivergenceTranslations

noncomputable section

open Set Filter MeasureTheory InnerProductSpace DifferentialGeometry.Analysis.Schauder
open scoped ContDiff Topology

namespace Cartan.ScalarSlopeEquationSmoothness

open DivergenceJets

variable {dim : ℕ} {domain : Set (Space dim)} {graph : Space dim → ℝ}
  {flux : Space dim → Space dim} {source : Jet dim → ℝ}

def WeakEquation (domain : Set (Space dim)) (flux : Space dim → Space dim) (source : Jet dim → ℝ)
    (graph : Space dim → ℝ) : Prop :=
  ∀ test : Space dim → ℝ, ContDiff ℝ 1 test → HasCompactSupport test → tsupport test ⊆ domain →
    (∫ pos in domain, fderiv ℝ test pos (flux (gradient graph pos))) =
      -∫ pos in domain, source (firstJet graph pos) * test pos

theorem weak_slope_equation (openDomain : IsOpen domain) (reg : ContDiffOn ℝ 2 graph domain)
    (fluxReg : ContDiff ℝ ∞ flux) (sourceReg : ContDiff ℝ ∞ source)
    (equation : WeakEquation domain flux source graph) (direction : Space dim)
    (test : Space dim → Space 1) (testReg : ContDiff ℝ 1 test) (compact : HasCompactSupport test)
    (inside : tsupport test ⊆ domain) :
    (∫ pos in domain, principalPair (fderiv ℝ flux (gradient graph pos))
      (fderiv ℝ (scalarLine ∘ directionalSlope graph direction) pos) (fderiv ℝ test pos)) =
      ∫ pos in domain, forcingPair (source (firstJet graph pos) • direction) (fderiv ℝ test pos) := by
  let probe := scalarLine.symm ∘ test
  have probeReg : ContDiff ℝ 1 probe := scalarLine.symm.toContinuousLinearEquiv.contDiff.comp testReg
  have jetReg : ContDiffOn ℝ 1 (firstJet graph) domain := fun pos member =>
    (contDiffAt_firstJet (reg.contDiffAt (openDomain.mem_nhds member))).contDiffWithinAt
  have gradReg : ContDiffOn ℝ 1 (gradient graph) domain := contDiff_snd.comp_contDiffOn (contDiff_snd.comp_contDiffOn jetReg)
  have derived := WeakDivergenceTranslations.linearized_weak openDomain ((fluxReg.of_le (by simp)).comp_contDiffOn gradReg)
    ((sourceReg.of_le (by simp)).comp_contDiffOn jetReg) equation probeReg
    (compact.comp_left scalarLine.symm.map_zero) ((tsupport_comp_subset scalarLine.symm.map_zero test).trans inside) direction
  calc
    _ = ∫ pos in domain, fderiv ℝ probe pos (fderiv ℝ (flux ∘ gradient graph) pos direction) := by
      apply setIntegral_congr_fun openDomain.measurableSet
      intro pos member
      have here := reg.contDiffAt (openDomain.mem_nhds member)
      have slopeReg : DifferentiableAt ℝ (directionalSlope graph direction) pos :=
        ((here.fderiv_right (m := 1) (by decide)).clm_apply contDiffAt_const).differentiableAt one_ne_zero
      change inner ℝ (fderiv ℝ flux (gradient graph pos)
        (lineGradient (fderiv ℝ (scalarLine ∘ directionalSlope graph direction) pos)))
          (lineGradient (fderiv ℝ test pos)) = fderiv ℝ probe pos (fderiv ℝ (flux ∘ gradient graph) pos direction)
      rw [lineGradient_encode slopeReg, lineGradient_decode (testReg.differentiable one_ne_zero pos), real_inner_comm,
        inner_gradient_left, fderiv_comp pos (fluxReg.differentiable (by simp) _) ((gradReg.contDiffAt
          (openDomain.mem_nhds member)).differentiableAt one_ne_zero), ContinuousLinearMap.comp_apply,
        fderiv_gradient_apply here]
    _ = _ := derived.trans (setIntegral_congr_fun openDomain.measurableSet (fun pos _ => by
      change _ = inner ℝ (source (firstJet graph pos) • direction) (lineGradient (fderiv ℝ test pos))
      rw [lineGradient_decode (testReg.differentiable one_ne_zero pos), real_inner_smul_left,
        real_inner_comm, inner_gradient_left]
      rfl))

theorem smooth_of_holder_two (dimension : 1 ≤ dim) (openDomain : IsOpen domain)
    (fluxReg : ContDiff ℝ ∞ flux) (sourceReg : ContDiff ℝ ∞ source) {lower : ℝ} (positive : 0 < lower)
    (elliptic : ∀ pos ∈ domain, ∀ vec, lower * ‖vec‖ ^ 2 ≤ inner ℝ (fderiv ℝ flux (gradient graph pos) vec) vec)
    (start : LocalHolder 2 (1 / 2) graph domain) (equation : WeakEquation domain flux source graph) :
    ContDiffOn ℝ ∞ graph domain := by
  have gain (order : ℕ) (orderPos : 1 ≤ order) (prev : LocalHolder (order + 1) (1 / 2) graph domain) :
      LocalHolder (order + 2) (1 / 2) graph domain := by
    have jetReg := localHolder_firstJet openDomain (by norm_num : 0 < (1 / 2 : ℝ)) (by norm_num) prev
    have pieces := (isLocallyHolderCk_succ_iff_fderiv dim ℝ order (1 / 2) graph domain openDomain).2.1 prev
    apply (isLocallyHolderCk_succ_iff_fderiv dim ℝ (order + 1) (1 / 2) graph domain openDomain).2.2
    refine ⟨pieces.1, fun index => ?_⟩
    let principal := fun pos => principalPair (fderiv ℝ flux (gradient graph pos))
    let forcing := fun pos => forcingPair (source (firstJet graph pos) • axis index)
    let value := directionalSlope graph (axis index)
    have coercive (pos) (member : pos ∈ domain) (form : LineJet dim) : lower * ‖form‖ ^ 2 ≤ principal pos form form := by
      rw [← norm_lineGradient form]
      exact elliptic pos member _
    have coeffReg (left right : LineJet dim) : LocalHolder order (1 / 2) (fun pos => principal pos left right) domain := by
      let transform := fun jet : Jet dim => inner ℝ (fderiv ℝ flux jet.2.2 (lineGradient left)) (lineGradient right)
      have transformReg : ContDiff ℝ ∞ transform := ((((fluxReg.fderiv_right (m := ∞) (by simp)).comp
        (contDiff_snd.comp contDiff_snd)).clm_apply contDiff_const).inner ℝ contDiff_const)
      exact localHolder_smooth_comp (value := firstJet graph) (transform := transform) openDomain isOpen_univ
        (mapsTo_univ ..) (by norm_num) (by norm_num) jetReg transformReg.contDiffOn
    have rhsReg (form : LineJet dim) : LocalHolder order (1 / 2) (fun pos => forcing pos form) domain := by
      let transform := fun jet => inner ℝ (source jet • axis index) (lineGradient form)
      have transformReg : ContDiff ℝ ∞ transform := (sourceReg.smul contDiff_const).inner ℝ contDiff_const
      exact localHolder_smooth_comp (value := firstJet graph) (transform := transform) openDomain isOpen_univ
        (mapsTo_univ ..) (by norm_num) (by norm_num) jetReg transformReg.contDiffOn
    have encoded := localHolder_smooth_comp (transform := scalarLine) openDomain isOpen_univ (mapsTo_univ value _)
      (by norm_num) (by norm_num) (pieces.2 index) scalarLine.toContinuousLinearEquiv.contDiff.contDiffOn
    have next := legendre_system_higher_regularity dim 1 dimension (1 / 2) (by norm_num) (by norm_num) order orderPos
      domain lower principal forcing (scalarLine ∘ value) openDomain positive coercive coeffReg rhsReg encoded
      (weak_slope_equation openDomain start.1 fluxReg sourceReg equation (axis index))
    apply localHolder_congr openDomain _ (localHolder_smooth_comp (transform := scalarLine.symm) openDomain isOpen_univ
      (mapsTo_univ _ _) (by norm_num) (by norm_num) next scalarLine.symm.toContinuousLinearEquiv.contDiff.contDiffOn)
    exact fun pos _ => (scalarLine.symm_apply_apply _).symm
  have allOrders (count : ℕ) : LocalHolder (count + 2) (1 / 2) graph domain := by
    induction count with
    | zero => exact start
    | succ count previous => exact gain (count + 1) (by omega) previous
  exact contDiffOn_infty.mpr (fun count => (allOrders count).1.of_le (by exact_mod_cast Nat.le_add_right count 2))

end Cartan.ScalarSlopeEquationSmoothness
