import Cartan.Spec.lipschitz_nondivergence_hessian_one_eighth
import Cartan.Lib.InteriorHessianLimit

noncomputable section

open Cartan.DivergenceJets Cartan.EllipticRegularity Cartan.FrozenGradientSystem
open Set Metric InnerProductSpace Filter
open scoped Topology ContDiff

set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

namespace Cartan.Proof

private theorem zero_jet_lipschitz {dim : ℕ} {Target : Type*} [NormedAddCommGroup Target] [NormedSpace ℝ Target]
    {domain : Set (Space dim)} {cap : ℝ} {value : Space dim → Target}
    (bound : HolderJetBound domain 0 1 cap value) {point other : Space dim} (mem : point ∈ domain) (inside : other ∈ domain) :
    ‖value point - value other‖ ≤ cap * ‖point - other‖ := by
  simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, ← map_sub, LinearIsometryEquiv.norm_map,
    Real.rpow_one] using bound.holder point mem other inside

theorem lipschitz_nondivergence_hessian_one_eighth : Cartan.Spec.lipschitz_nondivergence_hessian_one_eighth := by
  intro dim lower upper data coeff rhs sol dimension lowerPos upperBound
  dsimp only
  intro equation coeffJet rhsJet
  let cut : ContDiffBump (0 : Space dim) := ⟨7 / 4, 15 / 8, by norm_num, by norm_num⟩
  let value : Space dim → ℝ := ⇑cut * sol
  have compact : HasCompactSupport value := cut.hasCompactSupport.mul_right
  have valReg : ContDiff ℝ 2 value := by
    apply contDiff_iff_contDiffAt.mpr
    intro pos
    by_cases mem : pos ∈ ball (0 : Space dim) 2
    · exact cut.contDiffAt.mul (equation.regular.contDiffAt (isOpen_ball.mem_nhds mem))
    · have outside : pos ∉ tsupport value := by
        intro hp
        have cutMem : pos ∈ tsupport (⇑cut) := tsupport_mul_subset_left hp
        rw [cut.tsupport_eq] at cutMem
        exact mem (closedBall_subset_ball (by norm_num [cut] : cut.rOut < 2) cutMem)
      exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp outside)
  have localEq (pos) (mem : pos ∈ ball (0 : Space dim) (7 / 4)) : value =ᶠ[𝓝 pos] sol := by
    filter_upwards [cut.eventuallyEq_one_of_mem_ball mem] with loc same
    change cut loc * sol loc = sol loc
    change cut loc = 1 at same
    rw [same, one_mul]
  let field := gradient value
  let decode := (toDual ℝ (Space dim)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have fieldReg : ContDiff ℝ 1 field := decode.contDiff.comp (valReg.fderiv_right (by decide))
  have fieldCompact : HasCompactSupport field := (compact.fderiv ℝ).comp_left (g := decode) (map_zero _)
  obtain ⟨height, sup⟩ := fieldReg.continuous.bounded_above_of_compact_support fieldCompact
  obtain ⟨hess, supJac⟩ := (fieldReg.continuous_fderiv one_ne_zero).bounded_above_of_compact_support (fieldCompact.fderiv ℝ)
  have dataPos : 0 ≤ data := (norm_nonneg _).trans (coeffJet.bounded 0 le_rfl 0 (mem_ball_self (by norm_num)))
  have inside : ball (0 : Space dim) (7/4) ⊆ ball 0 2 := ball_subset_ball (by norm_num)
  have core : closedBall (0 : Space dim) 1 ⊆ ball 0 (7/4) := closedBall_subset_ball (by norm_num)
  have solved (pos) (mem : pos ∈ ball (0 : Space dim) (7/4)) : tracePair (coeff pos) (fderiv ℝ field pos) = rhs pos := by
    rw [show field = gradient value from rfl, tracePair_hessian valReg.contDiffAt,
      ((localEq pos mem).iteratedFDeriv (𝕜 := ℝ) 2).eq_of_nhds]
    exact equation.equation pos (inside mem)
  obtain ⟨cap, estimate⟩ := InteriorHessianLimit.closedBall_jacobian_holder (by omega : 1 ≤ dim) lowerPos fieldReg
    (fun pos => (sup pos).trans (le_max_left height hess)) (fun pos => (supJac pos).trans (le_max_right height hess))
    (fun _ => gradient_symmetric valReg.contDiffAt) (fun pos mem vec => (equation.elliptic pos (inside (core mem)) vec).1)
    dataPos (fun pos mem => by simpa using coeffJet.bounded 0 le_rfl pos (inside mem))
    (fun _ mem _ otherMem => zero_jet_lipschitz coeffJet (inside mem) (inside otherMem))
    (fun _ mem _ otherMem => zero_jet_lipschitz rhsJet (inside mem) (inside otherMem)) solved
  obtain ⟨bound, nonneg, jet⟩ := CompactInteriorSecondJet.compact_jet_bound isOpen_univ (subset_univ _)
    (isCompact_closedBall (0 : Space dim) 1) valReg.contDiffOn estimate
  refine ⟨bound, nonneg, equation.regular.mono (ball_subset_ball (by norm_num)), ?_, ?_⟩
  · intro degree leTwo pos mem
    rw [← ((localEq pos (core (ball_subset_closedBall mem))).iteratedFDeriv (𝕜 := ℝ) degree).eq_of_nhds]
    exact jet.bounded degree leTwo pos (ball_subset_closedBall mem)
  · intro point mem other otherMem
    rw [← ((localEq point (core (ball_subset_closedBall mem))).iteratedFDeriv (𝕜 := ℝ) 2).eq_of_nhds,
      ← ((localEq other (core (ball_subset_closedBall otherMem))).iteratedFDeriv (𝕜 := ℝ) 2).eq_of_nhds]
    exact jet.holder point (ball_subset_closedBall mem) other (ball_subset_closedBall otherMem)

end Cartan.Proof
