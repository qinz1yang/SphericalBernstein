import Cartan.Lib.EllipticInteriorRegularity

noncomputable section

open Set Cartan.DivergenceJets Cartan.EllipticRegularity
open scoped ContDiff

namespace Cartan.SchauderAffineJetBounds

variable {dim amb : ℕ} {domain : Set (Space dim)}

theorem affine_jets (project : Space amb →L[ℝ] Space dim) (origin : Space amb)
    (openSet : IsOpen domain) {beta bound : ℝ} (betaNonneg : 0 ≤ beta) (boundNonneg : 0 ≤ bound) :
    ∃ cap : ℝ, 0 ≤ cap ∧ ∀ value : Space dim → ℝ,
      (∀ index ≤ 2, HolderJetBound domain index beta bound value) → ∀ index ≤ 2,
      HolderJetBound ((fun point => project (point - origin)) ⁻¹' domain) index beta cap
        (fun point => value (project (point - origin))) := by
  let coord (point : Space amb) := project (point - origin)
  let factor := (1 + ‖project‖) ^ 2
  let size := bound * factor
  have factorNonneg : 0 ≤ factor := sq_nonneg _
  have sizeNonneg : 0 ≤ size := mul_nonneg boundNonneg factorNonneg
  have powerNonneg := Real.rpow_nonneg (norm_nonneg project) beta
  refine ⟨max size (size * ‖project‖ ^ beta), sizeNonneg.trans (le_max_left ..), ?_⟩
  intro value jets
  have openPre := openSet.preimage project.continuous
  have regCoord : ContDiff ℝ 2 coord := project.contDiff.comp (contDiff_id.sub contDiff_const)
  have formula (degree : ℕ) (degreeLe : degree ≤ 2) (point : Space amb) (inside : coord point ∈ domain) :
      iteratedFDeriv ℝ degree (fun arg => value (coord arg)) point =
        (iteratedFDeriv ℝ degree value (coord point)).compContinuousLinearMap (fun _ => project) := by
    change iteratedFDeriv ℝ degree (fun arg => (value ∘ project) (arg - origin)) point = _
    rw [iteratedFDeriv_comp_sub, ← iteratedFDerivWithin_of_isOpen degree openPre (show point - origin ∈ project ⁻¹' domain from inside),
      project.iteratedFDerivWithin_comp_right (jets 2 le_rfl).regular openSet.uniqueDiffOn
        openPre.uniqueDiffOn inside (by exact_mod_cast degreeLe), iteratedFDerivWithin_of_isOpen degree openSet inside]
  have factorLe (degree : ℕ) (degreeLe : degree ≤ 2) : ‖project‖ ^ degree ≤ factor := by
    dsimp [factor]
    interval_cases degree <;> nlinarith [norm_nonneg project, sq_nonneg ‖project‖]
  have pullBound (degree : ℕ) (degreeLe : degree ≤ 2) (point : Space amb) (inside : coord point ∈ domain) :
      ‖iteratedFDeriv ℝ degree (fun arg => value (coord arg)) point‖ ≤ size := by
    rw [formula degree degreeLe point inside]
    have op := (iteratedFDeriv ℝ degree value (coord point)).norm_compContinuousLinearMap_le
      (fun _ : Fin degree => project)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at op
    exact op.trans (mul_le_mul ((jets 2 le_rfl).bounded degree degreeLe _ inside)
      (factorLe degree degreeLe) (by positivity) boundNonneg)
  intro index indexLe
  refine ⟨(jets index indexLe).regular.comp (regCoord.of_le (by exact_mod_cast indexLe)).contDiffOn
    (fun _ member => member), fun degree degreeLe point inside =>
      (pullBound degree (degreeLe.trans indexLe) point inside).trans (le_max_left ..), ?_⟩
  intro point pointMem other otherMem
  change ‖iteratedFDeriv ℝ index (fun arg => value (coord arg)) point -
    iteratedFDeriv ℝ index (fun arg => value (coord arg)) other‖ ≤ _
  rw [formula index indexLe point pointMem, formula index indexLe other otherMem]
  let first := iteratedFDeriv ℝ index value (coord point)
  let second := iteratedFDeriv ℝ index value (coord other)
  have diffId : first.compContinuousLinearMap (fun _ => project) -
      second.compContinuousLinearMap (fun _ => project) =
      (first - second).compContinuousLinearMap (fun _ => project) := by ext args; rfl
  change ‖first.compContinuousLinearMap (fun _ => project) - second.compContinuousLinearMap (fun _ => project)‖ ≤ _
  rw [diffId]
  have op := (first - second).norm_compContinuousLinearMap_le (fun _ : Fin index => project)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at op
  have distance : ‖coord point - coord other‖ ≤ ‖project‖ * ‖point - other‖ := by
    simpa [coord, ← map_sub, sub_sub_sub_cancel_right] using project.le_opNorm (point - other)
  have power := Real.rpow_le_rpow (norm_nonneg _) distance betaNonneg
  rw [Real.mul_rpow (norm_nonneg _) (norm_nonneg _)] at power
  calc
    _ ≤ ‖first - second‖ * ‖project‖ ^ index := op
    _ ≤ (bound * (‖project‖ ^ beta * ‖point - other‖ ^ beta)) * factor := by
      apply mul_le_mul _ (factorLe index indexLe) (by positivity) (by positivity)
      exact ((jets index indexLe).holder _ pointMem _ otherMem).trans
        (mul_le_mul_of_nonneg_left power boundNonneg)
    _ = (size * ‖project‖ ^ beta) * ‖point - other‖ ^ beta := by dsimp [size]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg (norm_nonneg _) _)

end Cartan.SchauderAffineJetBounds
