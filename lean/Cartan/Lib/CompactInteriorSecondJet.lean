import Cartan.Lib.FrozenGradientSystem

noncomputable section

open Metric Cartan.DivergenceJets Set Cartan.EllipticRegularity InnerProductSpace
open scoped Topology ContDiff

namespace Cartan.CompactInteriorSecondJet

theorem compact_holder_of_local {Domain Target : Type*} [NormedAddCommGroup Domain] [NormedAddCommGroup Target]
    {value : Domain → Target} {carrier : Set Domain} {exponent size : ℝ} (compact : IsCompact carrier)
    (exponentNonneg : 0 ≤ exponent) (sizeNonneg : 0 ≤ size) (sup : ∀ pos ∈ carrier, ‖value pos‖ ≤ size)
    (patch : ∀ pos ∈ carrier, ∃ radius : ℝ, 0 < radius ∧ ∃ cap : ℝ,
      ∀ point ∈ ball pos radius, ∀ other ∈ ball pos radius, ‖value point - value other‖ ≤ cap * ‖point - other‖ ^ exponent) :
    ∃ bound : ℝ, ∀ point ∈ carrier, ∀ other ∈ carrier, ‖value point - value other‖ ≤ bound * ‖point - other‖ ^ exponent := by
  classical
  choose rad positive cap estimate using fun pos : carrier => patch pos pos.property
  let patchSet := fun pos : carrier => ball (pos : Domain) (rad pos)
  have covered : carrier ⊆ ⋃ pos, patchSet pos := fun pos mem => mem_iUnion.mpr
    ⟨⟨pos, mem⟩, mem_ball_self (positive ⟨pos, mem⟩)⟩
  obtain ⟨chosen, covers⟩ := compact.elim_finite_subcover patchSet (fun _ => isOpen_ball) covered
  have subcover : carrier ⊆ ⋃ index : chosen, patchSet index.val := by
    simpa only [iUnion_subtype, Finset.mem_coe] using covers
  obtain ⟨sep, sepPos, near⟩ := lebesgue_number_lemma_of_metric compact (fun _ => isOpen_ball) subcover
  let localCap := ∑ index ∈ chosen, |cap index|
  let farCap := (2 * size) / sep ^ exponent
  refine ⟨max localCap farCap, fun point mem other otherMem => ?_⟩
  by_cases small : ‖point - other‖ < sep
  · obtain ⟨index, both⟩ := near point mem
    have bothOther : other ∈ ball point sep := by rwa [mem_ball, dist_comm, dist_eq_norm]
    apply (estimate index.val _ (both (mem_ball_self sepPos)) _ (both bothOther)).trans
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (norm_nonneg _) _)
    exact ((le_abs_self _).trans (Finset.single_le_sum (f := fun idx => |cap idx|) (fun _ _ => abs_nonneg _) index.property)).trans (le_max_left ..)
  · have sepPower := Real.rpow_pos_of_pos sepPos exponent
    have farNonneg : 0 ≤ farCap := div_nonneg (by positivity) sepPower.le
    calc
      _ ≤ ‖value point‖ + ‖value other‖ := norm_sub_le ..
      _ ≤ 2 * size := by linarith [sup _ mem, sup _ otherMem]
      _ = farCap * sep ^ exponent := (div_mul_cancel₀ _ sepPower.ne').symm
      _ ≤ max localCap farCap * ‖point - other‖ ^ exponent := mul_le_mul (le_max_right ..)
        (Real.rpow_le_rpow sepPos.le (le_of_not_gt small) exponentNonneg) sepPower.le (farNonneg.trans (le_max_right ..))

theorem hessian_difference_le {dim : ℕ} {value : Space dim → ℝ} {point other : Space dim}
    (regPoint : ContDiffAt ℝ 2 value point) (regOther : ContDiffAt ℝ 2 value other) :
    ‖iteratedFDeriv ℝ 2 value point - iteratedFDeriv ℝ 2 value other‖ ≤
      ‖fderiv ℝ (gradient value) point - fderiv ℝ (gradient value) other‖ := by
  apply ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _)
  intro args
  rw [ContinuousMultilinearMap.sub_apply, iteratedFDeriv_two_apply, iteratedFDeriv_two_apply,
    ← FrozenGradientSystem.inner_fderiv_gradient regPoint, ← FrozenGradientSystem.inner_fderiv_gradient regOther,
    ← inner_sub_left, Fin.prod_univ_two]
  let delta := fderiv ℝ (gradient value) point - fderiv ℝ (gradient value) other
  change ‖inner ℝ (delta (args 0)) (args 1)‖ ≤ _
  calc
    _ ≤ ‖delta (args 0)‖ * ‖args 1‖ := norm_inner_le_norm ..
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (delta.le_opNorm _) (norm_nonneg _)

theorem compact_jet_bound {dim : ℕ} {value : Space dim → ℝ} {carrier outer : Set (Space dim)}
    (openOuter : IsOpen outer) (inside : carrier ⊆ outer) (compact : IsCompact carrier)
    (regular : ContDiffOn ℝ 2 value outer) {exponent cap : ℝ}
    (holder : ∀ point ∈ carrier, ∀ other ∈ carrier, ‖fderiv ℝ (gradient value) point - fderiv ℝ (gradient value) other‖ ≤
      cap * ‖point - other‖ ^ exponent) :
    ∃ bound : ℝ, 0 ≤ bound ∧ HolderJetBound carrier 2 exponent bound value := by
  classical
  have each (index : Fin 3) : ∃ size : ℝ, ∀ pos ∈ carrier, ‖iteratedFDeriv ℝ index.val value pos‖ ≤ size := by
    apply compact.exists_bound_of_continuousOn
    intro point mem
    exact ((regular.contDiffAt (openOuter.mem_nhds (inside mem))).continuousAt_iteratedFDeriv
      (by exact_mod_cast (show index.val ≤ 2 by omega))).continuousWithinAt
  choose sizes bounds using each
  let bound := max (∑ index, |sizes index|) |cap|
  have capLe : cap ≤ bound := (le_abs_self _).trans (le_max_right ..)
  refine ⟨bound, (abs_nonneg cap).trans (le_max_right ..), regular.mono inside, ?_, ?_⟩
  · intro degree leTwo pos mem
    let index : Fin 3 := ⟨degree, by omega⟩
    exact (bounds index pos mem).trans (((le_abs_self _).trans (Finset.single_le_sum (f := fun idx => |sizes idx|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ index))).trans (le_max_left ..))
  · intro point mem other otherMem
    exact (hessian_difference_le (regular.contDiffAt (openOuter.mem_nhds (inside mem)))
      (regular.contDiffAt (openOuter.mem_nhds (inside otherMem)))).trans ((holder point mem other otherMem).trans
        (mul_le_mul_of_nonneg_right capLe (Real.rpow_nonneg (norm_nonneg _) _)))

end Cartan.CompactInteriorSecondJet
