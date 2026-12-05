import Cartan.Spec.spectral_compact_mass_resolvent_minmax
import Cartan.Lib.CompactMassEigenbasis
import Cartan.Lib.MassGapInverse
import Cartan.Lib.MassHilbertDiagonal
import Cartan.Lib.MassPlaneComparison

noncomputable section

namespace Cartan.Proof

open Cartan.Spectral

theorem spectral_compact_mass_resolvent_minmax : Cartan.Spec.spectral_compact_mass_resolvent_minmax := by
  intro Energy Mass _ _ _ _ _ _ inclusion form shift coercivity hinj hdense hcompact hsym hpos hbound
  obtain ⟨solve, hsolve, hcompactR, hadjoint, hinjR, hpositive⟩ :=
    exists_coercive_mass_solve inclusion form shift coercivity hinj hdense hcompact hsym hpos hbound
  let resolvent := inclusion.comp solve
  have hsymR : resolvent.IsSymmetric := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hadjoint
  let Index := Σ eigen : Module.End.Eigenvalues resolvent.toLinearMap,
    Fin (Module.finrank ℝ (Module.End.eigenspace resolvent.toLinearMap eigen.val))
  let basis : HilbertBasis Index ℝ Mass :=
    CompactMass.eigenvectorHilbertBasisSigma resolvent hcompactR hsymR hinjR
  let values : Index → ℝ := fun index => index.1.val
  have heigen (index : Index) : resolvent (basis index) = values index • basis index := by
    apply Module.End.mem_eigenspace_iff.mp
    change CompactMass.eigenvectorHilbertBasisSigma resolvent hcompactR hsymR hinjR index ∈ _
    rw [CompactMass.eigenvectorHilbertBasisSigma_apply]
    exact (CompactMass.eigenspaceOrthonormalBasis resolvent hcompactR hinjR index.1 index.2).property
  have hvalues (index : Index) : 0 < values index := by
    have hp := hpositive (basis index)
    change 0 ≤ inner ℝ (resolvent (basis index)) (basis index) at hp
    rw [heigen, real_inner_smul_left, real_inner_self_eq_norm_sq,
      basis.orthonormal.norm_eq_one index, one_pow, mul_one] at hp
    exact lt_of_le_of_ne hp (CompactMass.eigenvalue_ne_zero_of_injective resolvent hinjR index.1).symm
  have hfinite (cut : ℝ) : FiniteDimensional ℝ (massModesBelow resolvent shift cut) :=
    finiteDimensional_massModesBelow hcompactR hsymR shift cut
  have hshifted (x : Energy) : 0 ≤ shiftedMassForm inclusion form shift x x := by
    rw [shiftedMassForm_apply, real_inner_self_eq_norm_sq]
    exact (mul_nonneg hpos.le (sq_nonneg _)).trans (hbound x)
  have hsymm (x y : Energy) : shiftedMassForm inclusion form shift x y =
      shiftedMassForm inclusion form shift y x := by
    simp only [shiftedMassForm_apply, hsym x y, real_inner_comm (inclusion x) (inclusion y)]
  have hform (x : Energy) (cut : ℝ) : form x x - cut * ‖inclusion x‖^2 =
      shiftedMassForm inclusion form shift x x - (shift + cut) * ‖inclusion x‖^2 := by
    rw [shiftedMassForm_apply, real_inner_self_eq_norm_sq]
    ring
  have hmin (cut : ℝ) (count : ℕ) :
      HasNegativePlane (fun x => form x x - cut * ‖inclusion x‖^2) count ↔
        count ≤ Module.finrank ℝ (massModesBelow resolvent shift cut) := by
    let := hfinite cut
    have hsolveInj : Function.Injective solve := (show Function.Injective (inclusion ∘ solve) from hinjR).of_comp
    refine hasNegativePlane_iff_le_projected_finrank inclusion solve hsolveInj _ _ ?_ ?_ count
    · intro state hperp
      rw [hform]
      exact massForm_nonneg_of_complement_bound inclusion solve _ hshifted hsymm hsolve
        (shift + cut) state (massModesBelow_complement_diagonal basis values hsymR heigen hvalues hperp)
    · intro load hmem hne
      rw [hform, hsolve]
      exact sub_neg.mpr (massModesBelow_strict_diagonal basis values hsymR heigen hvalues hmem hne)
  refine ⟨resolvent, ⟨solve, rfl, ?_⟩, hcompactR, hadjoint, hinjR, hpositive,
    fun cut => ⟨hfinite cut, hmin cut⟩, ?_⟩
  · intro load test
    simpa [shiftedMassForm_apply] using hsolve load test
  · intro gap count hgap hbracket
    have hlo : count ≤ Module.finrank ℝ (massModesBelow resolvent shift (-gap)) :=
      (hmin (-gap) count).mp (by simpa using hbracket.2)
    have hhi : Module.finrank ℝ (massModesBelow resolvent shift gap) ≤ count := by
      have hn : ¬ count + 1 ≤ Module.finrank ℝ (massModesBelow resolvent shift gap) :=
        fun h => hbracket.1 ((hmin gap (count + 1)).mpr h)
      omega
    let := hfinite gap
    have heq : massModesBelow resolvent shift (-gap) = massModesBelow resolvent shift gap :=
      Submodule.eq_of_le_of_finrank_le (massModesBelow_mono (by linarith)) (hhi.trans hlo)
    exact exists_mass_inverse_of_gap_estimate inclusion form solve shift gap hsolve hcompactR hgap
      (mass_resolvent_gap_estimate basis values hsymR heigen hvalues hgap
        (fun index => mass_gap_of_equal_cuts hsymR heq (hvalues index) index.1.property))

end Cartan.Proof
