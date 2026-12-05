import Mathlib
import Cartan.Lib.CompactMassCuts

noncomputable section

namespace Cartan.Spectral

open scoped InnerProductSpace

variable {Mass Index : Type*} [NormedAddCommGroup Mass] [InnerProductSpace ℝ Mass]
    {resolvent : Mass →L[ℝ] Mass} (basis : HilbertBasis Index ℝ Mass) (values : Index → ℝ)
    (hsym : resolvent.IsSymmetric) (heigen : ∀ i, resolvent (basis i) = values i • basis i)

private theorem basis_sq_sum (vector : Mass) :
    HasSum (fun i => (inner ℝ (basis i) vector) ^ 2) (‖vector‖ ^ 2) := by
  rw [← real_inner_self_eq_norm_sq]
  apply (basis.hasSum_inner_mul_inner vector vector).congr_fun
  intro i
  rw [real_inner_comm vector (basis i), pow_two]

include hsym heigen

private theorem inner_apply_diagonal (vector : Mass) (i : Index) :
    inner ℝ (basis i) (resolvent vector) = values i * inner ℝ (basis i) vector := by
  calc
    _ = inner ℝ (resolvent (basis i)) vector := (hsym (basis i) vector).symm
    _ = _ := by rw [heigen, real_inner_smul_left]

private theorem diagonal_pair_sum (vector : Mass) :
    HasSum (fun i => values i * (inner ℝ (basis i) vector) ^ 2)
      (inner ℝ vector (resolvent vector)) := by
  apply (basis.hasSum_inner_mul_inner vector (resolvent vector)).congr_fun
  intro i
  rw [inner_apply_diagonal basis values hsym heigen, real_inner_comm vector (basis i)]
  ring

theorem massModesBelow_complement_diagonal (hpos : ∀ i, 0 < values i)
    {shift cut : ℝ} {vector : Mass} (hv : vector ∈ (massModesBelow resolvent shift cut)ᗮ) :
    (shift + cut) * inner ℝ vector (resolvent vector) ≤ ‖vector‖ ^ 2 := by
  refine hasSum_le ?_ ((diagonal_pair_sum basis values hsym heigen vector).mul_left (shift + cut))
    (basis_sq_sum basis vector)
  intro i
  by_cases hcut : (values i)⁻¹ - shift < cut
  · have hmem := eigenspace_le_massModesBelow (resolvent := resolvent) (hpos i) hcut
      (Module.End.mem_eigenspace_iff.mpr (heigen i))
    have hz := (Submodule.mem_orthogonal _ _).mp hv _ hmem
    simp [hz]
  · have hscalar : (shift + cut) * values i ≤ 1 := by
      apply (le_div_iff₀ (hpos i)).mp
      rw [one_div]
      linarith [le_of_not_gt hcut]
    simpa only [← mul_assoc, one_mul] using
      mul_le_mul_of_nonneg_right hscalar (sq_nonneg (inner ℝ (basis i) vector))

theorem massModesBelow_strict_diagonal (hpos : ∀ i, 0 < values i)
    {shift cut : ℝ} {vector : Mass} (hv : vector ∈ massModesBelow resolvent shift cut)
    (hne : vector ≠ 0) : inner ℝ vector (resolvent vector) < (shift + cut) * ‖resolvent vector‖ ^ 2 := by
  let coeff := fun i => inner ℝ (basis i) vector
  have hstrict (i) (hcoeff : coeff i ≠ 0) : 1 < (shift + cut) * values i := by
    have hcut : (values i)⁻¹ - shift < cut := by
      by_contra hout
      have hort := eigenspace_le_massModesBelow_orthogonal hsym hout
        (Module.End.mem_eigenspace_iff.mpr (heigen i))
      exact hcoeff ((Submodule.mem_orthogonal' _ _).mp hort _ hv)
    apply (div_lt_iff₀ (hpos i)).mp
    rw [one_div]
    linarith
  obtain ⟨index, hindex⟩ : ∃ i, coeff i ≠ 0 := by
    by_contra! hall
    apply hne
    apply basis.repr.injective
    ext i
    simpa [coeff, HilbertBasis.repr_apply_apply] using hall i
  have hterm (i) (hcoeff : coeff i ≠ 0) :
      values i * coeff i ^ 2 < (shift + cut) * (values i * coeff i) ^ 2 := by
    have h := mul_lt_mul_of_pos_right (hstrict i hcoeff)
      (mul_pos (hpos i) (sq_pos_of_ne_zero hcoeff))
    nlinarith only [h]
  have hnorm : HasSum (fun i => (values i * coeff i)^2) (‖resolvent vector‖^2) := by
    apply (basis_sq_sum basis (resolvent vector)).congr_fun
    intro i
    rw [inner_apply_diagonal basis values hsym heigen]
  refine hasSum_lt (i := index) ?_ (hterm index hindex)
    (diagonal_pair_sum basis values hsym heigen vector) (hnorm.mul_left (shift + cut))
  intro i
  by_cases hz : coeff i = 0
  · change values i * coeff i ^ 2 ≤ (shift + cut) * (values i * coeff i) ^ 2
    simp [hz]
  · exact (hterm i hz).le

theorem mass_resolvent_gap_estimate (hpos : ∀ i, 0 < values i) {shift gap : ℝ}
    (hgap : 0 < gap) (hsep : ∀ i, gap ≤ |(values i)⁻¹ - shift|) (vector : Mass) :
    gap * ‖resolvent vector‖ ≤ ‖vector - shift • resolvent vector‖ := by
  have hsquare : gap ^ 2 * ‖resolvent vector‖ ^ 2 ≤ ‖vector - shift • resolvent vector‖ ^ 2 := by
    refine hasSum_le ?_ ((basis_sq_sum basis (resolvent vector)).mul_left (gap ^ 2))
      (basis_sq_sum basis (vector - shift • resolvent vector))
    intro i
    have habs : |(values i)⁻¹ - shift| * values i = |1 - shift * values i| := by
      conv_lhs => rhs; rw [← abs_of_pos (hpos i)]
      rw [← abs_mul, sub_mul, inv_mul_cancel₀ (hpos i).ne']
    have h := mul_le_mul_of_nonneg_right (hsep i) (hpos i).le
    rw [habs] at h
    have hs := mul_self_le_mul_self (mul_nonneg hgap.le (hpos i).le) h
    simp only [← sq, sq_abs] at hs
    have hc := mul_le_mul_of_nonneg_right hs (sq_nonneg (inner ℝ (basis i) vector))
    simp only [inner_sub_right, real_inner_smul_right, inner_apply_diagonal basis values hsym heigen]
    nlinarith only [hc]
  nlinarith [norm_nonneg (vector - shift • resolvent vector), norm_nonneg (resolvent vector),
    mul_nonneg hgap.le (norm_nonneg (resolvent vector))]

end Cartan.Spectral
