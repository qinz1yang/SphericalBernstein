import Cartan.Lib.FoldedClosedPhysicalTrace
import Cartan.Lib.BindingTraceCofactorChange

noncomputable section

open Function Matrix
open scoped InnerProductSpace

namespace Cartan.FoldedTraceReflectionLaw

open Folded FoldedPhysicalTraceFrame FoldedTraceMotion FoldedMeridianCofactor FoldedClosedPhysicalTrace

def basisChange (motion : Mirror) : SqMat 2 := Matrix.diagonal motion.rate

theorem rate_unit (motion : Mirror) (i : Fin 2) : motion.rate i ^ 2 = 1 := by
  unfold Mirror.rate
  split_ifs <;> norm_num

theorem basis_unit (motion : Mirror) : IsUnit (basisChange motion).det := by
  rw [basisChange, Matrix.det_diagonal, Fin.prod_univ_two, isUnit_iff_ne_zero]
  apply mul_ne_zero <;> intro zero
  · have eq := rate_unit motion 0; rw [zero] at eq; norm_num at eq
  · have eq := rate_unit motion 1; rw [zero] at eq; norm_num at eq

private theorem diagonal_entry (motion : Mirror) (matrix : SqMat 2) (i j : Fin 2) :
    ((basisChange motion)ᵀ * matrix * basisChange motion) i j = motion.rate i * matrix i j * motion.rate j := by
  simp [basisChange, Matrix.mul_diagonal, Matrix.diagonal_mul]

theorem meridian_covariant (motion : Mirror) {points : Field (Vec 4)} (equivariant : Transforms motion 1 points)
    (beta label : ℝ) : meridianTrace points (motion.beta beta,motion.label label) = motion.sign * meridianTrace points (beta,label) := by
  let before := (beta,label)
  let after := (motion.beta beta,motion.label label)
  let basis := basisChange motion
  have met : metric points after = basisᵀ * metric points before * basis := by
    ext i j
    rw [diagonal_entry]
    change ⟪derivAxis i points (motion.beta beta) (motion.label label), derivAxis j points (motion.beta beta) (motion.label label)⟫_ℝ = _
    rw [motion.partial equivariant i, motion.partial equivariant j, real_inner_smul_left, real_inner_smul_right, motion.inner]
    change _ = motion.rate i * ⟪derivAxis i points beta label, derivAxis j points beta label⟫_ℝ * motion.rate j
    ring
  have second : meridianForm points after = motion.sign • (basisᵀ * meridianForm points before * basis) := by
    ext i j
    change ⟪derivAxis i (derivAxis j points) (motion.beta beta) (motion.label label), compactNormal points (motion.beta beta) (motion.label label)⟫_ℝ =
      motion.sign * ((basisChange motion)ᵀ * meridianForm points before * basisChange motion) i j
    rw [diagonal_entry, motion.partial (motion.partial equivariant j) i, motion.normal equivariant, real_inner_smul_left, real_inner_smul_right, motion.inner]
    change _ = motion.sign * (motion.rate i * ⟪derivAxis i (derivAxis j points) beta label, compactNormal points beta label⟫_ℝ * motion.rate j)
    ring
  change (((metric points after)⁻¹) * meridianForm points after).trace = _
  rw [met, second, Matrix.mul_smul, Matrix.trace_smul, BindingTraceCofactorChange.trace_congruence _ _ _ (basis_unit motion)]
  rfl

private theorem scale_cancel (scale value denom : ℝ) (nz : scale ≠ 0) : (scale * value) / (scale * denom) = value / denom := by
  rw [mul_div_mul_left _ _ nz]

theorem gap_entry (motion : Mirror) (coord : Vec 4) (i : Fin 3) :
    gap (motion.linear coord).ofLp i = (match motion with
      | .axial => gap coord.ofLp i
      | .seam => gap coord.ofLp ((Equiv.swap 1 2) i)
      | .wall => (![1/2,2,-1] : Fin 3 → ℝ) i * gap coord.ofLp ((Equiv.swap 0 1) i)) := by
  change gap (motion.apply coord).ofLp i = _
  cases motion <;> fin_cases i <;> simp [Mirror.apply, gap, FoldedSignedAxialSlice.flipAxis, FoldedLabelReflection.mirror,
    Equiv.swap_apply_def, Fin.isValue] <;> ring_nf <;> norm_num <;> ring

private theorem gap_scale (scale : ℝ) (coord : Vec 4) (i : Fin 3) : gap (scale • coord).ofLp i = scale * gap coord.ofLp i := by
  fin_cases i <;> simp [gap] <;> ring

theorem gap_sums (motion : Mirror) (normal foot : Vec 4) :
    (∑ i : Fin 3, -(gap (motion.sign • motion.linear normal).ofLp i / gap (motion.linear foot).ofLp i)) =
    motion.sign * ∑ i : Fin 3, -(gap normal.ofLp i / gap foot.ofLp i) := by
  simp only [gap_scale, gap_entry, Fin.sum_univ_three]
  cases motion <;> simp [Mirror.sign, Equiv.swap_apply_def, scale_cancel, neg_div] <;> ring

private theorem axial_part (motion : Mirror) (normal foot : Vec 4) :
    -((motion.sign • motion.linear normal) 2) / (motion.linear foot) 2 = motion.sign * (-(normal 2) / foot 2) := by
  cases motion <;> simp [Mirror.sign, Mirror.linear, Mirror.apply, FoldedSignedAxialSlice.flipAxis, FoldedLabelReflection.mirror, div_neg, neg_div]

theorem trace_covariant (motion : Mirror) {points : Field (Vec 4)} (equivariant : Transforms motion 1 points)
    (dim : ℕ) (beta label : ℝ) : (physicalGeometry dim points (motion.beta beta) (motion.label label)).trace =
      motion.sign * (physicalGeometry dim points beta label).trace := by
  let before := (beta,label)
  let after := (motion.beta beta,motion.label label)
  have trans := physical_trace_decomp points dim after
  have orig := physical_trace_decomp points dim before
  simp only [after, before] at trans orig
  rw [trans, orig, meridian_covariant motion equivariant, equivariant beta label, one_smul, motion.normal equivariant beta label,
    gap_sums, axial_part]
  ring

theorem round_trace_covariant (data : MovingData) (rows : BandRows) (param : ℝ) (dim : ℕ) (motion : Mirror) (beta label : ℝ) :
    (physicalGeometry dim (physical data rows param) (motion.beta beta) (motion.label label)).trace =
    motion.sign * (physicalGeometry dim (physical data rows param) beta label).trace :=
  trace_covariant motion (fun b z => (motion.physical data rows param b z).trans (one_smul ℝ _).symm) dim beta label

end Cartan.FoldedTraceReflectionLaw
