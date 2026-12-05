import Cartan.Lib.PhysicalChamberOrbitSigns
import Cartan.Lib.PhysicalChamberJets
import Cartan.Lib.PhysicalOffsetRayDifferential

noncomputable section

namespace Cartan.PhysicalChamberRayOrbitPositivity

open PhysicalChamberForms PhysicalChamberJets PhysicalSignedTube

variable {dim : ℕ} [NeZero dim] {center : PhysicalCenter} {normal : Vec (dim + 6) → Vec (dim + 6)}

theorem orbit_curvature_bound (dim_ge : 2 ≤ dim) (tube : SignedTube dim center normal)
    (bounds : ChamberBounds dim center) {site : ℝ × ℝ} (member : site ∈ chamber) :
    let geom := geometry dim center site.1 site.2
    |geom.axialCurv| ≤ 67 ∧ ∀ index, |geom.gapCurv index| ≤ 67 := by
  let geom := geometry dim center site.1 site.2
  have smooth := PhysicalSectionRealization.section_contDiffAt tube member
  have positive : geom.metric.PosSemidef := Matrix.posSemidef_gram (𝕜 := ℝ) _
  have symmetric : geom.secondForm.IsHermitian := by
    ext first second
    change inner ℝ (derivAxis second (derivAxis first (physicalPoint center)) site.1 site.2) _ =
      inner ℝ (derivAxis first (derivAxis second (physicalPoint center)) site.1 site.2) _
    rw [second_axis_eq smooth, second_axis_eq smooth, (smooth.isSymmSndFDerivAt (by norm_num)).eq]
  have shape := trace_shape_square_nonneg positive symmetric
  have cap : geom.potential ≤ 4393 := (bounds.curvature _ _ member).2.1.trans (by split <;> norm_num)
  change (↑(dim + 4) + ((geom.metric⁻¹ * geom.secondForm) * (geom.metric⁻¹ * geom.secondForm)).trace +
    (∑ index, geom.gapCurv index ^ 2) + (dim - 1 : ℕ) * geom.axialCurv ^ 2 : ℝ) ≤ 4393 at cap
  have count : (1 : ℝ) ≤ (dim - 1 : ℕ) := by exact_mod_cast (show 1 ≤ dim - 1 by omega)
  have axial := mul_le_mul_of_nonneg_right count (sq_nonneg geom.axialCurv)
  have gapSum := Finset.sum_nonneg (s := Finset.univ) (fun index _ => sq_nonneg (geom.gapCurv index))
  have base := Nat.cast_nonneg (α := ℝ) (dim + 4)
  have entry {value : ℝ} (small : value ^ 2 ≤ 4393) : |value| ≤ 67 := by
    apply (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 67)).mp
    rw [sq_abs]
    linarith only [small]
  refine ⟨entry (by linarith only [base, shape, gapSum, axial, cap]), fun index => entry ?_⟩
  have single := Finset.single_le_sum (f := fun slot => geom.gapCurv slot ^ 2)
    (fun slot _ => sq_nonneg _) (Finset.mem_univ index)
  linarith only [base, shape, single, axial, cap, sq_nonneg geom.axialCurv]

private theorem linear_factor_pos {base rate time : ℝ} (positive : 0 < base)
    (bound : |rate / base| ≤ 67) (short : |time| ≤ 1 / 1024) :
    0 < Real.cos time * base + Real.sin time * rate := by
  have factor : Real.cos time * base + Real.sin time * rate =
      (Real.cos time + Real.sin time * (rate / base)) * base := by
    rw [add_mul, mul_assoc, div_mul_cancel₀ _ positive.ne']
  rw [factor]
  apply mul_pos _ positive
  have correction := mul_le_mul_of_nonneg_left bound (abs_nonneg (Real.sin time))
  rw [← abs_mul] at correction
  linarith only [(abs_le.mp correction).1, PhysicalOffsetRayDifferential.parallel_margin short]

theorem positive_offsets (dim_ge : 2 ≤ dim) (tube : SignedTube dim center normal)
    (bounds : ChamberBounds dim center) {site : ℝ × ℝ} (member : site ∈ chamber)
    {time : ℝ} (short : |time| ≤ 1 / 1024) :
    let point := physicalPoint center site.1 site.2
    let offset := Round.normalPoint point (compactNormal (physicalPoint center) site.1 site.2) time
    0 < offset 2 ∧ ∀ index, 0 < gap offset.ofLp index := by
  let point := physicalPoint center site.1 site.2
  let normalVec := compactNormal (physicalPoint center) site.1 site.2
  let offset := Round.normalPoint point normalVec time
  obtain ⟨_, _, lower_pos, _, comparison⟩ := PhysicalChamberOrbitChords.section_bounds tube
  obtain ⟨axial, gaps⟩ := PhysicalChamberOrbitSigns.signed_factors (beta := site.1) (label := site.2)
    tube lower_pos comparison member
  obtain ⟨axialBound, gapBound⟩ := orbit_curvature_bound dim_ge tube bounds member
  change 0 < offset 2 ∧ ∀ index, 0 < gap offset.ofLp index
  constructor
  · change 0 < Real.cos time * point 2 + Real.sin time * normalVec 2
    apply linear_factor_pos axial _ short
    change |-normalVec 2 / point 2| ≤ 67 at axialBound
    simpa only [abs_div, abs_neg] using axialBound
  · intro index
    have linear : gap offset.ofLp index = Real.cos time * gap point.ofLp index +
        Real.sin time * gap normalVec.ofLp index := by
      fin_cases index <;> simp [offset, Round.normalPoint, gap] <;> ring
    rw [linear]
    apply linear_factor_pos (gaps index) _ short
    have bound := gapBound index
    change |-(gap normalVec.ofLp index / gap point.ofLp index)| ≤ 67 at bound
    simpa only [abs_neg] using bound

end Cartan.PhysicalChamberRayOrbitPositivity
