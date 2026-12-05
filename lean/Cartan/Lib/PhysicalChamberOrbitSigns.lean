import Cartan.Lib.PhysicalChamberOrbitChords

noncomputable section

open Set

namespace Cartan.PhysicalChamberOrbitSigns

open PhysicalChamberOrbitChords PhysicalSectionRealization PhysicalChamberForms

theorem sin_beta_pos {beta : ℝ} (member : beta ∈ Ioo 0 (Real.pi / 2)) : 0 < Real.sin beta :=
  Real.sin_pos_of_pos_of_lt_pi member.1 (by linarith [member.2, Real.pi_pos])

theorem cos_beta_pos {beta : ℝ} (member : beta ∈ Ioo 0 (Real.pi / 2)) : 0 < Real.cos beta :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [member.1, Real.pi_pos], member.2⟩

theorem mem_box {pair : ℝ × ℝ} (member : pair ∈ chamber) : pair ∈ box :=
  ⟨⟨member.1.1.le, member.1.2.le⟩, ⟨by linarith [member.2.1, Real.pi_pos], member.2.2.le⟩⟩

theorem reference_gaps_pos {beta label : ℝ} (hb : beta ∈ Ioo 0 (Real.pi / 2))
    (hl : label ∈ Ico 0 (Real.pi / 6)) (index : Fin 3) : 0 < gap (reference (beta, label)).ofLp index := by
  have radius := sin_beta_pos hb
  have cosine : 0 < Real.cos label := Real.cos_pos_of_mem_Ioo ⟨by linarith [hl.1, Real.pi_pos], by linarith [hl.2, Real.pi_pos]⟩
  have sine : 0 ≤ Real.sin label := Real.sin_nonneg_of_mem_Icc ⟨hl.1, by linarith [hl.2, Real.pi_pos]⟩
  have margin : 0 < Real.cos (label + Real.pi / 3) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [hl.1, Real.pi_pos], by linarith [hl.2]⟩
  rw [Real.cos_add, Real.cos_pi_div_three, Real.sin_pi_div_three] at margin
  fin_cases index <;> simp [gap, reference]
  · positivity
  · positivity
  · nlinarith only [mul_pos radius margin]

theorem reference_gap_product (beta label : ℝ) :
    ∏ index, gap (reference (beta, label)).ofLp index = Real.sin beta ^ 3 * Real.cos (3 * label) := by
  simp [Fin.prod_univ_succ, gap, reference, Real.cos_three_mul]
  ring_nf
  rw [Real.sq_sqrt (by norm_num)]
  linear_combination -3 * Real.sin beta ^ 3 * Real.cos label * Real.sin_sq_add_cos_sq label

theorem seam (center : PhysicalCenter) (beta : ℝ) :
    physicalPoint center beta 0 = reference (beta, 0) := by
  have odd (band : Fin 12) : cheb (2 * band.val + 1) 0 = 0 :=
    Polynomial.Chebyshev.T_eval_zero_of_odd ℝ ⟨band.val, by push_cast; ring⟩
  have angle : physicalAngle center beta 0 = 0 := by
    simp [physicalAngle, seedAngle, odd]
  have normRay : ‖(!₂[Real.sin beta, 0, Real.cos beta, 0] : Vec 4)‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [EuclideanSpace.real_norm_sq_eq]
    simpa [Fin.sum_univ_succ, Real.norm_eq_abs, sq_abs] using Real.sin_sq_add_cos_sq beta
  simp [physicalPoint, angle, physicalFrame, foldedFrame, normRay, rotateSection, reference]

private theorem pos_along {label : ℝ} (member : 0 ≤ label) {field : ℝ → ℝ}
    (cont : ContinuousOn field (Icc 0 label)) (start : 0 < field 0)
    (nonzero : ∀ arg ∈ Icc 0 label, field arg ≠ 0) : 0 < field label := by
  by_contra! nonpos
  obtain ⟨arg, harg, zero⟩ := intermediate_value_Icc' member cont (show (0 : ℝ) ∈ Icc _ _ from ⟨nonpos, start.le⟩)
  exact nonzero arg harg zero

theorem gap_continuous (index : Fin 3) : Continuous (fun coord : Vec 4 => gap coord.ofLp index) := by
  fin_cases index <;> simp [gap] <;> fun_prop

theorem signed_factors {dim : ℕ} [NeZero dim] {center : PhysicalCenter}
    {normal : Vec (dim + 6) → Vec (dim + 6)} (tube : PhysicalSignedTube.SignedTube dim center normal)
    {lower upper : ℝ} (lo : 0 < lower) (bounds : SectionBounds center lower upper)
    {beta label : ℝ} (member : interior beta label) :
    0 < physicalPoint center beta label 2 ∧ ∀ index, 0 < gap (physicalPoint center beta label).ofLp index := by
  obtain ⟨extension, smooth, agrees⟩ := section_extension tube
  have boxMem (arg : ℝ) (ha : arg ∈ Icc 0 label) : (beta, arg) ∈ box :=
    ⟨⟨member.1.1.le, member.1.2.le⟩, ⟨by linarith [ha.1, Real.pi_pos], ha.2.trans member.2.2.le⟩⟩
  have curve : ContinuousOn (physicalPoint center beta) (Icc 0 label) := by
    apply (smooth.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn.congr
    intro arg harg
    exact (agrees beta (boxMem arg harg).1 arg (boxMem arg harg).2).symm
  have cosPos := cos_beta_pos member.1
  constructor
  · apply pos_along (field := fun arg => physicalPoint center beta arg 2) member.2.1.le
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 2).continuous.comp_continuousOn curve
    · simpa [seam, reference] using cosPos
    · intro arg ha
      exact abs_pos.mp (lt_of_lt_of_le (mul_pos lo (abs_pos.mpr cosPos.ne')) (bounds.axial _ (boxMem _ ha)).1)
  · intro index
    apply pos_along (field := fun arg => gap (physicalPoint center beta arg).ofLp index) member.2.1.le
    · exact (gap_continuous index).comp_continuousOn curve
    · rw [seam]
      exact reference_gaps_pos member.1 ⟨le_rfl, by positivity⟩ index
    · intro arg ha
      have pos := reference_gaps_pos member.1 ⟨ha.1, lt_of_le_of_lt ha.2 member.2.2⟩ index
      exact abs_pos.mp (lt_of_lt_of_le (mul_pos lo (abs_pos.mpr pos.ne')) (bounds.gaps _ (boxMem _ ha) index).1)

end Cartan.PhysicalChamberOrbitSigns
