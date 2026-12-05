import Cartan.Lib.FoldedCompactSplicePatching
import Cartan.Lib.FoldedBufferSampleRecovery

noncomputable section

open Set Function Filter
open scoped ContDiff Topology

namespace Cartan.FoldedSpliceChamberFibres

open Folded FoldedCenterPreparation FoldedTraceMotion FoldedAngularReflectionLaw FoldedSpliceSpectralActions
open FoldedSquareTube FoldedSignedAxialSlice FoldedSignedParallelCoordinates FoldedClosedAngularGaps
open FoldedPhysicalParallelCoordinates FoldedClosedPhysicalTrace FoldedSignedTraceQuotient FoldedLocalTraceSplice
open FoldedGapSpectralRecovery Polar

def positiveDomain (radius : ℝ) : Set Parameter := Icc 0 radius ×ˢ Icc 0 wallLabel ×ˢ Icc (-(1 / 2 ^ 20)) (1 / 2 ^ 20)

theorem domain_compact (radius : ℝ) : IsCompact (positiveDomain radius) := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

structure Valid (p : Parameter) : Prop where
  bounded : p.1 ^ 2 < 1
  label : p.2.1 ∈ labels
  height : |p.2.2| ≤ 1 / 2 ^ 18

theorem in_domain {radius : ℝ} (small : radius < 1) {p : Parameter} (member : p ∈ positiveDomain radius) : Valid p := by
  have absBound : |p.1| < 1 := by rw [abs_of_nonneg member.1.1]; exact member.1.2.trans_lt small
  exact ⟨by simpa using (sq_lt_sq.mpr (absBound.trans_eq abs_one.symm)),
    ⟨le_trans (by linarith [Real.pi_pos]) member.2.1.1, member.2.1.2⟩, (abs_le.mpr member.2.2).trans (by norm_num)⟩

theorem axis_valid {p : Parameter} (h : Valid p) : Valid (action .axial p) :=
  ⟨(axisImage_sq .axial _).trans_lt h.bounded, h.label, by simpa [action, Mirror.sign] using h.height⟩

theorem seam_valid {p : Parameter} (h : Valid p) : Valid (action .seam p) := by
  refine ⟨(axisImage_sq .seam _).trans_lt h.bounded, ?_, by simpa [action, Mirror.sign] using h.height⟩
  change 0 - p.2.1 ∈ Icc (-wallLabel) wallLabel
  rw [zero_sub]
  exact ⟨neg_le_neg h.label.2, by linarith only [show -wallLabel ≤ p.2.1 from h.label.1]⟩

theorem packed_gap (data : MovingData) (rows : BandRows) (param : ℝ) (p : Parameter) (i : Fin 3) :
    planeGap (packedChart data rows param p) i = radial param p.1 * rawGap data rows i p := by
  change sliceGap (FoldedSlice.nonaxial (pack param _)) i = _
  have eq : FoldedSlice.nonaxial (pack param (chart (signedAngular data rows) p)) = radial param p.1 • (chart (signedAngular data rows) p).2 := by
    ext j; fin_cases j <;> rfl
  rw [eq, FoldedOrbitGapForms.gap_smul]; rfl

theorem ordered {data : MovingData} {rows : BandRows} {param : ℝ} (positive : 0 < param) (buffer : SectionBuffer (roundSection data rows))
    {p : Parameter} (h : Valid p) : FoldedOrbitChordTransfer.Sorted (packedChart data rows param p) := by
  apply FoldedChamberChordCoordinates.sorted_of_gaps
  intro i
  rw [packed_gap]
  obtain ⟨lower,hpos,hl⟩ := gap_lower buffer
  exact mul_nonneg (Real.sqrt_nonneg _) ((mul_nonneg hpos.le (FoldedBufferSampleRecovery.source_gap_nonneg h.label i)).trans (hl p h.bounded h.label h.height i))

theorem packed_injective {data : MovingData} {rows : BandRows} {param : ℝ} (positive : 0 < param) (buffer : SectionBuffer (roundSection data rows))
    {p q : Parameter} (hp : Valid p) (hq : Valid q) (eq : packedChart data rows param p = packedChart data rows param q) : p = q := by
  have e := congrArg (unpack param) eq
  change unpack param (pack param _) = unpack param (pack param _) at e
  rw [unpack_pack positive _ hp.bounded, unpack_pack positive _ hq.bounded] at e
  apply chart_injOn buffer _ _ e
  · exact ⟨hp.bounded,hp.label,abs_le.mp hp.height⟩
  · exact ⟨hq.bounded,hq.label,abs_le.mp hq.height⟩

private theorem extreme_bounds {v : Vec 4} (sorted : FoldedOrbitChordTransfer.Sorted v) (i : Fin 3) :
    eigenvalues v 1 ≤ eigenvalues v i ∧ eigenvalues v i ≤ eigenvalues v 0 := by
  obtain ⟨low, high⟩ := sorted
  fin_cases i
  · exact ⟨low.trans high, le_rfl⟩
  · exact ⟨le_rfl, low.trans high⟩
  · exact ⟨low, high⟩

theorem sort_unique (perm : Equiv.Perm (Fin 3)) {v w : Vec 4} (hv : FoldedOrbitChordTransfer.Sorted v) (hw : FoldedOrbitChordTransfer.Sorted w)
    (eq : shift (pure perm) v = w) : v = w := by
  have he (i : Fin 3) : eigenvalues v (perm i) = eigenvalues w i := by
    have val := congrArg (fun u => eigenvalues u i) eq
    simpa only [shift_eigen, FoldedSpliceSpectralActions.pure, unitSign, Units.val_one, Int.cast_one, one_mul] using val
  have backwards (i : Fin 3) : eigenvalues w (perm.symm i) = eigenvalues v i := by rw [← he, Equiv.apply_symm_apply]
  have maxEq : eigenvalues v 0 = eigenvalues w 0 := le_antisymm ((backwards 0) ▸ (extreme_bounds hw (perm.symm 0)).2)
    ((he 0) ▸ (extreme_bounds hv (perm 0)).2)
  have minEq : eigenvalues v 1 = eigenvalues w 1 := le_antisymm ((he 1) ▸ (extreme_bounds hv (perm 1)).1)
    ((backwards 1) ▸ (extreme_bounds hw (perm.symm 1)).1)
  have sumEq := Equiv.sum_comp perm (eigenvalues v)
  simp only [he, Fin.sum_univ_three, maxEq, minEq] at sumEq
  apply coord_ext
  · intro i; fin_cases i
    · exact maxEq
    · exact minEq
    · exact (add_left_cancel sumEq).symm
  · have ax := congrArg (fun u : Vec 4 => u 2) eq
    simpa [shift, FoldedSpliceSpectralActions.pure, coordOfValues, unitSign] using ax
  · have ht := congrArg (fun u : Vec 4 => u 3) eq
    simpa [shift, FoldedSpliceSpectralActions.pure, coordOfValues, unitSign] using ht

private theorem fixed_perm {v : Vec 4} (perm : Equiv.Perm (Fin 3)) (same : shift (pure perm) v = v)
    (upper : eigenvalues v 2 < eigenvalues v 0) (ordered : eigenvalues v 1 ≤ eigenvalues v 2) :
    perm = 1 ∨ perm = Equiv.swap 1 2 ∧ eigenvalues v 1 = eigenvalues v 2 := by
  have eq (i : Fin 3) : eigenvalues v (perm i) = eigenvalues v i := by
    have val := congrArg (fun u => eigenvalues u i) same
    simpa only [shift_eigen, FoldedSpliceSpectralActions.pure, unitSign, Units.val_one, Int.cast_one, one_mul] using val
  have p0 : perm 0 = 0 := by
    have ev := eq 0
    generalize hx : perm 0 = x at *
    fin_cases x
    · rfl
    · exact ((ordered.trans_lt upper).ne ev).elim
    · exact (upper.ne ev).elim
  have one : perm 1 ≠ 0 := by rw [← p0]; exact perm.injective.ne (by decide)
  have two : perm 2 ≠ 0 := by rw [← p0]; exact perm.injective.ne (by decide)
  have sep : perm 1 ≠ perm 2 := perm.injective.ne (by decide)
  have rest : (perm 1 = 1 ∧ perm 2 = 2) ∨ (perm 1 = 2 ∧ perm 2 = 1) := by omega
  rcases rest with pair|pair
  · left; apply Equiv.ext; intro i; fin_cases i <;> first | exact p0 | exact pair.1 | exact pair.2
  · refine Or.inr ⟨?_,by have v1 := eq 1; rw [pair.1] at v1; exact v1.symm⟩
    ext i; fin_cases i <;> simp [Equiv.swap_apply_def, p0, pair.1, pair.2]

set_option maxHeartbeats 1600000 in
theorem classify {data : MovingData} {rows : BandRows} {param : ℝ} (positive : 0 < param) (tube : BufferedTube data param)
    (caps : SmoothCapRows (fittedRows data param) rows) (buffer : SectionBuffer (roundSection data rows))
    {p q : Parameter} (hp : Valid p) (hq : Valid q) (label : p.2.1 ∈ Icc (0 : ℝ) wallLabel)
    (perm : Equiv.Perm (Fin 3)) (same : shift (pure perm) (packedChart data rows param q) = packedChart data rows param p) :
    q = p ∧ (perm = 1 ∨ perm = Equiv.swap 1 2 ∧ p.2.1 = wallLabel) := by
  have ord := ordered positive buffer hp
  have iden := sort_unique perm (ordered positive buffer hq) ord same
  have source := packed_injective positive buffer hq hp iden
  subst q
  let v := packedChart data rows param p
  have radiusPos := Real.sqrt_pos.mpr (sub_pos.mpr (coordinate_sq_lt positive hp.bounded))
  have dg (i : Fin 3) := dividedGap_positive tube rows caps buffer hp.bounded label hp.height i
  have upper : eigenvalues v 2 < eigenvalues v 0 := by
    have dif := differences_eq v 1
    change eigenvalues v 0 - eigenvalues v 2 = _ at dif
    rw [packed_gap] at dif
    have hp1 : 0 < rawGap data rows 1 p := by simpa only [dividedGap, show (1 : Fin 3) ≠ 2 by decide, ↓reduceIte] using dg 1
    exact sub_pos.mp (dif.trans_gt (mul_pos (difference_scale_pos 1) (mul_pos radiusPos hp1)))
  refine ⟨rfl,?_⟩
  rcases fixed_perm perm same upper ord.1 with eq | ⟨eq, flat⟩
  · exact Or.inl eq
  · refine Or.inr ⟨eq,?_⟩
    by_contra off
    have pos := dg 2
    rw [dividedGap_interior _ _ off] at pos
    have raw := (div_pos_iff_of_pos_right (sub_pos.mpr (lt_of_le_of_ne label.2 off))).mp pos
    have diff := differences_eq v 2
    change eigenvalues v 2 - eigenvalues v 1 = _ at diff
    rw [flat, sub_self, packed_gap] at diff
    exact (mul_pos (difference_scale_pos 2) (mul_pos radiusPos raw)).ne' diff.symm

end Cartan.FoldedSpliceChamberFibres
