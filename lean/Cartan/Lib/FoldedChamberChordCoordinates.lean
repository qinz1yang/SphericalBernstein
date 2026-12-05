import Cartan.Lib.FoldedOrbitChordTransfer
import Cartan.Lib.FoldedBufferSampleRecovery
import Cartan.Lib.FoldedLiftChamberChords

noncomputable section

open Set Metric Filter Topology

namespace Cartan.FoldedChamberChordCoordinates

open FoldedOrbitChordTransfer PhysicalChamberOrbitChords FoldedLiftChords
  FoldedGapSpectralRecovery FoldedBufferSampleRecovery

theorem source_nonnegative {site : ℝ × ℝ} (member : site ∈ box) :
    0 ≤ reference site 2 ∧ ∀ index : Fin 3, 0 ≤ planeGap (reference site) index := by
  have beta := member.1
  obtain ⟨lo, hi⟩ := beta
  refine ⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hi⟩, fun index => ?_⟩
  change 0 ≤ planeGap (sourceSample site.1 site.2) index
  rw [source_gap]
  exact mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi lo (by linarith [Real.pi_pos])) (source_gap_nonneg member.2 index)

theorem planeGap_eq (point : Vec 4) (index : Fin 3) : planeGap point index = gap point.ofLp index := by
  fin_cases index <;> rfl

theorem sorted_of_gaps {point : Vec 4} (nonnegative : ∀ index, 0 ≤ planeGap point index) : Sorted point := by
  have diffs (index : Fin 3) : 0 ≤ differences (Polar.eigenvalues point) index := by
    rw [differences_eq]
    exact mul_nonneg (difference_scale_pos index).le (nonnegative index)
  exact ⟨sub_nonneg.mp (diffs 2), sub_nonneg.mp (diffs 1)⟩

theorem eigen_bound_of_gaps {coord target : Vec 4} {factor : ℝ} (positive : 0 < factor)
    (nonnegative : ∀ index, 0 ≤ planeGap coord index)
    (gaps : ∀ index, factor * planeGap coord index ≤ planeGap target index) :
    ∀ row col, |Polar.eigenvalues coord row - Polar.eigenvalues coord col| ≤
      factor⁻¹ * |Polar.eigenvalues target row - Polar.eigenvalues target col| := by
  have diff (index : Fin 3) : |differences (Polar.eigenvalues coord) index| ≤
      factor⁻¹ * |differences (Polar.eigenvalues target) index| := by
    rw [differences_eq, differences_eq, abs_of_nonneg (mul_nonneg (difference_scale_pos index).le (nonnegative index)),
      abs_of_nonneg (mul_nonneg (difference_scale_pos index).le ((mul_nonneg positive.le (nonnegative index)).trans (gaps index))),
      inv_mul_eq_div, le_div_iff₀ positive]
    simpa only [mul_left_comm, mul_comm, mul_assoc] using mul_le_mul_of_nonneg_left (gaps index) (difference_scale_pos index).le
  have forward := diff 0
  have upper := diff 1
  have lower := diff 2
  simp only [differences, Matrix.cons_val, Matrix.cons_val_succ, Matrix.cons_val_zero] at forward upper lower
  intro row col
  have reverse (row col : Fin 3) (given : |Polar.eigenvalues coord row - Polar.eigenvalues coord col| ≤
      factor⁻¹ * |Polar.eigenvalues target row - Polar.eigenvalues target col|) :
      |Polar.eigenvalues coord col - Polar.eigenvalues coord row| ≤ factor⁻¹ * |Polar.eigenvalues target col - Polar.eigenvalues target row| := by
    rwa [abs_sub_comm (Polar.eigenvalues coord col), abs_sub_comm (Polar.eigenvalues target col)]
  fin_cases row <;> fin_cases col
  · simp
  · exact forward
  · exact upper
  · exact reverse 0 1 forward
  · simp
  · exact reverse 2 1 lower
  · exact reverse 0 2 upper
  · exact lower
  · simp

theorem scale_data {physical : Field (Vec 4)} {site : ℝ × ℝ} (member : site ∈ chamber)
    (scale : OrbitScaleAt physical site) : Sorted (physical site.1 site.2) ∧ 0 ≤ physical site.1 site.2 2 ∧
    ∃ bound : ℝ, 0 < bound ∧ |reference site 2| ≤ bound * |physical site.1 site.2 2| ∧
      ∀ row col, |Polar.eigenvalues (reference site) row - Polar.eigenvalues (reference site) col| ≤
        bound * |Polar.eigenvalues (physical site.1 site.2) row - Polar.eigenvalues (physical site.1 site.2) col| := by
  obtain ⟨factor, positive, axial, bounds⟩ := scale
  have nonnegative := source_nonnegative (site := site) ⟨⟨member.1.1.le, member.1.2⟩, member.2⟩
  have imageNonneg := (mul_nonneg positive.le nonnegative.1).trans axial
  have gaps (index : Fin 3) : factor * planeGap (reference site) index ≤ planeGap (physical site.1 site.2) index := by
    have eq : planeGap (reference site) index = _ := source_gap site.1 site.2 index
    rw [eq, planeGap_eq]
    exact bounds index
  refine ⟨sorted_of_gaps (fun index => (mul_nonneg positive.le (nonnegative.2 index)).trans (gaps index)), imageNonneg,
    factor⁻¹, inv_pos.mpr positive, ?_, eigen_bound_of_gaps positive nonnegative.2 gaps⟩
  rw [abs_of_nonneg nonnegative.1, abs_of_nonneg imageNonneg, inv_mul_eq_div, le_div_iff₀ positive, mul_comm]
  exact axial

theorem reference_chord_le {dim : ℕ} (left right : Rotation) {axis other : Vec dim} (unit : ‖axis‖ = 1)
    (unitOther : ‖other‖ = 1) {site next : ℝ × ℝ} (member : site ∈ box) (otherMember : next ∈ box) :
    dist (reference site) (reference next) ≤ dist (source left axis (reference site)) (source right other (reference next)) := by
  have positive := source_nonnegative member
  have otherPositive := source_nonnegative otherMember
  have compare := section_chord_le unit unitOther left right (sorted_of_gaps positive.2) (sorted_of_gaps otherPositive.2) positive.1 otherPositive.1
  apply compare.trans_eq
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [placed_dist_sq, source_dist_sq]
  simp [reference]

theorem reference_smooth : ContDiff ℝ 1 reference := by
  apply (contDiff_piLp 2).mpr
  intro index
  fin_cases index
  · exact (Real.contDiff_sin.comp contDiff_fst).mul (Real.contDiff_cos.comp contDiff_snd)
  · exact (Real.contDiff_sin.comp contDiff_fst).mul (Real.contDiff_sin.comp contDiff_snd)
  · exact Real.contDiff_cos.comp contDiff_fst
  · exact contDiff_const

theorem parameters_unique {site next : ℝ × ℝ} (member : site ∈ chamber) (otherMember : next ∈ box)
    (equal : reference next = reference site) : next = site := by
  have beta : next.1 = site.1 := Real.injOn_cos ⟨otherMember.1.1, by linarith [otherMember.1.2, Real.pi_pos]⟩
    ⟨member.1.1.le, by linarith [member.1.2, Real.pi_pos]⟩ (congrArg (fun vec : Vec 4 => vec 2) equal)
  have sine : Real.sin next.1 * Real.sin next.2 = Real.sin site.1 * Real.sin site.2 := congrArg (fun vec : Vec 4 => vec 1) equal
  rw [beta] at sine
  have radius := Real.sin_pos_of_pos_of_lt_pi member.1.1 (by linarith [member.1.2, Real.pi_pos])
  refine Prod.ext beta (Real.injOn_sin ?_ ?_ (mul_left_cancel₀ radius.ne' sine))
  · exact ⟨by linarith [otherMember.2.1, Real.pi_pos], by linarith [otherMember.2.2, Real.pi_pos]⟩
  · exact ⟨by linarith [member.2.1, Real.pi_pos], by linarith [member.2.2, Real.pi_pos]⟩

theorem parameter_neighborhood {site : ℝ × ℝ} (member : site ∈ chamber) {radius : ℝ} (positive : 0 < radius) :
    ∃ small > (0 : ℝ), ∀ next ∈ box, dist (reference next) (reference site) < small →
      next ∈ chamber ∧ dist next site < radius := by
  let good := {next : ℝ × ℝ | 0 < next.1} ∩ ball site radius
  have openGood : IsOpen good := (isOpen_lt continuous_const continuous_fst).inter isOpen_ball
  have compactBox : IsCompact box := isCompact_Icc.prod isCompact_Icc
  have closedBad := ((compactBox.diff openGood).image reference_smooth.continuous).isClosed
  have outside : reference site ∉ reference '' (box \ good) := by
    rintro ⟨next, ⟨inBox, bad⟩, equal⟩
    rw [parameters_unique member inBox equal] at bad
    exact bad ⟨member.1.1, mem_ball_self positive⟩
  obtain ⟨small, pos, included⟩ := Metric.mem_nhds_iff.mp (closedBad.isOpen_compl.mem_nhds outside)
  refine ⟨small, pos, fun next inBox close => ?_⟩
  have inGood : next ∈ good := by
    by_contra bad
    exact included close ⟨next, ⟨inBox, bad⟩, rfl⟩
  exact ⟨⟨⟨inGood.1, inBox.1.2⟩, inBox.2⟩, inGood.2⟩

end Cartan.FoldedChamberChordCoordinates
