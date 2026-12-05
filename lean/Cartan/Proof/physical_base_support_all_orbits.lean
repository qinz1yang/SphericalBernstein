import Cartan.Spec.physical_base_support_all_orbits
import Cartan.Lib.FoldedGraphPresentation
import Cartan.Lib.PolarActionLinearIsometry

noncomputable section

open scoped Matrix.Norms.Frobenius

namespace Cartan.Proof

open PhysicalChamberOrbitChords FoldedOrbitChordTransfer PhysicalTubeTransfer

private theorem presented_samples {dim : ℕ} {center : PhysicalCenter} {base : Parametrization dim}
    {normal : AmbientField dim} (positive : 0 < dim) (data : BaseFrame dim center base normal)
    (foot : Sphere (dim + 4)) : ∃ site ∈ box, ∃ axis : Vec dim, ‖axis‖ = 1 ∧ ∃ rotation : Rotation,
      (base foot).val = placed rotation axis (physicalFrame center site.1 site.2).1 ∧
      normal (base foot).val = placed rotation axis (physicalFrame center site.1 site.2).2 := by
  obtain ⟨rep, represents⟩ := FoldedGraphPresentation.exists_presentation positive foot
  have sourceEq : foot.val = PhysicalSignedTube.sourceSample rep.rotation rep.axis rep.beta rep.label := by
    apply (split dim 5).injective
    rw [PhysicalSignedTube.sourceSample, LinearIsometryEquiv.apply_symm_apply]
    apply WithLp.ofLp_injective 2
    apply Prod.ext represents.1
    apply frame.injective
    change FoldedOrbitLift.matrixPart foot = frame (frame.symm _)
    rw [LinearIsometryEquiv.apply_symm_apply, FoldedGraphDiagonal.source_matrix]
    exact represents.2
  exact ⟨(rep.beta, rep.label), ⟨rep.beta_mem, rep.label_mem⟩, rep.axis, rep.axis_unit, rep.rotation,
    data.pointSamples _ rep.beta_mem _ rep.label_mem _ _ rep.axis_unit foot sourceEq,
    data.normalSamples _ rep.beta_mem _ rep.label_mem _ _ rep.axis_unit foot sourceEq⟩

private theorem placed_offset {dim : ℕ} (rotation : Rotation) (axis : Vec dim)
    (point normal : Vec 4) (scale : ℝ) : placed rotation axis (point + scale • normal) =
      placed rotation axis point + scale • placed rotation axis normal := by
  let action := @Polar.actLinearIsometry dim rotation 1
  change action (Folded.meridianPoint axis _) = action (Folded.meridianPoint axis point) +
    scale • action (Folded.meridianPoint axis normal)
  rw [← action.map_smul, ← action.map_add]
  apply congrArg action
  unfold Folded.meridianPoint
  rw [← (coordinates dim).symm.map_smul, ← (coordinates dim).symm.map_add]
  apply congrArg (coordinates dim).symm
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · change (point 2 + scale * normal 2) • axis = point 2 • axis + scale • (normal 2 • axis)
    rw [add_smul, smul_smul]
  · apply WithLp.ofLp_injective 2
    apply Prod.ext
    · change frame _ = frame _ + scale • frame _
      rw [← frame.map_smul, ← frame.map_add]
      apply congrArg frame
      ext index
      fin_cases index <;> simp
    · rfl

private theorem offset_nonneg {point normal scale : ℝ} (positive : 0 ≤ point)
    (bound : |normal| ≤ 48 * |point|) (small : |scale| ≤ 1 / 49) : 0 ≤ point + scale * normal := by
  rw [abs_of_nonneg positive] at bound
  have product := mul_le_mul small bound (abs_nonneg normal) (by norm_num : (0 : ℝ) ≤ 1 / 49)
  rw [← abs_mul] at product
  linarith only [product, neg_abs_le (scale * normal), positive]

private theorem offset_eigen (point normal : Vec 4) (scale : ℝ) (index : Fin 3) :
    Polar.eigenvalues (point + scale • normal) index =
      Polar.eigenvalues point index + scale * Polar.eigenvalues normal index := by
  fin_cases index <;> simp [Polar.eigenvalues] <;> ring

private theorem offset_chamber {point normal : Vec 4} (order : Sorted point) (positive : 0 ≤ point 2)
    (axial : |normal 2| ≤ 48 * |point 2|) (gaps : ∀ row col,
      |Polar.eigenvalues normal row - Polar.eigenvalues normal col| ≤
        48 * |Polar.eigenvalues point row - Polar.eigenvalues point col|)
    {scale : ℝ} (small : |scale| ≤ 1 / 49) : Sorted (point + scale • normal) ∧
      0 ≤ (point + scale • normal) 2 := by
  have preserve (row col : Fin 3) (ordered : Polar.eigenvalues point row ≤ Polar.eigenvalues point col) :
      Polar.eigenvalues (point + scale • normal) row ≤ Polar.eigenvalues (point + scale • normal) col := by
    rw [offset_eigen, offset_eigen]
    linarith only [offset_nonneg (sub_nonneg.mpr ordered) (gaps col row) small]
  exact ⟨⟨preserve 1 2 order.1, preserve 2 0 order.2⟩, offset_nonneg positive axial small⟩

private theorem offset_dist_iff {dim : ℕ} (point target normal : Vec dim) (scale : ℝ) :
    dist (point + scale • normal) point ≤ dist (point + scale • normal) target ↔
      2 * scale * inner ℝ normal (target - point) ≤ ‖target - point‖ ^ 2 := by
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg, dist_eq_norm, dist_eq_norm,
    add_sub_cancel_left, show point + scale • normal - target = scale • normal - (target - point) by abel,
    norm_sub_sq_real, real_inner_smul_left]
  constructor <;> intro bound <;> linarith only [bound]

private theorem placed_support {dim : ℕ} {point target normal : Vec 4} (left right : Rotation)
    {axis other : Vec dim} (unit : ‖axis‖ = 1) (otherUnit : ‖other‖ = 1)
    (order : Sorted point ∧ 0 ≤ point 2) (otherOrder : Sorted target ∧ 0 ≤ target 2)
    (axial : |normal 2| ≤ 48 * |point 2|) (gaps : ∀ row col,
      |Polar.eigenvalues normal row - Polar.eigenvalues normal col| ≤
        48 * |Polar.eigenvalues point row - Polar.eigenvalues point col|)
    (support : 2 * |inner ℝ normal (target - point)| ≤ 49 * ‖target - point‖ ^ 2) :
    let chord := placed right other target - placed left axis point
    2 * |inner ℝ (placed left axis normal) chord| ≤ 49 * ‖chord‖ ^ 2 := by
  let chord := placed right other target - placed left axis point
  change 2 * |inner ℝ (placed left axis normal) chord| ≤ 49 * ‖chord‖ ^ 2
  have sided (scale : ℝ) (small : |scale| ≤ 1 / 49) :
      2 * scale * inner ℝ (placed left axis normal) chord ≤ ‖chord‖ ^ 2 := by
    have signed : scale * inner ℝ normal (target - point) ≤ (1 / 49) * |inner ℝ normal (target - point)| :=
      calc _ ≤ |scale * inner ℝ normal (target - point)| := le_abs_self _
           _ = _ := abs_mul ..
           _ ≤ _ := mul_le_mul_of_nonneg_right small (abs_nonneg _)
    have orderedDist := (offset_dist_iff point target normal scale).mpr (by linarith only [signed, support])
    obtain ⟨sorted, nonneg⟩ := offset_chamber order.1 order.2 axial gaps small
    have compare := section_chord_le unit otherUnit left right sorted otherOrder.1 nonneg otherOrder.2
    apply (offset_dist_iff (placed left axis point) (placed right other target) (placed left axis normal) scale).mp
    rw [← placed_offset]
    exact (same_frame_placed left unit _ _).le.trans (orderedDist.trans compare)
  rcases le_total 0 (inner ℝ (placed left axis normal) chord) with positive | negative
  · rw [abs_of_nonneg positive]
    linarith only [sided (1 / 49) (by norm_num)]
  · rw [abs_of_nonpos negative]
    linarith only [sided (-(1 / 49)) (by norm_num)]

theorem physical_base_support_all_orbits : Cartan.Spec.physical_base_support_all_orbits := by
  intro dim center base normal positive data support chamber orbitBounds first second
  obtain ⟨site, inside, axis, unit, left, firstEq, normalEq⟩ := presented_samples positive data first
  obtain ⟨next, otherInside, other, otherUnit, right, secondEq, _⟩ := presented_samples positive data second
  change 2 * |inner ℝ (normal (base first).val) ((base second).val - (base first).val)| ≤ _
  rw [normalEq, firstEq, secondEq]
  obtain ⟨axial, gaps⟩ := orbitBounds site inside
  apply placed_support left right unit otherUnit (chamber site inside) (chamber next otherInside) axial gaps
  by_cases same : (physicalFrame center next.1 next.2).1 - (physicalFrame center site.1 site.2).1 = 0
  · simp [same]
  · exact (support _ inside.1 _ inside.2 _ otherInside.1 _ otherInside.2 same).le

end Cartan.Proof
