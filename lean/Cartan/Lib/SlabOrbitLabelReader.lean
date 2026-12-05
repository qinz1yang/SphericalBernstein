import Cartan.Lib.FoldedSlabRayCoordinates
import Cartan.Lib.FoldedBindingMatrix
import Cartan.Lib.FoldedGraphChamber
import Cartan.Lib.FoldedRoundSectionRegularity

noncomputable section

open Set Function Filter Topology
open scoped ContDiff InnerProductSpace Matrix.Norms.Frobenius

namespace Cartan.SlabOrbitLabelReader

open FoldedSlabRayCoordinates FoldedBindingMatrix SharpContinuation

def labelOf (matrix : Vec 5) : ℝ := Real.arcsin (cubic (direction matrix)) / 3

def lift (height : Field ℝ) (site : Base) : ℝ := height site.1 (labelOf site.2)

theorem labelOf_mem (matrix : Vec 5) : labelOf matrix ∈ labels := by
  constructor <;> unfold labelOf <;>
    linarith [Real.neg_pi_div_two_le_arcsin (cubic (direction matrix)),
      Real.arcsin_le_pi_div_two (cubic (direction matrix))]

theorem matrixDirection_norm (label : ℝ) (rotation : Rotation) : ‖matrixDirection label rotation‖ = 1 := by
  change ‖frame.symm (conjugate rotation (FoldedGraphDiagonal.circle label))‖ = 1
  rw [frame.symm.norm_map, Polar.norm_polar_conjugate, FoldedGraphDiagonal.circle_norm]

theorem direction_scaled {matrix : Vec 5} (unit : ‖matrix‖ = 1) {scale : ℝ} (positive : 0 < scale) :
    direction (scale • matrix) = matrix := by
  simp [direction, norm_smul, Real.norm_eq_abs, abs_of_pos positive, unit, smul_smul, positive.ne']

theorem labelOf_ray {label : ℝ} (valid : label ∈ labels) (rotation : Rotation) :
    labelOf (matrixDirection label rotation) = label := by
  have value := congrArg Prod.snd (invariants_plane rotation 1 label)
  change cubic (plane rotation (1 * Real.cos label, 1 * Real.sin label)) = _ at value
  simp only [one_mul, one_pow] at value
  unfold labelOf direction
  rw [matrixDirection_norm, inv_one, one_smul]
  change Real.arcsin (cubic (plane rotation (Real.cos label, Real.sin label))) / 3 = label
  rw [value, Real.arcsin_sin (by linarith [valid.1]) (by linarith [valid.2])]; ring

theorem unit_presents {matrix : Vec 5} (unit : ‖matrix‖ = 1) :
    ∃ rotation : Rotation, matrix = matrixDirection (labelOf matrix) rotation := by
  obtain ⟨label, valid, rotation, eqn⟩ := FoldedGraphChamber.unit_presentation (frame matrix)
    ((frame.norm_map _).trans unit)
  have same : matrix = matrixDirection label rotation := (frame.symm_apply_eq.mpr eqn.symm).symm
  exact ⟨rotation, by rw [same, labelOf_ray valid]⟩

theorem direction_norm {matrix : Vec 5} (nonzero : matrix ≠ 0) : ‖direction matrix‖ = 1 := by
  simp [direction, norm_smul, nonzero]

theorem labelOf_direction {matrix : Vec 5} (nonzero : matrix ≠ 0) : labelOf (direction matrix) = labelOf matrix := by
  simp only [labelOf, direction, show ‖‖matrix‖⁻¹ • matrix‖ = 1 from direction_norm nonzero, inv_one, one_smul]

theorem labelOf_continuousAt {matrix : Vec 5} (nonzero : matrix ≠ 0) : ContinuousAt labelOf matrix := by
  have reg : ContDiffAt ℝ ∞ direction matrix := FoldedRoundSectionRegularity.direction_smooth contDiffAt_id nonzero
  exact (Real.continuous_arcsin.continuousAt.comp
    ((invariants_smooth.snd.continuous.continuousAt).comp reg.continuousAt)).div_const 3

theorem lift_continuousAt {height : Field ℝ} (cont : ContinuousOn (uncurry height) (univ ×ˢ labels))
    {site : Base} (nonzero : site.2 ≠ 0) : ContinuousAt (lift height) site := by
  let read := fun arg : Base => (arg.1, labelOf arg.2)
  have regular : ContinuousAt read site := continuousAt_fst.prodMk ((labelOf_continuousAt nonzero).comp continuousAt_snd)
  exact (cont (read site) ⟨trivial, labelOf_mem _⟩).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨regular, Eventually.of_forall fun arg => ⟨trivial, labelOf_mem arg.2⟩⟩)

theorem labelOf_action (rotation : Rotation) (matrix : Vec 5) : labelOf (action rotation matrix) = labelOf matrix := by
  have normalized : direction (action rotation matrix) = action rotation (direction matrix) := by
    unfold direction; rw [(action rotation).norm_map, map_smul]
  unfold labelOf cubic
  rw [normalized, quadratic_action, (action rotation).inner_map_map]

theorem labelOf_neg (matrix : Vec 5) : labelOf (-matrix) = -labelOf matrix := by
  have even (vec : Vec 5) : FoldedBindingMatrix.quadratic (-vec) = FoldedBindingMatrix.quadratic vec := by
    unfold FoldedBindingMatrix.quadratic; rw [map_neg]; congr 1
    apply Subtype.ext
    change _ • ((-(frame vec).val) * (-(frame vec).val) - _ • 1) = _
    change _ • ((-(frame vec).val) * (-(frame vec).val) - (((-(frame vec).val) * (-(frame vec).val)).trace / 3) • 1) = _
    simp only [neg_mul_neg]; rfl
  simp only [labelOf, direction, norm_neg, smul_neg, cubic, even, inner_neg_left, Real.arcsin_neg, neg_div]

theorem isOpen_base : IsOpen base :=
  (isOpen_Ioo.preimage (Real.continuous_exp.comp continuous_fst)).inter
    (isOpen_ne_fun continuous_snd continuous_const)

theorem isOpen_domain : IsOpen domain := isOpen_base.prod isOpen_Ioo

theorem undo_ray (rotation : Rotation) (label : ℝ) :
    action rotation⁻¹ (matrixDirection label rotation) = matrixDirection label 1 := by
  change frame.symm (conjugate rotation⁻¹ (frame (frame.symm (conjugate rotation (FoldedGraphDiagonal.circle label))))) =
    frame.symm (conjugate 1 (FoldedGraphDiagonal.circle label))
  rw [frame.apply_symm_apply, ← FoldedGraphDiagonal.rotate_mul, inv_mul_cancel]

theorem regular_of_positive_rays {height : Field ℝ} (odd : ∀ time label, label ∈ labels → height time (-label) = -height time label)
    (time : ℝ) (regular : ∀ label ∈ Icc (0 : ℝ) (Real.pi / 6), ContDiffAt ℝ ∞ (lift height) (time,matrixDirection label 1))
    {matrix : Vec 5} (nonzero : matrix ≠ 0) : ContDiffAt ℝ ∞ (lift height) (time,matrix) := by
  have positive_case (vec : Vec 5) (nz : vec ≠ 0) (nonneg : 0 ≤ labelOf vec) :
      ContDiffAt ℝ ∞ (lift height) (time,vec) := by
    obtain ⟨rotation, rep⟩ := unit_presents (direction_norm nz)
    rw [labelOf_direction nz] at rep
    let transform := fun site : Base => (site.1, action rotation⁻¹ (direction site.2))
    have atVec : transform (time,vec) = (time,matrixDirection (labelOf vec) 1) := by
      change (_,action rotation⁻¹ (direction vec)) = _
      rw [rep,undo_ray]
    have normed : ContDiffAt ℝ ∞ (fun site : Base => direction site.2) (time,vec) :=
      FoldedRoundSectionRegularity.direction_smooth contDiffAt_snd nz
    have sm : ContDiffAt ℝ ∞ transform (time,vec) := contDiffAt_fst.prodMk
      ((action rotation⁻¹).toContinuousLinearMap.contDiff.contDiffAt.comp _ normed)
    have reg : ContDiffAt ℝ ∞ (lift height) (transform (time,vec)) := atVec ▸ regular _ ⟨nonneg,(labelOf_mem _).2⟩
    apply (reg.comp (time,vec) sm).congr_of_eventuallyEq
    filter_upwards [(isOpen_ne_fun continuous_snd continuous_const).mem_nhds (x := (time,vec)) nz] with site hs
    change height site.1 (labelOf site.2) = height site.1 (labelOf (action rotation⁻¹ (direction site.2)))
    rw [labelOf_action, labelOf_direction hs]
  rcases le_or_gt 0 (labelOf matrix) with pos | neg
  · exact positive_case matrix nonzero pos
  · have reg := positive_case (-matrix) (neg_ne_zero.mpr nonzero) (by rw [labelOf_neg]; linarith)
    let reflect := fun site : Base => (site.1,-site.2)
    have sm : ContDiffAt ℝ ∞ reflect (time,matrix) := contDiffAt_fst.prodMk contDiffAt_snd.neg
    apply ((reg.comp (f := reflect) (time,matrix) sm).neg).congr_of_eventuallyEq
    apply Eventually.of_forall
    intro site
    change height site.1 (labelOf site.2) = -height site.1 (labelOf (-site.2))
    rw [labelOf_neg, odd _ _ (labelOf_mem _), neg_neg]

end Cartan.SlabOrbitLabelReader
