import Cartan.Lib.PhysicalOffsetSectionPotential
import Cartan.Lib.FoldedChamberChordCoordinates
import Cartan.Lib.FoldedGraphPresentation

noncomputable section

open Set Metric Filter Topology Manifold
open scoped ContDiff InnerProductSpace Matrix.Norms.Frobenius

namespace Cartan.PhysicalOffsetSampleCoordinates

open PhysicalChamberOrbitChords PhysicalSectionRealization PhysicalChamberOrbitSigns
  PhysicalOffsetSectionPotential PhysicalTubeTransfer PhysicalChamberForms FoldedGapSpectralRecovery
  FoldedChamberChordCoordinates

variable {dim : ℕ}

def sampleFoot (rot : Rotation) {axis : Vec dim} (unit : ‖axis‖ = 1) (site : ℝ × ℝ) : Sphere (dim+4) :=
  ⟨source rot axis (reference site), mem_sphere_zero_iff_norm.mpr (source_norm rot unit site)⟩

theorem sampleFoot_continuous (rot : Rotation) {axis : Vec dim} (unit : ‖axis‖ = 1) :
    Continuous (sampleFoot rot unit) := by
  apply continuous_iff_continuousAt.mpr
  intro site
  apply Metric.continuousAt_iff.mpr
  intro eps positive
  obtain ⟨radius, hr, close⟩ := Metric.continuousAt_iff.mp reference_smooth.continuous.continuousAt eps positive
  refine ⟨radius, hr, fun near hnear => ?_⟩
  rw [Subtype.dist_eq, sampleFoot, sampleFoot, FoldedOrbitChordTransfer.same_frame_source rot unit]
  exact close hnear

theorem sampled_everywhere (positive : 0 < dim) (foot : Sphere (dim + 4)) :
    ∃ site ∈ box, ∃ rot : Rotation, ∃ axis : Vec dim, ∃ unit : ‖axis‖ = 1, foot = sampleFoot rot unit site := by
  obtain ⟨rep, axial, matrixPart⟩ := FoldedGraphPresentation.exists_presentation positive foot
  refine ⟨(rep.beta, rep.label), ⟨rep.beta_mem, rep.label_mem⟩, rep.rotation, rep.axis, rep.axis_unit, ?_⟩
  apply Subtype.ext
  apply (split dim 5).injective
  change (split dim 5) foot.val = (split dim 5) (source rep.rotation rep.axis (reference (rep.beta, rep.label)))
  rw [source, LinearIsometryEquiv.apply_symm_apply]
  apply WithLp.ofLp_injective 2
  refine Prod.ext axial ((frame.injective) ?_)
  change FoldedOrbitLift.matrixPart foot = frame (frame.symm _)
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact matrixPart.trans (congrArg (conjugate rep.rotation) (FoldedGraphDiagonal.source_matrix ..).symm)

variable {center : PhysicalCenter} {parametrize : Parametrization dim} {normal : AmbientField dim}

theorem sampled_position (frame : CenterFrame dim center parametrize normal) (rot : Rotation)
    {axis : Vec dim} (unit : ‖axis‖ = 1) {site : ℝ × ℝ} (member : site ∈ box) :
    (parametrize (sampleFoot rot unit site)).val = placed rot axis (physicalPoint center site.1 site.2) :=
  frame.pointSamples _ member.1 _ member.2 rot axis unit _ rfl

theorem sampled_normal (frame : CenterFrame dim center parametrize normal) (rot : Rotation)
    {axis : Vec dim} (unit : ‖axis‖ = 1) {site : ℝ × ℝ} (member : site ∈ chamber) :
    normal (parametrize (sampleFoot rot unit site)).val = placed rot axis (compactNormal (physicalPoint center) site.1 site.2) := by
  have memberImage : (parametrize (sampleFoot 1 unit site)) ∈ PhysicalSignedTube.surface dim center :=
    frame.image ▸ mem_range_self _
  have canon := (sampled_position frame 1 unit (mem_box member)).trans (action_identity _)
  have mem : Folded.meridianPoint axis (physicalPoint center site.1 site.2) ∈ Round.inSpace (PhysicalSignedTube.surface dim center) :=
    ⟨_, memberImage, canon⟩
  rw [sampled_position frame _ unit (mem_box member), placed, frame.rotatedNormal _ _ _ mem,
    frame.sectionNormal _ _ member _ unit]
  rfl

theorem uncollapsed [NeZero dim] (frame : CenterFrame dim center parametrize normal)
    {site : ℝ × ℝ} (member : site ∈ chamber) : let point := physicalPoint center site.1 site.2
    point 2 ≠ 0 ∧ ∀ index, gap point.ofLp index ≠ 0 := by
  let axis := sectionAxis dim
  let unit : ‖axis‖ = 1 := sectionAxis_unit dim
  let point := physicalPoint center site.1 site.2
  let ref := reference site
  have rigid (left right : Rotation) {first second : Vec dim} (unitL : ‖first‖ = 1) (unitR : ‖second‖ = 1)
      (zero : dist (placed left first point) (placed right second point) ^ 2 = 0) :
      dist (source left first ref) (source right second ref) ^ 2 = 0 := by
    have equal : placed left first point = placed right second point := dist_eq_zero.mp (sq_eq_zero_iff.mp zero)
    have sourceEq : sampleFoot left unitL site = sampleFoot right unitR site :=
      frame.embedded.isEmbedding.injective <| Subtype.ext <| (sampled_position frame left unitL (mem_box member)).trans <|
        equal.trans (sampled_position frame right unitR (mem_box member)).symm
    have vecEq := congrArg Subtype.val sourceEq
    change source left first ref = source right second ref at vecEq
    rw [vecEq, dist_self]; norm_num
  constructor
  · intro zero
    have same := rigid 1 1 unit (first := axis) (second := -axis) (by simpa using unit) (by
      rw [placed_dist_sq, show point 2 = 0 from zero]; simp)
    rw [source_dist_sq, smul_neg, sub_neg_eq_add, ← two_smul ℝ, norm_smul, norm_smul, unit] at same
    have positive := cos_beta_pos member.1
    norm_num [ref, reference, abs_of_pos positive] at same
    exact positive.ne' same
  · intro index zero
    obtain ⟨rot, weight, positive, swap⟩ := swap_chord index
    have same := rigid rot 1 unit unit (by rw [placed_dist_sq, swap, show gap point.ofLp index = 0 from zero]; simp)
    rw [source_dist_sq, swap] at same
    have gapPos := reference_gaps_pos member.1 ⟨member.2.1.le, member.2.2⟩ index
    simp only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add] at same
    exact (mul_pos positive (sq_pos_of_pos gapPos)).ne' same

theorem orbit_data [NeZero dim] (frame : CenterFrame dim center parametrize normal)
    (dimension : dim = 4 ∨ dim = 6) (bounds : physicalBounds dim center) {site : ℝ × ℝ} (member : site ∈ chamber) :
    let point := physicalPoint center site.1 site.2
    let nor := compactNormal (physicalPoint center) site.1 site.2
    Function.Injective (Polar.eigenvalues point) ∧ point 2 ≠ 0 ∧
      (∀ row col, |Polar.eigenvalues nor row - Polar.eigenvalues nor col| ≤
        133/2 * |Polar.eigenvalues point row - Polar.eigenvalues point col|) ∧ |nor 2| ≤ 133/2 * |point 2| := by
  let point := physicalPoint center site.1 site.2
  let nor := compactNormal (physicalPoint center) site.1 site.2
  obtain ⟨axial, gaps⟩ := uncollapsed frame member
  obtain ⟨_, gapCurv, axialCurv⟩ := potential_components frame dimension bounds member
  have raw (idx : Fin 3) : |gap nor.ofLp idx| ≤ 133/2 * |gap point.ofLp idx| := by
    have h := (gapCurv idx).le
    change |-(gap nor.ofLp idx / gap point.ofLp idx)| ≤ _ at h
    rw [abs_neg, abs_div] at h
    exact (div_le_iff₀ (abs_pos.mpr (gaps idx))).mp h
  have ratios (idx : Fin 3) : |differences (Polar.eigenvalues nor) idx| ≤ 133/2 * |differences (Polar.eigenvalues point) idx| := by
    rw [differences_eq, differences_eq, abs_mul, abs_mul, planeGap_eq, planeGap_eq, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (raw idx) (abs_nonneg _)
  have neDiff (idx : Fin 3) : differences (Polar.eigenvalues point) idx ≠ 0 := by
    rw [differences_eq, planeGap_eq]; exact mul_ne_zero (difference_scale_pos idx).ne' (gaps idx)
  dsimp only
  refine ⟨?_, axial, ?_, ?_⟩
  · have a := sub_ne_zero.mp (neDiff 0)
    have b := sub_ne_zero.mp (neDiff 1)
    have c := sub_ne_zero.mp (neDiff 2)
    intro row col equal
    fin_cases row <;> fin_cases col <;> first | rfl | contradiction | exact False.elim (a equal.symm) | exact False.elim (b equal.symm) | exact False.elim (c equal.symm)
  · have a := ratios 0
    have b := ratios 1
    have c := ratios 2
    have rev (row col : Fin 3) (h : |Polar.eigenvalues nor row - Polar.eigenvalues nor col| ≤
        133/2 * |Polar.eigenvalues point row - Polar.eigenvalues point col|) :
        |Polar.eigenvalues nor col - Polar.eigenvalues nor row| ≤ 133/2 * |Polar.eigenvalues point col - Polar.eigenvalues point row| := by
      rwa [abs_sub_comm (Polar.eigenvalues nor col), abs_sub_comm (Polar.eigenvalues point col)]
    intro row col
    fin_cases row <;> fin_cases col <;> first | exact a | exact b | exact c | exact rev _ _ a | exact rev _ _ b | exact rev _ _ c | simp
  · change |-nor 2 / point 2| < _ at axialCurv
    rw [abs_div, abs_neg] at axialCurv
    exact (div_le_iff₀ (abs_pos.mpr axial)).mp axialCurv.le

end Cartan.PhysicalOffsetSampleCoordinates
