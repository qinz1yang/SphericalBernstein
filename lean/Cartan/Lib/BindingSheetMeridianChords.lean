import Cartan.Lib.BindingSheetMeridian

noncomputable section

open Set Filter Metric Topology
open scoped ContDiff NNReal

namespace Cartan.BindingSheetMeridianChords

open Folded FoldedCenterPreparation FoldedBindingCollar SharpContinuation BindingSheetRadiusHeight
open BindingSheetFrameEstimates BindingSheetMeridian

private abbrev wall := Real.pi / 6

private theorem continuous_error_of_parts {points normal : ℝ → Vec 3} {values : ℝ → ℝ} (radial : ℝ)
    (angles : ContinuousOn values labels) (center : ContinuousOn points labels)
    (normals : ContinuousOn normal labels) : ContinuousOn (fun label => radial •
      ((Real.cos (values label) • points label + Real.sin (values label) • normal label) - reference label)) labels := by
  have ref : Continuous reference := continuous_iff_continuousAt.mpr fun label => (reference_deriv label).continuousAt
  exact (continuousOn_const (c := radial)).smul ((((Real.continuous_cos.comp_continuousOn angles).smul center).add
    ((Real.continuous_sin.comp_continuousOn angles).smul normals)).sub ref.continuousOn)

private theorem restrict_label {Target : Type*} [TopologicalSpace Target] {field : Field Target} {time : ℝ}
    (cont : ∀ label ∈ labels, ContinuousAt (Function.uncurry field) (time,label)) :
    ContinuousOn (field time) labels := fun label valid =>
  ((cont label valid).comp (f := fun angle : ℝ => (time,angle)) (x := label)
    (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt

private theorem height_slice {height : Field ℝ} (cont : ContinuousOn (Function.uncurry height) (univ ×ˢ labels))
    (time : ℝ) : ContinuousOn (height time) labels := by
  change ContinuousOn ((Function.uncurry height) ∘ (fun label : ℝ => (time,label))) labels
  apply cont.comp (continuous_const.prodMk continuous_id).continuousOn
  exact fun _ valid => ⟨trivial, valid⟩

private theorem continuous_sample {sectionMap : Field (Vec 4)} {height : Field ℝ} {param radial : ℝ}
    (angles : ContinuousOn (height (logAt param radial)) labels)
    (center : ContinuousOn (sectionSlice sectionMap (logAt param radial)) labels)
    (normal : ContinuousOn (sliceNormal (sectionSlice sectionMap) (logAt param radial)) labels) :
    ContinuousOn (error param sectionMap height radial) labels := by
  exact continuous_error_of_parts radial angles center normal

private theorem label_continuous {moving : MovingData} {param : ℝ} (tube : BufferedTube moving param)
    {rows : BandRows} (caps : SmoothCapRows (fittedRows moving param) rows)
    (buffer : SectionBuffer (roundSection moving rows)) {height : Field ℝ}
    (continuousHeight : ContinuousOn (Function.uncurry height) (univ ×ˢ labels)) (radial : ℝ) :
    ContinuousOn (error param (roundSection moving rows) height radial) labels := by
  let time := logAt param radial
  let points := sectionSlice (roundSection moving rows)
  refine continuous_sample (param := param) (radial := radial) (sectionMap := roundSection moving rows)
    (height := height) (height_slice continuousHeight time) ?_ ?_
  · apply restrict_label (field := points) (time := time)
    intro label valid
    exact (FoldedEndpointAngularFrame.log_slice tube (fun band => (caps band).1) buffer time valid).1.continuousAt
  · apply restrict_label (field := sliceNormal points) (time := time)
    intro label valid
    exact (FoldedEndpointAngularFrame.log_normal tube (fun band => (caps band).1) buffer time valid).1.continuousAt

private theorem mirror_error {moving : MovingData} {rows : BandRows} {height : Field ℝ} {param : ℝ}
    (odd : ∀ time label, label ∈ labels → height time (-label) = -height time label)
    (radial label : ℝ) (valid : label ∈ labels) :
    error param (roundSection moving rows) height radial (-label) =
      FoldedOrbitGapReflection.mirror (error param (roundSection moving rows) height radial label) := by
  have ref : reference (-label) = FoldedOrbitGapReflection.mirror (reference label) := by
    change (!₂[Real.cos (-label), Real.sin (-label), 0] : Vec 3) = !₂[Real.cos label, -Real.sin label, -(0:ℝ)]
    simp
  simp only [error, polarHeight, odd _ _ valid, FoldedEndpointSignedGraph.parallel_reflect, ref, map_smul, map_sub]

private theorem positive_valid {label : ℝ} (valid : label ∈ Icc 0 wall) : label ∈ labels :=
  ⟨by linarith [valid.1, Real.pi_pos], valid.2⟩

private theorem signed_lipschitz {field : ℝ → Vec 3} {constant : ℝ}
    (odd : ∀ label ∈ labels, field (-label) = FoldedOrbitGapReflection.mirror (field label))
    (positive : ∀ left ∈ Icc 0 wall, ∀ right ∈ Icc 0 wall, dist (field left) (field right) ≤ constant * dist left right) :
    ∀ left ∈ labels, ∀ right ∈ labels, dist (field left) (field right) ≤ constant * dist left right := by
  have mirrorDist (left right : ℝ) (first : left ∈ Icc 0 wall) (second : right ∈ Icc 0 wall) :
      dist (field (-left)) (field (-right)) = dist (field left) (field right) := by
    rw [odd left (positive_valid first), odd right (positive_valid second), dist_eq_norm, ← map_sub,
      FoldedOrbitGapReflection.mirror_norm, dist_eq_norm]
  have zero : (0 : ℝ) ∈ Icc 0 wall := ⟨le_rfl, by positivity⟩
  have ordered : ∀ left ∈ labels, ∀ right ∈ labels, left ≤ right →
      dist (field left) (field right) ≤ constant * dist left right := by
    intro left first right second order
    by_cases pos : 0 ≤ left
    · exact positive left ⟨pos,first.2⟩ right ⟨pos.trans order,second.2⟩
    by_cases neg : right ≤ 0
    · have firstMem : -left ∈ Icc 0 wall := ⟨by linarith, neg_le.mp first.1⟩
      have secondMem : -right ∈ Icc 0 wall := ⟨by linarith, neg_le.mp second.1⟩
      simpa only [neg_neg, dist_neg_neg] using (mirrorDist _ _ firstMem secondMem).trans_le
        (positive _ firstMem _ secondMem)
    · have firstMem : -left ∈ Icc 0 wall := ⟨by linarith, neg_le.mp first.1⟩
      have secondMem : right ∈ Icc 0 wall := ⟨by linarith, second.2⟩
      have low := (mirrorDist _ _ firstMem zero).trans_le (positive _ firstMem _ zero)
      have high := positive _ zero _ secondMem
      simp only [neg_neg, neg_zero, Real.dist_eq, sub_zero, zero_sub, abs_neg,
        abs_of_nonpos (le_of_not_ge pos), abs_of_nonneg secondMem.1] at low high
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr order)]
      exact (dist_triangle _ (field 0) _).trans (by linarith only [low, high])
  intro left first right second
  rcases le_total left right with order | order
  · exact ordered _ first _ second order
  · simpa only [dist_comm (field right) (field left), dist_comm right left] using ordered _ second _ first order

theorem collar {moving : MovingData} {param : ℝ} (positive : 0 < param)
    (tube : BufferedTube moving param) {rows : BandRows} (caps : SmoothCapRows (fittedRows moving param) rows)
    (buffer : SectionBuffer (roundSection moving rows)) :
    ∃ width > (0 : ℝ), width ≤ 1/2 ∧ ∀ height : Field ℝ, ChamberSmooth height →
      ContinuousOn (Function.uncurry height) (univ ×ˢ labels) →
      (∀ time label, label ∈ labels → height time (-label) = -height time label) →
      ClosedJet param (roundSection moving rows) height →
      let err := error param (roundSection moving rows) height
      (∀ radial ∈ Ioo 0 width, ∀ first ∈ labels, ∀ second ∈ labels,
        dist (err radial first) (err radial second) ≤ radial/32 * dist first second) ∧
      (∀ first ∈ Ioo 0 width, ∀ second ∈ Ioo 0 width, ∀ label ∈ labels,
        dist (err first label) (err second label) ≤ dist first second / 32) := by
  obtain ⟨width, widthPos, half, bounds⟩ := positive_jets positive tube caps buffer
  refine ⟨width, widthPos, half, ?_⟩
  intro height smooth continuousHeight odd gate
  let err := error param (roundSection moving rows) height
  have jets := bounds height smooth gate
  have cont := label_continuous tube caps buffer continuousHeight
  have complete : closure (Ioo (0:ℝ) wall) = Icc 0 wall := closure_Ioo (by positivity : 0 < wall).ne
  constructor
  · intro radial inside
    apply signed_lipschitz (mirror_error odd radial)
    let constant : ℝ≥0 := ⟨radial/32, by positivity [inside.1]⟩
    have lip : LipschitzOnWith constant (err radial) (Ioo 0 wall) := by
      apply (convex_Ioo ..).lipschitzOnWith_of_nnnorm_deriv_le
      · intro label valid
        obtain ⟨vel, der, _⟩ := (jets radial inside label valid).2
        exact der.differentiableAt
      · intro label valid
        obtain ⟨vel, der, estimate⟩ := (jets radial inside label valid).2
        exact NNReal.coe_le_coe.mp (der.deriv.symm ▸ estimate : ‖deriv (err radial) label‖ ≤ radial/32)
    have c : ContinuousOn (err radial) (closure (Ioo 0 wall)) := by
      rw [complete]; exact (cont radial).mono (fun _ valid => positive_valid valid)
    have extension := lip.closure c
    rw [complete] at extension
    exact extension.dist_le_mul
  · intro first firstMem second secondMem
    have onOpen (label : ℝ) (valid : label ∈ Ioo 0 wall) :
        dist (err first label) (err second label) ≤ dist first second / 32 := by
      let path := fun radial => err radial label
      have derivatives := fun radial inside => (jets radial inside label valid).1
      have estimate := (convex_Ioo (0:ℝ) width).norm_image_sub_le_of_norm_deriv_le (f := path)
        (C := 1/32) (fun radial inside => (derivatives radial inside).choose_spec.1.differentiableAt)
        (fun radial inside => (derivatives radial inside).choose_spec.1.deriv.symm ▸ (derivatives radial inside).choose_spec.2)
        secondMem firstMem
      simpa only [path, dist_eq_norm, div_eq_mul_inv, one_mul, mul_comm (32:ℝ)⁻¹] using estimate
    have onClosed {label : ℝ} (valid : label ∈ Icc 0 wall) :
        dist (err first label) (err second label) ≤ dist first second / 32 := by
      apply le_on_closure onOpen _ continuousOn_const (complete.symm ▸ valid)
      rw [complete]
      have both : ContinuousOn (fun angle => (err first angle, err second angle)) (Icc 0 wall) :=
        ((cont first).prodMk (cont second)).mono (fun _ hit => positive_valid hit)
      exact continuous_dist.comp_continuousOn both
    intro label valid
    by_cases pos : 0 ≤ label
    · exact onClosed ⟨pos,valid.2⟩
    · have mem : -label ∈ Icc 0 wall := ⟨by linarith, neg_le.mp valid.1⟩
      have firstEq := mirror_error (param := param) (moving := moving) (rows := rows) odd first (-label) (positive_valid mem)
      have secondEq := mirror_error (param := param) (moving := moving) (rows := rows) odd second (-label) (positive_valid mem)
      simp only [neg_neg] at firstEq secondEq
      change dist (err first label) (err second label) ≤ _
      change err first label = _ at firstEq
      change err second label = _ at secondEq
      rw [firstEq, secondEq, dist_eq_norm, ← map_sub, FoldedOrbitGapReflection.mirror_norm, ← dist_eq_norm]
      exact onClosed mem

end Cartan.BindingSheetMeridianChords
