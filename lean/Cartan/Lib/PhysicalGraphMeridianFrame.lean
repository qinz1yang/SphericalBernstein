import Cartan.Lib.PhysicalFrameOrbitTransport
import Cartan.Lib.CompactMeridianNormalSelection
import Cartan.Lib.EquatorMeridianStabilizer
import Cartan.Lib.PhysicalChamberJets

noncomputable section

open Set Metric Manifold Filter InnerProductSpace
open scoped ContDiff Manifold Topology InnerProductSpace Matrix.Norms.Frobenius

namespace Cartan.PhysicalGraphMeridianFrame

open PhysicalTubeTransfer PhysicalGraphSampling PhysicalGraphHeight PhysicalTubeGraphEmbedding
  PhysicalTubeDefiningFunction PhysicalTubeGradientNormal PhysicalFrameOrbitTransport PhysicalSectionRealization Round

set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

variable {dim : ℕ} [NeZero dim] {center : PhysicalCenter} {base : Parametrization dim} {baseNormal : AmbientField dim}

abbrev canonical (dim : ℕ) [NeZero dim] := PhysicalGraphPlacement.meridian (sectionAxis dim) (sectionAxis_unit dim)

def sectionRay (center : PhysicalCenter) (beta label : ℝ) := normalDirection
  (physicalFrame center beta label).1 (physicalFrame center beta label).2 (physicalAngle center beta label)

theorem sample_ray (frame : BaseFrame dim center base baseNormal) (bounds : baseBounds dim center)
    (rep : FoldedGraphPresentation.Presentation dim) {source : Sphere (dim+4)} (present : FoldedGraphPresentation.Presents rep source) :
    normalDirection (base source).val (baseNormal (base source).val) (height center source) =
      PhysicalGraphPlacement.place rep.rotation rep.axis rep.axis_unit (sectionRay center rep.beta rep.label) := by
  have same := (presents_iff_sample rep source).mp present
  have point := frame.pointSamples _ rep.beta_mem _ rep.label_mem _ _ rep.axis_unit _ same
  have normal := frame.normalSamples _ rep.beta_mem _ rep.label_mem _ _ rep.axis_unit _ same
  dsimp only at point normal
  simp only [sectionRay, normalDirection, map_add, map_smul]
  rw [normal, point, height_samples bounds rep.beta_mem rep.label rep.rotation rep.axis source same]; rfl

theorem canonical_graph (frame : BaseFrame dim center base baseNormal) (bounds : baseBounds dim center)
    {beta label : ℝ} (hb : beta ∈ Icc 0 (Real.pi/2)) (hl : label ∈ Icc (-(Real.pi/6)) (Real.pi/6)) :
    (graphMap frame.toNormalEmbedding (height center) (sourceFoot dim (beta,label))).val =
      canonical dim (physicalPoint center beta label) := by
  exact (graph_samples frame bounds beta hb label hl 1 _ (sectionAxis_unit dim) _ rfl).trans (action_identity _)

theorem canonical_ray (frame : BaseFrame dim center base baseNormal) (bounds : baseBounds dim center)
    {beta label : ℝ} (hb : beta ∈ Icc 0 (Real.pi/2)) (hl : label ∈ Icc (-(Real.pi/6)) (Real.pi/6)) :
    let source := sourceFoot dim (beta,label)
    normalDirection (base source).val (baseNormal (base source).val) (height center source) =
      canonical dim (sectionRay center beta label) := by
  let rep : FoldedGraphPresentation.Presentation dim := ⟨beta, hb, label, hl, sectionAxis dim, sectionAxis_unit dim, 1⟩
  exact (sample_ray frame bounds rep ((presents_iff_sample rep (sourceFoot dim (beta,label))).mpr rfl)).trans (action_identity _)

theorem section_fixed {value : Vec (dim+6)} (fixed : ∀ pole, EquatorMeridianStabilizer.masked pole value = value) :
    canonical dim (readSection dim value) = value := by
  change Folded.meridianPoint _ _ = _
  rw [meridian_eq_section]
  have kill {index : Fin (dim+6)} (pole : Fin 3) (flip : EquatorMeridianStabilizer.multiplier dim pole index = -1) :
      value index = 0 := by
    have equal := congrArg (fun vec : Vec (dim+6) => vec index) (fixed pole)
    change EquatorMeridianStabilizer.multiplier dim pole index * value index = value index at equal
    rw [flip, neg_one_mul] at equal; linarith
  apply PiLp.ext
  intro index
  refine Fin.addCases (m := dim) (n := 6) (fun pos => ?_) (fun pos => ?_) index
  · by_cases eq : pos = 0
    · subst pos; simp [readSection, Polar.sectionPoint, Round.join]
    · have nz : pos.val ≠ 0 := fun zero => eq (Fin.ext (zero.trans (Fin.val_zero dim).symm))
      have vanish := kill (index := Fin.castAdd 6 pos) 0 (by simp [EquatorMeridianStabilizer.multiplier, EquatorMeridianStabilizer.axialSign, nz])
      simp [readSection, Polar.sectionPoint, Round.join, nz, eq, vanish]
  · have two := kill (index := Fin.natAdd dim 2) 0 (by norm_num [EquatorMeridianStabilizer.multiplier, EquatorMeridianStabilizer.blockSigns, EquatorMeridianStabilizer.turnSign])
    have three := kill (index := Fin.natAdd dim 3) 0 (by norm_num [EquatorMeridianStabilizer.multiplier, EquatorMeridianStabilizer.blockSigns, EquatorMeridianStabilizer.turnSign])
    have four := kill (index := Fin.natAdd dim 4) 1 (by norm_num [EquatorMeridianStabilizer.multiplier, EquatorMeridianStabilizer.blockSigns, EquatorMeridianStabilizer.turnSign])
    fin_cases pos <;> simp [readSection, Polar.sectionPoint, Round.join, two, three, four]

abbrev graph (frame : BaseFrame dim center base baseNormal) := graphMap frame.toNormalEmbedding (height center)

theorem rotate_on_graph (frame : BaseFrame dim center base baseNormal) (bounds : baseBounds dim center)
    {radius : ℝ} {level : Vec (dim+6) → ℝ} (data : Defines base baseNormal radius (height center) level)
    (small : ∀ point : Sphere (dim+4), |height center point| < radius) (source : Sphere (dim+4)) (rotation orthogonal) :
    field level (act rotation orthogonal (graph frame source).val) = act rotation orthogonal (field level (graph frame source).val) := by
  have equal := field_transport data (by norm_num : |(1:ℝ)| = 1) (rotated (Nat.pos_of_ne_zero (NeZero.ne dim)) frame bounds rotation orthogonal) source (small source)
  rw [one_smul] at equal; exact equal

theorem section_derivatives (frame : BaseFrame dim center base baseNormal) (bounds : baseBounds dim center)
    {radius : ℝ} {level : Vec (dim+6) → ℝ} (data : Defines base baseNormal radius (height center) level)
    (small : ∀ point : Sphere (dim+4), |height center point| < radius) {beta label : ℝ} (member : interior beta label) :
    ∀ index, inner ℝ (field level (canonical dim (physicalPoint center beta label)))
      (canonical dim (derivAxis index (physicalPoint center) beta label)) = 0 := by
  let : Fact (Module.finrank ℝ (Vec (dim+6)) = dim+5+1) := ⟨finrank_euclideanSpace_fin⟩
  let site := (beta,label)
  let core := Function.uncurry (physicalPoint center)
  let lifted := fun pair : ℝ × ℝ => (graph frame (sourceFoot dim pair)).val
  have rs : ContDiff ℝ 4 lifted := contMDiff_iff_contDiff.mp <|
    (contMDiff_coe_sphere (n := dim+5) (E := Vec (dim+6))).comp <|
      (graphMap_smooth frame.toNormalEmbedding ((height_smooth bounds).of_le (by norm_num))).comp (sourceFoot_smooth dim)
  have onChamber : ∀ pair ∈ PhysicalGraphHeight.chamber, lifted pair = canonical dim (core pair) := by
    intro pair inside
    exact canonical_graph frame bounds ⟨inside.1.1.le, inside.1.2.le⟩ ⟨by linarith [inside.2.1, Real.pi_pos], inside.2.2.le⟩
  have near : PhysicalGraphHeight.chamber ∈ 𝓝 site := (isOpen_Ioo.prod isOpen_Ioo).mem_nhds member
  have pointEq := onChamber site member
  have coreReg : ContDiffAt ℝ 4 core site := by
    apply ((readSection_smooth dim).comp rs).contDiffAt.congr_of_eventuallyEq
    filter_upwards [near] with pair inside
    rw [Function.comp_apply, onChamber pair inside]
    exact (read_sectionPoint dim _).symm.trans (congrArg (readSection dim) (meridian_eq_section dim _).symm)
  have levelReg : DifferentiableAt ℝ level (canonical dim (core site)) := by
    rw [← pointEq]
    exact (data.regular _ _ (small (sourceFoot dim site))).differentiableAt (by decide)
  have germ : level ∘ canonical dim ∘ core =ᶠ[𝓝 site] fun _ => 0 := by
    filter_upwards [near] with pair inside
    change level (canonical dim (core pair)) = 0
    rw [← onChamber pair inside]
    change level (offset base baseNormal _ _) = 0
    simpa only [one_smul, sub_self] using data.reads (sourceFoot dim pair) _ (small (sourceFoot dim pair)) 1 zero_lt_one
  have rates := levelReg.hasFDerivAt.comp site ((canonical dim).toContinuousLinearMap.hasFDerivAt.comp site
    (coreReg.differentiableAt (by decide)).hasFDerivAt)
  have zero := (rates.congr_of_eventuallyEq germ.symm).unique (hasFDerivAt_const (0 : ℝ) site)
  intro index
  rw [PhysicalChamberJets.axis_eq_fderiv (pair := site) (coreReg.differentiableAt (by decide)), field, direction,
    real_inner_smul_left, inner_gradient_left]
  exact mul_eq_zero_of_right _ (DFunLike.congr_fun zero (PhysicalChamberJets.axis index))

theorem canonical_normal (frame : BaseFrame dim center base baseNormal) (bounds : baseBounds dim center)
    (checked : physicalBounds dim center) {radius : ℝ} {level : Vec (dim+6) → ℝ}
    (data : Defines base baseNormal radius (height center) level) (small : ∀ point : Sphere (dim+4), |height center point| < radius)
    {beta label : ℝ} (member : interior beta label) :
    field level (canonical dim (physicalPoint center beta label)) = canonical dim (compactNormal (physicalPoint center) beta label) := by
  let source := sourceFoot dim (beta,label)
  let sample := physicalPoint center beta label
  let target := canonical dim sample
  let vec := readSection dim (field level target)
  have hb : beta ∈ Icc 0 (Real.pi/2) := ⟨member.1.1.le, member.1.2.le⟩
  have hl : label ∈ Icc (-(Real.pi/6)) (Real.pi/6) := ⟨by linarith [member.2.1, Real.pi_pos], member.2.2.le⟩
  have pointEq : (graph frame source).val = target := canonical_graph frame bounds hb hl
  have subspace : canonical dim vec = field level target := by
    apply section_fixed
    intro pole
    let rot := EquatorMeridianStabilizer.turnMotion pole
    let orth := EquatorMeridianStabilizer.axialMotion dim
    have fixes : act rot orth target = target := by
      rw [EquatorMeridianStabilizer.motion_eq_masked]
      change EquatorMeridianStabilizer.masked pole (Folded.meridianPoint _ _) = Folded.meridianPoint _ _
      rw [meridian_eq_section, EquatorMeridianStabilizer.masked_section]
    have eqn := rotate_on_graph frame bounds data small source rot orth
    rw [pointEq, fixes, EquatorMeridianStabilizer.motion_eq_masked] at eqn; exact eqn.symm
  change field level target = _
  rw [← subspace]
  apply congrArg (canonical dim)
  apply CompactMeridianNormalSelection.compact_eq (ray := sectionRay center beta label)
  · rw [← (canonical dim).norm_map, subspace, ← pointEq]
    exact norm_smul_inv_norm (𝕜 := ℝ) (grad_nonzero data source (small source))
  · rw [← (canonical dim).inner_map_map, subspace]
    change inner ℝ (field level target) target = 0
    rw [← pointEq, field, direction, real_inner_smul_left]
    exact mul_eq_zero_of_right _ (gradient_radial data source (small source))
  · intro index
    rw [← (canonical dim).inner_map_map, subspace]
    exact section_derivatives frame bounds data small member index
  · rw [← (canonical dim).inner_map_map, subspace, ← pointEq, ← canonical_ray frame bounds hb hl]
    exact field_pair_pos data source (small source)
  · exact lt_trans (by norm_num : (0:ℝ) < 3/4) (normal_pairing_interior checked member)

end Cartan.PhysicalGraphMeridianFrame
