import Cartan.Lib.PhysicalGraphPlacement
import Cartan.Lib.PhysicalTubeTransfer
import Cartan.Lib.PhysicalChamberOrbitChords
import Cartan.Lib.PhysicalChamberOrbitSigns

noncomputable section

open Set Metric Filter Topology Manifold
open scoped ContDiff Manifold Matrix.Norms.Frobenius InnerProductSpace

namespace Cartan.FoldedNormalSectionSamples

open PhysicalTubeTransfer PhysicalSectionRealization PhysicalChamberOrbitChords PhysicalGraphPlacement

def point (center : PhysicalCenter) (pair : ℝ × ℝ) := (physicalFrame center pair.1 pair.2).1
def normalAt (center : PhysicalCenter) (pair : ℝ × ℝ) := (physicalFrame center pair.1 pair.2).2

variable {dim : ℕ} [NeZero dim] {center : PhysicalCenter} {base : Parametrization dim} {normal : AmbientField dim}

abbrev position (base : Parametrization dim) (foot : Sphere (dim + 4)) := (base foot).val
abbrev variation (base : Parametrization dim) (normal : AmbientField dim) (foot : Sphere (dim + 4)) := normal (base foot).val

omit [NeZero dim] in
theorem ambient_smooth (emb : NormalEmbedding ∞ ∞ base normal) :
    ContMDiff (𝓡 (dim + 4)) 𝓘(ℝ, Vec (dim + 6)) 4 (position base) ∧
    ContMDiff (𝓡 (dim + 4)) 𝓘(ℝ, Vec (dim + 6)) 4 (variation base normal) :=
  ⟨(contMDiff_coe_sphere (n := dim + 5) (E := Vec (dim+6))).comp (emb.embedded.contMDiff.of_le (by norm_num)),
    emb.smoothNormal.of_le (by norm_num)⟩

private theorem canonical {field : Field (Vec 4)} {values : Sphere (dim + 4) → Vec (dim + 6)}
    (samples : Samples field values) {pair : ℝ × ℝ} (member : pair ∈ box) :
    values (sourceFoot dim pair) = place 1 (sectionAxis dim) (sectionAxis_unit dim) (field pair.1 pair.2) :=
  samples pair.1 member.1 pair.2 member.2 _ _ (sectionAxis_unit dim) _ rfl

theorem regular_section {field : Field (Vec 4)} {values : Sphere (dim + 4) → Vec (dim + 6)}
    (samples : Samples field values) (smooth : ContMDiff (𝓡 (dim + 4)) 𝓘(ℝ, Vec (dim + 6)) 4 values)
    {pair : ℝ × ℝ} (member : interior pair.1 pair.2) : ContDiffAt ℝ 4 (Function.uncurry field) pair := by
  have ext := (readSection_smooth dim).contMDiff.comp (smooth.comp (sourceFoot_smooth dim))
  apply (contMDiff_iff_contDiff.mp ext).contDiffAt.congr_of_eventuallyEq
  filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds (show pair ∈ PhysicalChamberForms.chamber from member)] with arg harg
  change field arg.1 arg.2 = readSection dim (values (sourceFoot dim arg))
  rw [canonical samples (PhysicalChamberOrbitSigns.mem_box harg)]
  change _ = readSection dim (act 1 1 (Folded.meridianPoint (sectionAxis dim) _))
  rw [action_identity, meridian_eq_section, read_sectionPoint]

theorem section_data (emb : NormalEmbedding ∞ ∞ base normal)
    (ps : Samples (fun xx zz => (physicalFrame center xx zz).1) (position base))
    (ns : Samples (fun xx zz => (physicalFrame center xx zz).2) (variation base normal))
    {pair : ℝ × ℝ} (member : interior pair.1 pair.2) :
    ContDiffAt ℝ 4 (point center) pair ∧ ContDiffAt ℝ 4 (normalAt center) pair ∧
    ‖point center pair‖ = 1 ∧ ‖normalAt center pair‖ = 1 ∧ ⟪point center pair, normalAt center pair⟫_ℝ = 0 ∧
    ∀ vel, ⟪normalAt center pair, fderiv ℝ (point center) pair vel⟫_ℝ = 0 := by
  let lift := place 1 (sectionAxis dim) (sectionAxis_unit dim)
  let foot := sourceFoot dim pair
  have smooth := ambient_smooth emb
  have psmooth := regular_section ps smooth.1 member
  have nsmooth := regular_section ns smooth.2 member
  have pp : position base foot = lift (point center pair) := canonical ps (PhysicalChamberOrbitSigns.mem_box member)
  have nn : variation base normal foot = lift (normalAt center pair) := canonical ns (PhysicalChamberOrbitSigns.mem_box member)
  have norms : ‖position base foot‖ = 1 := mem_sphere_zero_iff_norm.mp (base foot).property
  have orth : ‖variation base normal foot‖ = 1 ∧ ⟪position base foot, variation base normal foot⟫_ℝ = 0 :=
    emb.unit _ ⟨_, mem_range_self foot, rfl⟩
  rw [pp, lift.norm_map] at norms
  rw [pp, nn, lift.norm_map, lift.inner_map_map] at orth
  refine ⟨psmooth, nsmooth, norms, orth.1, orth.2, fun vel => ?_⟩
  have germ : (position base ∘ sourceFoot dim) =ᶠ[𝓝 pair] lift ∘ point center := by
    filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds (show pair ∈ PhysicalChamberForms.chamber from member)] with arg harg
    exact canonical ps (PhysicalChamberOrbitSigns.mem_box harg)
  have sourceDiff := (sourceFoot_smooth dim).contMDiffAt (x := pair) |>.mdifferentiableAt (by norm_num)
  have targetDiff := smooth.1.contMDiffAt (x := foot) |>.mdifferentiableAt (by norm_num)
  have chain := DFunLike.congr_fun (mfderiv_comp pair targetDiff sourceDiff) vel
  have localDiff : DifferentiableAt ℝ (point center) pair := psmooth.differentiableAt (by norm_num)
  have equal := (germ.fderiv_eq (𝕜 := ℝ)).trans (lift.toContinuousLinearMap.hasFDerivAt.comp pair localDiff.hasFDerivAt).fderiv
  rw [mfderiv_eq_fderiv] at chain
  have result := emb.perpendicular foot (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 (dim+4)) (sourceFoot dim) pair vel)
  change ⟪variation base normal foot, (mfderiv (𝓡 (dim+4)) 𝓘(ℝ, Vec (dim+6)) (position base) foot)
    (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 (dim+4)) (sourceFoot dim) pair vel)⟫_ℝ = 0 at result
  change fderiv ℝ (position base ∘ sourceFoot dim) pair vel = _ at chain
  rw [equal] at chain
  calc
    _ = ⟪lift (normalAt center pair), lift (fderiv ℝ (point center) pair vel)⟫_ℝ := (lift.inner_map_map ..).symm
    _ = 0 := by rw [← nn, show lift (fderiv ℝ (point center) pair vel) = _ from chain]; exact result

theorem collapsed_gaps
    (ps : Samples (fun xx zz => (physicalFrame center xx zz).1) (position base))
    (ns : Samples (fun xx zz => (physicalFrame center xx zz).2) (variation base normal))
    {pair : ℝ × ℝ} (member : pair ∈ box) :
    (point center pair 2 = 0 → normalAt center pair 2 = 0) ∧
    ∀ index, gap (point center pair).ofLp index = 0 → gap (normalAt center pair).ofLp index = 0 := by
  let make (rot : Rotation) (axis : Vec dim) (unit : ‖axis‖ = 1) : Sphere (dim + 4) :=
    ⟨source rot axis (reference pair), mem_sphere_zero_iff_norm.mpr (source_norm rot unit pair)⟩
  have inherited (rot rot' : Rotation) (axis ax' : Vec dim) (unit : ‖axis‖ = 1) (unit' : ‖ax'‖ = 1)
      (same : placed rot axis (point center pair) = placed rot' ax' (point center pair)) :
      placed rot axis (normalAt center pair) = placed rot' ax' (normalAt center pair) := by
    have a := ps _ member.1 _ member.2 rot axis unit (make rot axis unit) rfl
    have b := ps _ member.1 _ member.2 rot' ax' unit' (make rot' ax' unit') rfl
    have eq : position base (make rot axis unit) = position base (make rot' ax' unit') := a.trans (same.trans b.symm)
    exact (ns _ member.1 _ member.2 rot axis unit _ (show (make rot axis unit).val = _ from rfl)).symm.trans <|
      (congrArg normal eq).trans (ns _ member.1 _ member.2 rot' ax' unit' (make rot' ax' unit') rfl)
  let axis := sectionAxis dim
  have unit : ‖axis‖ = 1 := sectionAxis_unit dim
  constructor
  · intro zero
    have matchPoint : placed 1 axis (point center pair) = placed 1 (-axis) (point center pair) := by
      rw [placed_blocks, placed_blocks, zero, zero_smul, zero_smul]
    have equal := congrArg (fun vec : Vec (dim+6) => (coordinates dim vec).fst) (inherited 1 1 axis (-axis) unit (norm_neg axis |>.trans unit) matchPoint)
    simp only [placed_blocks, LinearIsometryEquiv.apply_symm_apply] at equal
    change normalAt center pair 2 • axis = normalAt center pair 2 • (-axis) at equal
    have hz : (2 * normalAt center pair 2) • axis = 0 := by
      rw [smul_neg] at equal
      rw [two_mul, add_smul]
      exact add_eq_zero_iff_eq_neg.mpr equal
    exact (mul_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right (norm_ne_zero_iff.mp (unit.trans_ne one_ne_zero)))).resolve_left (by norm_num)
  · intro index zero
    obtain ⟨rot, factor, factorPos, formula⟩ := swap_chord index
    have chord (coord : Vec 4) : dist (placed rot axis coord) (placed 1 axis coord) ^ 2 = factor * gap coord.ofLp index ^ 2 := by
      simp only [placed_dist_sq, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), formula, zero_add, add_zero]
    have pc := chord (point center pair)
    rw [zero] at pc
    have equal : placed rot axis (point center pair) = placed 1 axis (point center pair) := dist_eq_zero.mp (by nlinarith)
    have nc := chord (normalAt center pair)
    rw [inherited rot 1 axis axis unit unit equal, dist_self] at nc
    have hz : factor * gap (normalAt center pair).ofLp index ^ 2 = 0 := by simpa using nc.symm
    exact pow_eq_zero_iff (by decide : 2 ≠ 0) |>.mp ((mul_eq_zero.mp hz).resolve_left factorPos.ne')

end Cartan.FoldedNormalSectionSamples
