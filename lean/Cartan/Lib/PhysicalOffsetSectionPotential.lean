import Cartan.Lib.PhysicalChamberJets
import Cartan.Lib.PhysicalChamberOrbitSigns
import Cartan.Lib.PhysicalTubeTransfer

noncomputable section

open Set Filter Topology Manifold Metric
open scoped ContDiff Manifold InnerProductSpace Matrix.Norms.Frobenius

namespace Cartan.PhysicalOffsetSectionPotential

open PhysicalTubeTransfer PhysicalSectionRealization PhysicalChamberOrbitChords PhysicalChamberOrbitSigns
  PhysicalChamberForms PhysicalChamberJets

variable {dim : ℕ} [NeZero dim] {center : PhysicalCenter} {parametrize : Parametrization dim}
  {normal : AmbientField dim}

theorem section_sample (frame : CenterFrame dim center parametrize normal)
    {pair : ℝ × ℝ} (member : pair ∈ box) :
    (parametrize (sourceFoot dim pair)).val = Folded.meridianPoint (sectionAxis dim)
      (physicalPoint center pair.1 pair.2) := by
  exact (frame.pointSamples _ member.1 _ member.2 1 _ (sectionAxis_unit dim) _ rfl).trans (action_identity _)

theorem section_jet_regularity (frame : CenterFrame dim center parametrize normal)
    {pair : ℝ × ℝ} (member : pair ∈ chamber) :
    ContDiffAt ℝ 4 (Function.uncurry (physicalPoint center)) pair ∧
    ContDiffAt ℝ 3 (Function.uncurry (compactNormal (physicalPoint center))) pair := by
  let src := sourceFoot dim
  let point (base : Sphere (dim + 4)) := (parametrize base).val
  have regPos : ContMDiff (𝓡 (dim + 4)) 𝓘(ℝ, Vec (dim + 6)) 4 point :=
    (contMDiff_coe_sphere (n := dim + 5) (E := Vec (dim + 6))).comp frame.embedded.contMDiff
  have pos : ContDiff ℝ 4 (readSection dim ∘ point ∘ src) := contMDiff_iff_contDiff.mp <|
    (readSection_smooth dim).contMDiff.comp (regPos.comp (sourceFoot_smooth dim))
  have nor : ContDiff ℝ 3 (readSection dim ∘ normal ∘ point ∘ src) := contMDiff_iff_contDiff.mp <|
    ((readSection_smooth dim).of_le (by norm_num)).contMDiff.comp
      (frame.smoothNormal.comp ((sourceFoot_smooth dim).of_le (by norm_num)))
  constructor
  · apply pos.contDiffAt.congr_of_eventuallyEq
    filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds member] with arg harg
    change _ = readSection dim (parametrize (sourceFoot dim arg)).val
    rw [section_sample frame (mem_box harg), meridian_eq_section, read_sectionPoint]
    rfl
  · apply nor.contDiffAt.congr_of_eventuallyEq
    filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds member] with arg harg
    change _ = readSection dim (normal (parametrize (sourceFoot dim arg)).val)
    rw [section_sample frame (mem_box harg), frame.sectionNormal _ _ harg _ (sectionAxis_unit dim),
      meridian_eq_section, read_sectionPoint]
    rfl

def sectionShape (geom : PhysicalGeometry) := geom.metric⁻¹ * geom.secondForm

theorem potential_components (frame : CenterFrame dim center parametrize normal)
    (dimension : dim = 4 ∨ dim = 6) (bounds : physicalBounds dim center)
    {pair : ℝ × ℝ} (member : pair ∈ chamber) :
    let geom := geometry dim center pair.1 pair.2
    let shape := sectionShape geom
    (shape * shape).trace < 4393 ∧ (∀ index, |geom.gapCurv index| < 133 / 2) ∧ |geom.axialCurv| < 133 / 2 := by
  let geom := geometry dim center pair.1 pair.2
  let shape := sectionShape geom
  have smooth := (section_jet_regularity frame member).1
  have pos : geom.metric.PosSemidef := Matrix.posSemidef_gram (𝕜 := ℝ) _
  have sym : geom.secondForm.IsHermitian := by
    ext first second
    change inner ℝ (derivAxis second (derivAxis first (physicalPoint center)) pair.1 pair.2) _ =
      inner ℝ (derivAxis first (derivAxis second (physicalPoint center)) pair.1 pair.2) _
    rw [second_axis_eq smooth, second_axis_eq smooth, (smooth.isSymmSndFDerivAt (by norm_num)).eq]
  have traceNonneg : 0 ≤ (shape * shape).trace := trace_shape_square_nonneg pos sym
  have check := (bounds _ _ member).2.2.1
  have upper : geom.potential < 4393 := check.trans_le (by split <;> norm_num)
  change (↑(dim + 4) + (shape * shape).trace + (∑ index, geom.gapCurv index ^ 2) +
    (dim - 1 : ℕ) * geom.axialCurv ^ 2 : ℝ) < 4393 at upper
  have count : (1 : ℝ) ≤ (dim - 1 : ℕ) := by rcases dimension with rfl | rfl <;> norm_num
  have axial := mul_le_mul_of_nonneg_right count (sq_nonneg geom.axialCurv)
  have sumNonneg := Finset.sum_nonneg (s := Finset.univ) (fun index _ => sq_nonneg (geom.gapCurv index))
  have baseNonneg : (0 : ℝ) ≤ (dim + 4 : ℕ) := Nat.cast_nonneg _
  refine ⟨by linarith [sq_nonneg geom.axialCurv], fun index => ?_, ?_⟩
  · have single := Finset.single_le_sum (f := fun axis => geom.gapCurv axis ^ 2)
        (fun axis _ => sq_nonneg _) (Finset.mem_univ index)
    nlinarith [sq_abs (geom.gapCurv index), sq_nonneg geom.axialCurv, abs_nonneg (geom.gapCurv index)]
  · nlinarith [sq_abs geom.axialCurv, abs_nonneg geom.axialCurv]

theorem trace_square_at_eigenvalue (shape : SqMat 2) (value : ℝ)
    (root : (shape - Matrix.diagonal (fun _ => value)).det = 0) :
    (shape * shape).trace = value ^ 2 + (shape.trace - value) ^ 2 := by
  simp [Matrix.det_fin_two, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two] at root ⊢
  linarith only [show (shape 0 0 - value) * (shape 1 1 - value) - shape 0 1 * shape 1 0 = 0 from root]

theorem section_eigenvalue_bound (frame : CenterFrame dim center parametrize normal)
    (dimension : dim = 4 ∨ dim = 6) (bounds : physicalBounds dim center)
    {pair : ℝ × ℝ} (member : pair ∈ chamber) (value : ℝ)
    (root : (sectionShape (geometry dim center pair.1 pair.2) - Matrix.diagonal (fun _ => value)).det = 0) :
    |value| < 67 := by
  have upper := (potential_components frame dimension bounds member).1
  rw [trace_square_at_eigenvalue _ _ root] at upper
  nlinarith [sq_nonneg ((sectionShape (geometry dim center pair.1 pair.2)).trace - value), sq_abs value, abs_nonneg value]

end Cartan.PhysicalOffsetSectionPotential
