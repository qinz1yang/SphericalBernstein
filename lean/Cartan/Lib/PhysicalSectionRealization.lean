import Cartan.Lib.PhysicalSignedTube
import Cartan.Lib.PhysicalChamberForms
import Cartan.Lib.PolarSectionCoordinateBlocks
import Cartan.Lib.RoundSphereFlow

noncomputable section

open Set Manifold Metric
open scoped ContDiff Manifold Matrix.Norms.Frobenius

namespace Cartan.PhysicalSectionRealization

open PhysicalSignedTube

theorem conjugate_identity (matrix : traceFree) : conjugate 1 matrix = matrix := by
  apply Subtype.ext
  simp [conjugate]

theorem action_identity {dim : ℕ} (point : Vec (dim + 6)) : act 1 1 point = point := by
  simp [act, conjugate_identity]
  exact (coordinates dim).symm_apply_apply point

def sectionAxis (dim : ℕ) [NeZero dim] : Vec dim := EuclideanSpace.single 0 1

theorem sectionAxis_unit (dim : ℕ) [NeZero dim] : ‖sectionAxis dim‖ = 1 := by
  simp [sectionAxis]

theorem source_identity (dim : ℕ) [NeZero dim] (beta label : ℝ) :
    sourceSample 1 (sectionAxis dim) beta label =
      Round.join (Real.cos beta • sectionAxis dim)
        !₂[Real.sin beta * Real.cos label, Real.sin beta * Real.sin label, 0, 0, 0] := by
  apply (split dim 5).injective
  simp [sourceSample, sourceSection, conjugate_identity, Polar.split_join_vectors]

theorem source_unit (dim : ℕ) [NeZero dim] (beta label : ℝ) :
    ‖sourceSample 1 (sectionAxis dim) beta label‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [sourceSample, LinearIsometryEquiv.norm_map, WithLp.prod_norm_sq_eq_of_L2]
  change ‖sourceSection beta label 2 • sectionAxis dim‖ ^ 2 + ‖frame.symm _‖ ^ 2 = 1 ^ 2
  rw [norm_smul, sectionAxis_unit, mul_one, conjugate_identity, frame.symm_apply_apply]
  simp only [sourceSection, Real.norm_eq_abs, EuclideanSpace.real_norm_sq_eq]
  norm_num [Fin.sum_univ_succ, Real.norm_eq_abs, sq_abs]
  linear_combination Real.sin beta ^ 2 * Real.sin_sq_add_cos_sq label + Real.sin_sq_add_cos_sq beta

def sourceFoot (dim : ℕ) [NeZero dim] (pair : ℝ × ℝ) : Sphere (dim + 4) :=
  ⟨sourceSample 1 (sectionAxis dim) pair.1 pair.2, mem_sphere_zero_iff_norm.mpr (source_unit ..)⟩

theorem sourceFoot_smooth (dim : ℕ) [NeZero dim] :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 (dim + 4)) 4 (sourceFoot dim) := by
  apply ContMDiff.codRestrict_sphere
  apply ContDiff.contMDiff
  apply contDiff_euclidean.mpr
  intro index
  simp_rw [source_identity]
  refine Fin.addCases (m := dim) (n := 5) (fun pos => ?_) (fun pos => ?_) index
  · simp [Round.join]
    fun_prop
  · fin_cases pos <;> simp [Round.join] <;> fun_prop

theorem meridian_eq_section (dim : ℕ) [NeZero dim] (point : Vec 4) :
    Folded.meridianPoint (sectionAxis dim) point = Polar.sectionPoint dim point := by
  apply (coordinates dim).injective
  rw [Folded.meridianPoint, LinearIsometryEquiv.apply_symm_apply, Polar.coordinates_section_blocks]
  congr 2
  apply PiLp.ext
  intro index
  by_cases equal : index = 0
  · subst index
    simp [Polar.axialRay, sectionAxis]
  · simp [Polar.axialRay, sectionAxis, equal]

def readSection (dim : ℕ) [NeZero dim] (point : Vec (dim + 6)) : Vec 4 :=
  !₂[point (Fin.natAdd dim 0), point (Fin.natAdd dim 1), point (Fin.castAdd 6 (0 : Fin dim)),
    point (Fin.natAdd dim 5)]

theorem read_sectionPoint (dim : ℕ) [NeZero dim] (point : Vec 4) :
    readSection dim (Polar.sectionPoint dim point) = point := by
  apply PiLp.ext
  intro index
  fin_cases index <;> simp [readSection, Polar.sectionPoint, Round.join]

theorem readSection_smooth (dim : ℕ) [NeZero dim] : ContDiff ℝ 4 (readSection dim) := by
  apply contDiff_euclidean.mpr
  intro index
  fin_cases index <;> simp [readSection] <;> fun_prop

theorem section_extension {dim : ℕ} [NeZero dim] {center : PhysicalCenter}
    {normal : Vec (dim + 6) → Vec (dim + 6)} (tube : SignedTube dim center normal) :
    ∃ extension : ℝ × ℝ → Vec 4, ContDiff ℝ 4 extension ∧
      ∀ beta ∈ Icc (0 : ℝ) (Real.pi / 2), ∀ label ∈ Icc (-(Real.pi / 6)) (Real.pi / 6),
        extension (beta, label) = physicalPoint center beta label := by
  obtain ⟨parametrize, embedding, _, realizes, _⟩ := tube.parametrization
  refine ⟨fun pair => readSection dim (parametrize (sourceFoot dim pair)).val, ?_, ?_⟩
  · apply contMDiff_iff_contDiff.mp
    exact (readSection_smooth dim).contMDiff.comp <| (contMDiff_coe_sphere (n := dim + 5) (E := Vec (dim + 6))).comp <|
      embedding.contMDiff.comp (sourceFoot_smooth dim)
  · intro beta hbeta label hlabel
    change readSection dim (parametrize (sourceFoot dim (beta, label))).val = _
    rw [realizes beta hbeta label hlabel 1 (sectionAxis dim) (sectionAxis_unit dim)
      (sourceFoot dim (beta, label)) rfl, action_identity, meridian_eq_section, read_sectionPoint]

theorem section_contDiffAt {dim : ℕ} [NeZero dim] {center : PhysicalCenter}
    {normal : Vec (dim + 6) → Vec (dim + 6)} (tube : SignedTube dim center normal)
    {pair : ℝ × ℝ} (member : pair ∈ PhysicalChamberForms.chamber) :
    ContDiffAt ℝ 4 (Function.uncurry (physicalPoint center)) pair := by
  obtain ⟨extension, smooth, agrees⟩ := section_extension tube
  apply smooth.contDiffAt.congr_of_eventuallyEq
  filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds member] with arg harg
  exact (agrees arg.1 ⟨harg.1.1.le, harg.1.2.le⟩ arg.2
    ⟨by linarith [harg.2.1, Real.pi_pos], harg.2.2.le⟩).symm

end Cartan.PhysicalSectionRealization
