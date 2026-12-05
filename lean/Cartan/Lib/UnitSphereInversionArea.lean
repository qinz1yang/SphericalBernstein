import Cartan.Lib.PatchHausdorffInjectiveArea
import Cartan.Lib.PatchHausdorffGramDensity
import Mathlib.Geometry.Euclidean.Inversion.Calculus
import Mathlib.Geometry.Euclidean.Inversion.ImageHyperplane

noncomputable section

open Set MeasureTheory Metric EuclideanGeometry AffineSubspace
open scoped InnerProductSpace ENNReal NNReal MeasureTheory

namespace Cartan.UnitSphereInversionArea

private theorem bisector_neg {dim : ℕ} (pole : Vec dim) :
    ((ℝ ∙ pole)ᗮ : Set (Vec dim)) = (perpBisector pole (-pole) : Set (Vec dim)) := by
  ext point
  rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left,
    SetLike.mem_coe, mem_perpBisector_iff_dist_eq, dist_eq_norm, dist_eq_norm, sub_neg_eq_add]
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real, norm_add_sq_real]
  constructor <;> intro equal <;> linarith

private theorem image_plane {dim : ℕ} (pole : Vec dim) (unit : ‖pole‖ = 1) :
    inversion pole (√2) '' ((ℝ ∙ pole)ᗮ : Set (Vec dim)) = sphere 0 1 \ {pole} := by
  have opposite : -pole - pole = (-2 : ℝ) • pole := by rw [neg_smul, two_smul]; abel
  have distance : dist (-pole) pole = 2 := by
    rw [dist_eq_norm, opposite, norm_smul, unit]
    norm_num
  have distinct : -pole ≠ pole := dist_ne_zero.mp (by rw [distance]; norm_num)
  have center : inversion pole (√2) (-pole) = 0 := by
    change (√2 / dist (-pole) pole) ^ 2 • (-pole - pole) + pole = 0
    rw [distance, div_pow, Real.sq_sqrt (by norm_num), opposite, smul_smul]
    norm_num
  rw [bisector_neg, image_inversion_perpBisector (by positivity) distinct, center, distance,
    Real.sq_sqrt (by norm_num)]
  norm_num

theorem mass_eq_radial_integral {dim : ℕ} (positive : 0 < dim) :
    ((μH[(dim : ℝ)] : Measure (Sphere dim)) univ).toReal =
      (PatchHausdorffArea.normalization dim : ℝ) *
        ∫ point : Vec dim, (2 / (1 + ‖point‖ ^ 2)) ^ dim := by
  let : Fact (Module.finrank ℝ (Vec (dim + 1)) = dim + 1) := ⟨finrank_euclideanSpace_fin⟩
  let pole : Vec (dim + 1) := EuclideanSpace.single (Fin.last dim) 1
  have unit : ‖pole‖ = 1 := by simp [pole]
  have nonzero : pole ≠ 0 := by intro equal; simp [equal] at unit
  let plane := (ℝ ∙ pole)ᗮ
  let coord : plane ≃ₗᵢ[ℝ] Vec dim := (OrthonormalBasis.fromOrthogonalSpanSingleton dim nonzero).repr
  let inclusion : Vec dim →ₗᵢ[ℝ] Vec (dim + 1) := plane.subtypeₗᵢ.comp coord.symm.toLinearIsometry
  let chart := inversion pole (√2) ∘ inclusion
  have orth (point : Vec dim) : inner ℝ (inclusion point) pole = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp (coord.symm point).property
  have distance (point : Vec dim) : dist (inclusion point) pole ^ 2 = 1 + ‖point‖ ^ 2 := by
    rw [dist_eq_norm, norm_sub_sq_real, orth, inclusion.norm_map, unit]; ring
  have away (point : Vec dim) : inclusion point ≠ pole := by
    intro equal
    have impossible := distance point
    rw [equal, dist_self] at impossible
    nlinarith [sq_nonneg ‖point‖]
  have scale (point : Vec dim) : (√2 / dist (inclusion point) pole) ^ 2 = 2 / (1 + ‖point‖ ^ 2) := by
    rw [div_pow, Real.sq_sqrt (by norm_num), distance]
  let rotated (point : Vec dim) := (ℝ ∙ (inclusion point - pole))ᗮ.reflection.toLinearIsometry.comp inclusion
  let derivMap (point : Vec dim) := (2 / (1 + ‖point‖ ^ 2)) • (rotated point).toContinuousLinearMap
  have derivative (point : Vec dim) : HasFDerivAt chart (derivMap point) point := by
    have result := (hasFDerivAt_inversion (R := √2) (away point)).comp point inclusion.toContinuousLinearMap.hasFDerivAt
    rw [scale] at result
    exact result
  have jacobian (point : Vec dim) : (derivMap point).normDet = (2 / (1 + ‖point‖ ^ 2)) ^ dim := by
    change ((2 / (1 + ‖point‖ ^ 2)) • (rotated point).toLinearMap).normDet = _
    rw [LinearMap.normDet_smul, LinearIsometry.normDet_eq_one, mul_one, finrank_euclideanSpace_fin,
      Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have regular (point : Vec dim) : Function.Injective (derivMap point) := by
    intro first second equal
    exact (rotated point).injective ((smul_right_injective (Vec (dim + 1))
      (by positivity : (2 / (1 + ‖point‖ ^ 2)) ≠ 0)) equal)
  have injective : Function.Injective chart :=
    (inversion_involutive pole (by positivity : (√2 : ℝ) ≠ 0)).injective.comp inclusion.injective
  have areaLaw := PatchHausdorffArea.injective_area_formula_of_injective_derivative
    (s := univ) MeasurableSet.univ (fun point _ => (derivative point).hasFDerivWithinAt)
    (fun point _ => regular point) injective.injOn
  have plane_range : range inclusion = (plane : Set (Vec (dim + 1))) := by
    ext point
    constructor
    · rintro ⟨base, rfl⟩; exact (coord.symm base).property
    · intro member; exact ⟨coord ⟨point, member⟩, congrArg Subtype.val (coord.symm_apply_apply _)⟩
  have chart_range : range chart = sphere 0 1 \ {pole} := by
    rw [show chart = inversion pole (√2) ∘ inclusion from rfl, range_comp, plane_range, image_plane pole unit]
  have := MeasureTheory.Measure.nullSingletonClass_hausdorff (Vec (dim + 1)) (Nat.cast_pos.mpr positive : 0 < (dim : ℝ))
  simp only [image_univ, chart_range, measure_sdiff_null (t := {pole}) (measure_singleton pole), jacobian,
    Measure.restrict_univ, finrank_euclideanSpace_fin] at areaLaw
  have toAmbient := isometry_subtype_coe.hausdorffMeasure_image (d := (dim : ℝ)) (Or.inl (by positivity))
    (univ : Set (Sphere dim))
  rw [image_univ, Subtype.range_coe] at toAmbient
  rw [← toAmbient, areaLaw, show (μH[(dim : ℝ)] : Measure (Vec dim)) =
    PatchHausdorffArea.normalization dim • volume from Measure.isAddLeftInvariant_eq_smul _ _,
    lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal]
  congr 1
  symm
  exact integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (fun point => by positivity))
    (((continuous_const.div (continuous_const.add (continuous_norm.pow 2))
      (fun point => by change (1 + ‖point‖ ^ 2 : ℝ) ≠ 0; positivity)).pow dim).aestronglyMeasurable)

end Cartan.UnitSphereInversionArea
