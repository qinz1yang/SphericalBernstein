import Cartan.Lib.PhysicalDistanceMassForms
import Cartan.Lib.PhysicalChamberJets
import Cartan.Lib.PhysicalChamberOrbitSigns

noncomputable section

open Set Filter Topology Manifold Metric Matrix
open scoped ContDiff InnerProductSpace Manifold

namespace Cartan.PhysicalAreaChamberJets

open PhysicalDistanceMassForms PhysicalDistanceHomotopy PhysicalChamberForms
open PhysicalSectionRealization PhysicalChamberJets PhysicalChamberOrbitSigns

variable {dim : ℕ} [NeZero dim] {center : PhysicalCenter}
  {normal : Vec (dim + 6) → Vec (dim + 6)}

abbrev Point := ↥chamber

def pos (center : PhysicalCenter) (point : Point) := physicalPoint center point.1.1 point.1.2

def scalar (height : SignedHeight dim center) (point : Point) :=
  sectionHeight dim center height.val point.1.1 point.1.2

theorem section_member (tube : PhysicalSignedTube.SignedTube dim center normal) (point : Point) :
    Polar.sectionPoint dim (pos center point) ∈ Round.inSpace (PhysicalSignedTube.surface dim center) := by
  obtain ⟨parametrize, _, image, realizes, _⟩ := tube.parametrization
  have foot := realizes point.1.1 (mem_box point.2).1 point.1.2 (mem_box point.2).2 1
    (sectionAxis dim) (sectionAxis_unit dim) (sourceFoot dim point) rfl
  rw [action_identity, meridian_eq_section] at foot
  refine ⟨parametrize (sourceFoot dim point), ?_, foot⟩
  rw [← image]
  exact mem_range_self _

theorem scalar_short (tube : PhysicalSignedTube.SignedTube dim center normal)
    {height : SignedHeight dim center} (gate : Gate dim center height.val (1 / 2000)) (point : Point) :
    |scalar height point| ≤ 1 / 320000 := by
  have bound := gate.1 _ (section_member tube point)
  change 160 * |scalar height point| ≤ _ at bound
  linarith

theorem scalar_regular (tube : PhysicalSignedTube.SignedTube dim center normal)
    (height : SignedHeight dim center) (point : Point) :
    ContDiffAt ℝ 2 (Function.uncurry (sectionHeight dim center height.val)) point.val :=
  (height.property.regular.comp ((Polar.contDiff_sectionPoint dim).of_le (by norm_num))).contDiffAt.comp _
    ((section_contDiffAt tube point.2).of_le (by norm_num))

theorem scalar_continuous (tube : PhysicalSignedTube.SignedTube dim center normal)
    (height : SignedHeight dim center) : Continuous (scalar height) :=
  continuous_iff_continuousAt.mpr fun point =>
    (scalar_regular tube height point).continuousAt.comp continuous_subtype_val.continuousAt

def jetMap (tube : PhysicalSignedTube.SignedTube dim center normal) (model : FiberModel dim)
    (point : Point) : SignedHeight dim center →ₗ[ℝ] Jet (dim + 4) where
  toFun height := model.jet center height.val point.1.1 point.1.2
  map_add' left right := by
    apply Prod.ext
    · rfl
    · change model.liftSlope _ _ _ = _ + _
      simp only [FiberModel.jet, ← map_add]
      congr 1
      funext index
      have hl := (scalar_regular tube left point).differentiableAt (by norm_num)
      have hr := (scalar_regular tube right point).differentiableAt (by norm_num)
      simp only [sectionJet, Pi.add_apply, axis_eq_fderiv hl index, axis_eq_fderiv hr index,
        axis_eq_fderiv ((scalar_regular tube (left + right) point).differentiableAt (by norm_num)) index]
      exact DFunLike.congr_fun (fderiv_add hl hr) _
  map_smul' scale height := by
    apply Prod.ext
    · rfl
    · change model.liftSlope _ _ _ = scale • _
      simp only [FiberModel.jet, ← map_smul]
      congr 1
      funext index
      have hh := (scalar_regular tube height point).differentiableAt (by norm_num)
      simp only [sectionJet, Pi.smul_apply, axis_eq_fderiv hh index,
        axis_eq_fderiv ((scalar_regular tube (scale • height) point).differentiableAt (by norm_num)) index]
      exact DFunLike.congr_fun (fderiv_const_smul hh scale) _

theorem pullback_covector_bound {ambient : Type*} [NormedAddCommGroup ambient]
    [InnerProductSpace ℝ ambient] (frame : Fin 2 → ambient) (cov : ambient →L[ℝ] ℝ) :
    quadratic (Matrix.of fun row col => inner ℝ (frame row) (frame col))⁻¹ (fun row => cov (frame row))
      ≤ ‖cov‖ ^ 2 := by
  let gram : SqMat 2 := Matrix.of fun row col => inner ℝ (frame row) (frame col)
  let coord : Coords 2 := fun row => cov (frame row)
  change quadratic gram⁻¹ coord ≤ _
  by_cases invertible : IsUnit gram.det
  · let weights := gram⁻¹ *ᵥ coord
    let vec := ∑ index, weights index • frame index
    have cancel : gram *ᵥ weights = coord := by
      rw [show weights = gram⁻¹ *ᵥ coord from rfl, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ invertible, Matrix.one_mulVec]
    have pairing (row : Fin 2) : inner ℝ (frame row) vec = coord row := by
      rw [← congrFun cancel row]
      simp only [vec, inner_sum, real_inner_smul_right, Matrix.mulVec, dotProduct, gram, Matrix.of_apply, mul_comm]
    have square : ‖vec‖ ^ 2 = quadratic gram⁻¹ coord := by
      rw [← real_inner_self_eq_norm_sq, show inner ℝ vec vec = ∑ index, weights index * inner ℝ (frame index) vec by
        conv_lhs => lhs; change ∑ index, weights index • frame index
        rw [sum_inner]; simp only [real_inner_smul_left]]
      simp only [pairing, quadratic, dotProduct, weights, mul_comm]
    have eval : cov vec = quadratic gram⁻¹ coord := by
      simp [vec, weights, coord, quadratic, dotProduct, mul_comm]
    have op := cov.le_opNorm vec
    rw [Real.norm_eq_abs, eval, ← square, abs_of_nonneg (sq_nonneg _)] at op
    nlinarith [norm_nonneg vec, norm_nonneg cov, sq_nonneg (‖vec‖ - ‖cov‖)]
  · rw [Matrix.nonsing_inv_apply_not_isUnit _ invertible]
    simp [quadratic]

theorem jet_bounded (tube : PhysicalSignedTube.SignedTube dim center normal) {model : FiberModel dim}
    (agrees : ModelAgrees model center) (height : SignedHeight dim center) :
    ∃ bound : ℝ, ∀ point : Point, ‖jetMap tube model point height‖ ≤ bound := by
  let field := height.val ∘ Polar.sectionPoint dim
  have smooth : ContDiff ℝ 2 field := height.property.regular.comp ((Polar.contDiff_sectionPoint dim).of_le (by norm_num))
  have compact := isCompact_sphere (0 : Vec 4) 1
  obtain ⟨valBound, hval⟩ := compact.exists_bound_of_continuousOn (f := field) smooth.continuous.continuousOn
  obtain ⟨gradBound, hgrad⟩ := compact.exists_bound_of_continuousOn (f := fderiv ℝ field)
    (smooth.continuous_fderiv (by norm_num)).continuousOn
  refine ⟨max valBound gradBound, fun point => ?_⟩
  have onSphere : pos center point ∈ sphere (0 : Vec 4) 1 := by
    obtain ⟨source, _, equal⟩ := section_member tube point
    have nrm := mem_sphere_zero_iff_norm.mp source.property
    rwa [equal, Polar.norm_sectionPoint (Nat.one_le_iff_ne_zero.mpr (NeZero.ne dim)), ← mem_sphere_zero_iff_norm] at nrm
  let sectionFn := Function.uncurry (physicalPoint center)
  let velocity := fun index => derivAxis index (physicalPoint center) point.1.1 point.1.2
  let cov := fderiv ℝ field (pos center point)
  have diff := (section_contDiffAt tube point.property).differentiableAt (by norm_num)
  have composite := (smooth.differentiable (by norm_num) (pos center point)).hasFDerivAt.comp point.val diff.hasFDerivAt
  have jetEq : sectionJet dim center height.val point.1.1 point.1.2 = (fun index => cov (velocity index)) := by
    funext index
    rw [sectionJet, axis_eq_fderiv ((scalar_regular tube height point).differentiableAt (by norm_num))]
    change fderiv ℝ (field ∘ sectionFn) point.val _ = _
    rw [composite.fderiv]
    exact congrArg cov (axis_eq_fderiv diff index).symm
  have slope := (agrees _ _ point.2).2.2.1 (sectionJet dim center height.val point.1.1 point.1.2)
  rw [jetEq] at slope
  have cmp := pullback_covector_bound velocity cov
  have leSlope : ‖model.liftSlope point.1.1 point.1.2 (sectionJet dim center height.val point.1.1 point.1.2)‖ ≤ ‖cov‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [jetEq, slope]
    exact cmp
  exact max_le_max (hval _ onSphere) (leSlope.trans (hgrad _ onSphere))

end Cartan.PhysicalAreaChamberJets
