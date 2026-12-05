import Cartan.Lib.PhysicalChamberJets
import Cartan.Lib.PhysicalChamberOrbitSigns
import Cartan.Lib.PhysicalDistanceMassForms
import Cartan.Lib.AngularTubeRayFrame
import Cartan.Lib.RoundPatchNormalLine

noncomputable section

open Set Filter Topology Manifold Metric
open scoped ContDiff Manifold InnerProductSpace

namespace Cartan.PhysicalSectionRayDifferential

open PhysicalChamberForms PhysicalChamberJets PhysicalSectionRealization PhysicalChamberOrbitSigns
open PhysicalDistanceHomotopy

theorem compact_perp (points : Field (Vec 4)) (beta label : ℝ) :
    ⟪points beta label, compactNormal points beta label⟫_ℝ = 0 ∧
    ∀ index, ⟪derivAxis index points beta label, compactNormal points beta label⟫_ℝ = 0 := by
  let rows : Fin 3 → Vec 4 := ![points beta label, derivAxis 0 points beta label, derivAxis 1 points beta label]
  have neg_cross : WithLp.toLp 2 (exteriorNormal ![(points beta label).ofLp,
      (derivAxis 0 points beta label).ofLp, (derivAxis 1 points beta label).ofLp]) =
      -RoundPatchNormalLine.cofactor rows := by
    apply PiLp.ext
    intro index
    change (-1 : ℝ) ^ (index.val + 3) * _ = -((-1) ^ index.val * _)
    have rows_eq : (fun row : Fin 3 => (rows row).ofLp) = ![(points beta label).ofLp,
        (derivAxis 0 points beta label).ofLp, (derivAxis 1 points beta label).ofLp] := by
      funext row
      fin_cases row <;> rfl
    simp only [pow_add]
    change _ * _ * (Matrix.of fun row col => _).det = -(_ * (Matrix.of fun row col => (rows row).ofLp (index.succAbove col)).det)
    conv_rhs => rw [show (fun row col : Fin 3 => (rows row).ofLp (index.succAbove col)) =
      (fun row col : Fin 3 => (![(points beta label).ofLp, (derivAxis 0 points beta label).ofLp,
        (derivAxis 1 points beta label).ofLp] row) (index.succAbove col)) by
          exact congrArg (fun family : Fin 3 → Fin 4 → ℝ => fun row col => family row (index.succAbove col)) rows_eq]
    ring
  have ortho (row : Fin 3) : ⟪rows row, compactNormal points beta label⟫_ℝ = 0 := by
    rw [compactNormal, neg_cross, direction, real_inner_smul_right, inner_neg_right,
      RoundPatchNormalLine.cofactor_perp, neg_zero, mul_zero]
  refine ⟨ortho 0, ?_⟩
  intro index
  fin_cases index
  · exact ortho 1
  · exact ortho 2

variable {dim : ℕ} [NeZero dim] {center : PhysicalCenter} {normal : Vec (dim + 6) → Vec (dim + 6)}

theorem section_data (tube : PhysicalSignedTube.SignedTube dim center normal) {site : ℝ × ℝ}
    (member : site ∈ chamber) :
    ContDiffAt ℝ 3 (Function.uncurry (compactNormal (physicalPoint center))) site ∧
    ‖physicalPoint center site.1 site.2‖ = 1 ∧ ‖compactNormal (physicalPoint center) site.1 site.2‖ = 1 := by
  obtain ⟨parametrize, _, image_eq, realizes, smooth, _⟩ := tube.parametrization
  have foot_eq (pair : ℝ × ℝ) (inside : pair ∈ chamber) : (parametrize (sourceFoot dim pair)).val =
      Polar.sectionPoint dim (physicalPoint center pair.1 pair.2) := by
    rw [realizes pair.1 (mem_box inside).1 pair.2 (mem_box inside).2 1 (sectionAxis dim)
      (sectionAxis_unit dim) (sourceFoot dim pair) rfl, action_identity, meridian_eq_section]
  have normal_eq (pair : ℝ × ℝ) (inside : pair ∈ chamber) : normal (parametrize (sourceFoot dim pair)).val =
      Polar.sectionPoint dim (compactNormal (physicalPoint center) pair.1 pair.2) := by
    rw [foot_eq pair inside, ← meridian_eq_section, tube.sectionNormal _ _ inside _ (sectionAxis_unit dim), meridian_eq_section]
  have ext_smooth : ContDiff ℝ 3 (fun pair => readSection dim (normal (parametrize (sourceFoot dim pair)).val)) :=
    contMDiff_iff_contDiff.mp <| ((readSection_smooth dim).of_le (by norm_num)).contMDiff.comp
      (smooth.comp ((sourceFoot_smooth dim).of_le (by norm_num)))
  have in_image : (parametrize (sourceFoot dim site)).val ∈ Round.inSpace (PhysicalSignedTube.surface dim center) :=
    ⟨_, image_eq ▸ mem_range_self _, rfl⟩
  have dim_pos : 1 ≤ dim := Nat.pos_of_ne_zero (NeZero.ne dim)
  refine ⟨ext_smooth.contDiffAt.congr_of_eventuallyEq ?_, ?_, ?_⟩
  · filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds member] with pair inside
    simp [Function.uncurry, normal_eq pair inside, read_sectionPoint]
  · rw [← Polar.norm_sectionPoint dim_pos, ← foot_eq site member]
    exact mem_sphere_zero_iff_norm.mp (parametrize (sourceFoot dim site)).property
  · rw [← Polar.norm_sectionPoint dim_pos, ← normal_eq site member]
    exact (tube.unit _ in_image).1

structure RayFrame (point normalVec : Vec 4) (velocity normalRate : Fin 2 → Vec 4) (form : SqMat 2) : Prop where
  point_unit : ‖point‖ = 1
  normal_unit : ‖normalVec‖ = 1
  perpendicular : ⟪point, normalVec⟫_ℝ = 0
  vel_point : ∀ index, ⟪velocity index, point⟫_ℝ = 0
  vel_normal : ∀ index, ⟪velocity index, normalVec⟫_ℝ = 0
  rate_point : ∀ index, ⟪normalRate index, point⟫_ℝ = 0
  rate_normal : ∀ index, ⟪normalRate index, normalVec⟫_ℝ = 0
  rate_velocity : ∀ first second, ⟪normalRate first, velocity second⟫_ℝ = -form first second

private theorem inner_axis {left right : Field (Vec 4)} {site : ℝ × ℝ} {value : ℝ}
    (left_diff : DifferentiableAt ℝ (Function.uncurry left) site)
    (right_diff : DifferentiableAt ℝ (Function.uncurry right) site)
    (constant : (fun pair : ℝ × ℝ => ⟪left pair.1 pair.2, right pair.1 pair.2⟫_ℝ) =ᶠ[𝓝 site] fun _ => value)
    (index : Fin 2) : ⟪left site.1 site.2, derivAxis index right site.1 site.2⟫_ℝ +
      ⟪derivAxis index left site.1 site.2, right site.1 site.2⟫_ℝ = 0 := by
  rw [axis_eq_fderiv left_diff, axis_eq_fderiv right_diff]
  exact AngularCylinder.AngularTube.derivative_inner_const left_diff right_diff constant (axis index)

theorem rayFrame_at (tube : PhysicalSignedTube.SignedTube dim center normal) {site : ℝ × ℝ}
    (member : site ∈ chamber) :
    let points := physicalPoint center
    let normals := compactNormal points
    RayFrame (points site.1 site.2) (normals site.1 site.2)
      (fun index => derivAxis index points site.1 site.2) (fun index => derivAxis index normals site.1 site.2)
      (geometry dim center site.1 site.2).secondForm := by
  let points := physicalPoint center
  let normals := compactNormal points
  have smooth := section_contDiffAt tube member
  obtain ⟨normal_smooth, point_unit, normal_unit⟩ := section_data tube member
  have point_diff := smooth.differentiableAt (by decide)
  have normal_diff := normal_smooth.differentiableAt (by decide)
  have perp := compact_perp points site.1 site.2
  have near := (isOpen_Ioo.prod isOpen_Ioo).mem_nhds member
  have unit_perp (field : Field (Vec 4)) (reg : DifferentiableAt ℝ (Function.uncurry field) site)
      (unit : ∀ pair ∈ chamber, ‖field pair.1 pair.2‖ = 1) (index : Fin 2) :
      ⟪derivAxis index field site.1 site.2, field site.1 site.2⟫_ℝ = 0 := by
    have constant : (fun pair : ℝ × ℝ => ⟪field pair.1 pair.2, field pair.1 pair.2⟫_ℝ) =ᶠ[𝓝 site] fun _ => 1 := by
      filter_upwards [near] with pair inside
      simp [unit pair inside]
    have eqn := inner_axis reg reg constant index
    rw [real_inner_comm (field site.1 site.2)] at eqn
    rw [real_inner_comm]
    linarith
  refine ⟨point_unit, normal_unit, perp.1, unit_perp points point_diff (fun pair inside => (section_data tube inside).2.1),
    perp.2, ?_, unit_perp normals normal_diff (fun pair inside => (section_data tube inside).2.2), ?_⟩
  · intro index
    have eqn := inner_axis point_diff normal_diff (Filter.Eventually.of_forall (fun pair => (compact_perp points pair.1 pair.2).1)) index
    rw [real_inner_comm, perp.2 index, add_zero] at eqn
    exact eqn
  · intro first second
    have vel_diff : DifferentiableAt ℝ (Function.uncurry (derivAxis second points)) site := by
      apply DifferentiableAt.congr_of_eventuallyEq _ (axis_germ smooth (by decide) second)
      exact ((smooth.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by decide)
    have eqn := inner_axis vel_diff normal_diff (Filter.Eventually.of_forall (fun pair => (compact_perp points pair.1 pair.2).2 second)) first
    rw [real_inner_comm]
    exact eq_neg_of_add_eq_zero_left eqn

theorem displaced_rate (tube : PhysicalSignedTube.SignedTube dim center normal) {site : ℝ × ℝ}
    (member : site ∈ chamber) (height : PhysicalDistanceMassForms.SignedHeight dim center) (index : Fin 2) :
    let points := physicalPoint center
    let normals := compactNormal points
    let scalar := sectionHeight dim center height.val
    let offset := scalar site.1 site.2
    derivAxis index (displacedSection dim center height.val) site.1 site.2 =
      Real.cos offset • derivAxis index points site.1 site.2 + Real.sin offset • derivAxis index normals site.1 site.2 +
      derivAxis index scalar site.1 site.2 • Round.normalDirection (points site.1 site.2) (normals site.1 site.2) offset := by
  let points := physicalPoint center
  let normals := compactNormal points
  let scalar := sectionHeight dim center height.val
  have pos_diff := (section_contDiffAt tube member).differentiableAt (by decide)
  have nor_diff := (section_data tube member).1.differentiableAt (by decide)
  have scalar_diff : DifferentiableAt ℝ (Function.uncurry scalar) site :=
    (height.property.regular.differentiable (by decide) _).comp site
      (((Polar.contDiff_sectionPoint dim).differentiable (by decide) _).comp site pos_diff)
  have derivative := ((scalar_diff.hasFDerivAt.cos.smul pos_diff.hasFDerivAt).add
    (scalar_diff.hasFDerivAt.sin.smul nor_diff.hasFDerivAt))
  change derivAxis index (displacedSection dim center height.val) site.1 site.2 = _
  have actual : HasFDerivAt (Function.uncurry (displacedSection dim center height.val)) _ site := derivative
  rw [axis_eq_fderiv (field := displacedSection dim center height.val) actual.differentiableAt, actual.fderiv,
    axis_eq_fderiv pos_diff, axis_eq_fderiv nor_diff, axis_eq_fderiv scalar_diff]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, Round.normalDirection,
    smul_add, smul_smul, smul_eq_mul]
  simp only [Function.uncurry, mul_comm]
  abel

end Cartan.PhysicalSectionRayDifferential
