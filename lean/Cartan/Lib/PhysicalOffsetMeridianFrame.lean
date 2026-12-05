import Cartan.Lib.PhysicalOffsetSectionPotential
import Cartan.Lib.RoundPatchNormalLine

noncomputable section

open Set Filter Topology Manifold Metric Matrix
open scoped ContDiff InnerProductSpace

namespace Cartan.PhysicalOffsetMeridianFrame

open PhysicalOffsetSectionPotential PhysicalTubeTransfer PhysicalChamberForms PhysicalChamberJets
  PhysicalSectionRealization PhysicalChamberOrbitSigns

def columns (points : Field (Vec 4)) (site : ℝ × ℝ) : Fin 3 → Vec 4 :=
  ![points site.1 site.2, derivAxis 0 points site.1 site.2, derivAxis 1 points site.1 site.2]

theorem cofactor_formula (points : Field (Vec 4)) (site : ℝ × ℝ) :
    compactNormal points site.1 site.2 =
      (-‖RoundPatchNormalLine.cofactor (columns points site)‖⁻¹) • RoundPatchNormalLine.cofactor (columns points site) := by
  have raw : WithLp.toLp 2 (exteriorNormal ![(points site.1 site.2).ofLp,
      (derivAxis 0 points site.1 site.2).ofLp, (derivAxis 1 points site.1 site.2).ofLp]) =
      -RoundPatchNormalLine.cofactor (columns points site) := by
    ext slot
    change (-1 : ℝ) ^ (slot.val + 3) * _ = -((-1) ^ slot.val * _)
    rw [pow_add]
    congr 1 <;> try ring
    congr 1
  rw [compactNormal, raw, direction, norm_neg, smul_neg, neg_smul]

theorem column_perpendicular (points : Field (Vec 4)) (site : ℝ × ℝ) (index : Fin 3) :
    inner ℝ (columns points site index) (compactNormal points site.1 site.2) = 0 := by
  rw [cofactor_formula, real_inner_smul_right, RoundPatchNormalLine.cofactor_perp, mul_zero]

def fullFrame (points : Field (Vec 4)) (site : ℝ × ℝ) : Fin 4 → Vec 4 :=
  Fin.cons (compactNormal points site.1 site.2) (columns points site)

theorem independent_frame {points : Field (Vec 4)} {site : ℝ × ℝ}
    (unit : ‖compactNormal points site.1 site.2‖ = 1) : LinearIndependent ℝ (fullFrame points site) := by
  let equiv := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)
  let mat : SqMat 4 := fun row => (fullFrame points site row).ofLp
  have det : mat.det ≠ 0 := by
    intro zero
    have dot := RoundPatchNormalLine.inner_cofactor (columns points site) (compactNormal points site.1 site.2)
    change _ = mat.det at dot
    have self := real_inner_self_eq_norm_sq (compactNormal points site.1 site.2)
    nth_rw 2 [cofactor_formula] at self
    rw [real_inner_smul_right, dot, zero, mul_zero, unit] at self
    norm_num at self
  have indep := (Matrix.linearIndependent_rows_of_det_ne_zero det).map' equiv.symm.toLinearMap
    (LinearMap.ker_eq_bot.mpr equiv.symm.injective)
  exact indep

theorem metric_posDef {points : Field (Vec 4)} {site : ℝ × ℝ}
    (unit : ‖compactNormal points site.1 site.2‖ = 1) (dim : ℕ) :
    (physicalGeometry dim points site.1 site.2).metric.PosDef := by
  apply Matrix.posDef_gram_of_linearIndependent
  have small := (independent_frame unit).comp (fun index : Fin 2 => index.succ.succ)
    (fun _ _ same => Fin.succ_inj.mp (Fin.succ_inj.mp same))
  convert small using 1
  congr 1
  ext index
  fin_cases index <;> rfl

theorem sample_units {dim : ℕ} [NeZero dim] {center : PhysicalCenter}
    {parametrize : Parametrization dim} {normal : AmbientField dim}
    (frame : CenterFrame dim center parametrize normal) {site : ℝ × ℝ} (member : site ∈ chamber) :
    ‖physicalPoint center site.1 site.2‖ = 1 ∧ ‖compactNormal (physicalPoint center) site.1 site.2‖ = 1 := by
  let foot := sourceFoot dim site
  have regular := section_sample frame (mem_box member)
  have unitP := mem_sphere_zero_iff_norm.mp (parametrize foot).property
  have unitN := (frame.unit (parametrize foot).val ⟨_, mem_range_self foot, rfl⟩).1
  change ‖(parametrize (sourceFoot dim site)).val‖ = 1 at unitP
  change ‖normal (parametrize (sourceFoot dim site)).val‖ = 1 at unitN
  rw [regular, meridian_eq_section, Polar.norm_sectionPoint (NeZero.pos dim)] at unitP
  rw [regular, frame.sectionNormal _ _ member _ (sectionAxis_unit dim), meridian_eq_section,
    Polar.norm_sectionPoint (NeZero.pos dim)] at unitN
  exact ⟨unitP, unitN⟩

theorem inner_jet_rule {left right : ℝ × ℝ → Vec 4} {site : ℝ × ℝ}
    (leftDiff : DifferentiableAt ℝ left site) (rightDiff : DifferentiableAt ℝ right site) {constant : ℝ}
    (flat : ∀ᶠ arg in 𝓝 site, inner ℝ (left arg) (right arg) = constant) (vel : ℝ × ℝ) :
    inner ℝ (fderiv ℝ left site vel) (right site) = -inner ℝ (left site) (fderiv ℝ right site vel) := by
  have deriv := leftDiff.hasFDerivAt.inner ℝ rightDiff.hasFDerivAt
  have zero : fderiv ℝ (fun arg => inner ℝ (left arg) (right arg)) site = 0 := by
    rw [Filter.EventuallyEq.fderiv_eq (f := fun _ => constant) flat]; simp
  have equality := congrArg (fun lin => lin vel) (deriv.fderiv.symm.trans zero)
  simp [fderivInnerCLM_apply] at equality
  linarith

theorem coordinate_decomposition {target : Type*} [NormedAddCommGroup target] [NormedSpace ℝ target]
    (deriv : ℝ × ℝ →L[ℝ] target) (vel : ℝ × ℝ) :
    deriv vel = vel.1 • deriv (axis 0) + vel.2 • deriv (axis 1) := by
  rw [← map_smul, ← map_smul, ← map_add]
  congr 1
  ext <;> simp [axis]

theorem compactNormal_derivative_pairings {dim : ℕ} [NeZero dim] {center : PhysicalCenter}
    {parametrize : Parametrization dim} {normal : AmbientField dim}
    (frame : CenterFrame dim center parametrize normal) {site : ℝ × ℝ} (member : site ∈ chamber) :
    let points := physicalPoint center
    let pos := Function.uncurry points
    let nor := Function.uncurry (compactNormal points)
    ∀ first : Fin 2, let vel := axis first
      inner ℝ (pos site) (fderiv ℝ nor site vel) = 0 ∧
      inner ℝ (nor site) (fderiv ℝ nor site vel) = 0 ∧
      ∀ second, inner ℝ (derivAxis second points site.1 site.2) (fderiv ℝ nor site vel) =
        -(physicalGeometry dim points site.1 site.2).secondForm second first := by
  let points := physicalPoint center
  let pos := Function.uncurry points
  let nor := Function.uncurry (compactNormal points)
  obtain ⟨posSmooth, norSmooth⟩ := section_jet_regularity frame member
  have posDiff : DifferentiableAt ℝ pos site := posSmooth.differentiableAt (by norm_num)
  have norDiff : DifferentiableAt ℝ nor site := norSmooth.differentiableAt (by norm_num)
  dsimp only
  intro first
  have ortho (arg : ℝ × ℝ) (index : Fin 2) : inner ℝ (derivAxis index points arg.1 arg.2) (nor arg) = 0 := by
    fin_cases index
    · exact column_perpendicular points arg 1
    · exact column_perpendicular points arg 2
  constructor
  · have both := inner_jet_rule posDiff norDiff (constant := 0)
        (Eventually.of_forall fun arg => column_perpendicular points arg 0) (axis first)
    rw [← axis_eq_fderiv posDiff, ortho] at both
    exact neg_eq_zero.mp both.symm
  constructor
  · have both := inner_jet_rule norDiff norDiff (constant := 1) (vel := axis first) (by
        filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds member] with arg harg
        rw [real_inner_self_eq_norm_sq, show ‖nor arg‖ = 1 from (sample_units frame harg).2, one_pow])
    change inner ℝ (nor site) (fderiv ℝ nor site (axis first)) = 0
    linarith only [both, real_inner_comm (nor site) (fderiv ℝ nor site (axis first))]
  · intro second
    let column := Function.uncurry (derivAxis second points)
    have regular : ContDiffAt ℝ 1 column site := by
      apply ((posSmooth.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).congr_of_eventuallyEq
      exact axis_germ posSmooth (by norm_num) second
    have both := inner_jet_rule (left := column) (regular.differentiableAt one_ne_zero) norDiff
      (constant := 0) (Eventually.of_forall fun arg => ortho arg second) (axis first)
    rw [← axis_eq_fderiv (regular.differentiableAt one_ne_zero)] at both
    change _ = -inner ℝ (derivAxis second (derivAxis first points) site.1 site.2) (nor site)
    rw [second_axis_eq posSmooth, (posSmooth.isSymmSndFDerivAt (by norm_num)).eq,
      ← second_axis_eq posSmooth]
    change inner ℝ (column site) (fderiv ℝ nor site (axis first)) =
      -inner ℝ (derivAxis first (derivAxis second points) site.1 site.2) (nor site)
    linarith only [both]

end Cartan.PhysicalOffsetMeridianFrame
