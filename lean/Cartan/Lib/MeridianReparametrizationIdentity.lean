import Cartan.Lib.PhysicalMeridianEulerEquation

noncomputable section

open Set Filter Matrix
open scoped Topology ContDiff InnerProductSpace

namespace Cartan.MeridianReparametrizationIdentity

open PlaneParametricEulerEquation PhysicalMeridianEulerEquation
open MeridianAreaBivector hiding Plane

def slot (index : Fin 2) := if index = 0 then firstIn else secondIn

theorem slot_derivative (dim : ℕ) (position : Point) (frame : Fin 2 → Point) (index : Fin 2) (vector : Point)
    (independent : LinearIndependent ℝ frame) :
    fderiv ℝ (meridianArea dim) (position, frame 0, frame 1) (slot index vector) =
      meridianArea dim (position, frame 0, frame 1) * ((Matrix.gram ℝ frame)⁻¹ *
      Matrix.of (fun row col => if row = index then inner ℝ vector (frame col) else 0)).trace := by
  have positive := (Matrix.posDef_gram_iff_linearIndependent.mpr independent).det_pos
  have nonzero : blade (frame 0) (frame 1) ≠ 0 := by
    intro zero
    have eqn := PhysicalChamberAreaBlade.minors_norm_sq frame
    rw [show PhysicalChamberAreaBlade.minors (frame 0) (frame 1) = 0 from zero, norm_zero, zero_pow (by decide : 2 ≠ 0)] at eqn
    exact positive.ne' eqn.symm
  let velocity := fun row : Fin 2 => if row = index then vector else 0
  have slots : slot index vector = (0, velocity 0, velocity 1) := by fin_cases index <;> simp [slot, velocity, firstIn, secondIn]
  have matrixEq : Matrix.of (fun row col => inner ℝ (velocity row) (frame col)) =
      Matrix.of (fun row col => if row = index then inner ℝ vector (frame col) else 0) := by
    ext row col; by_cases h : row = index <;> simp [velocity, h]
  rw [slots, area_derivative dim nonzero]
  change _ + orbitWeight dim position * (_ / _) = _
  rw [PhysicalMeridianVariationTrace.blade_rate frame velocity positive, matrixEq]
  simp [meridianArea, mul_assoc]

theorem coefficient_tangent (dim : ℕ) (field : Plane → Point) (site : Plane) (row col : Fin 2)
    (independent : LinearIndependent ℝ (fun index => tangent field index site)) :
    coefficient (meridianArea dim) field (slot row) site (tangent field col site) =
      if row = col then meridianArea dim (jet field site) else 0 := by
  let frame := fun index => tangent field index site
  let gram := Matrix.gram ℝ frame
  change fderiv ℝ (meridianArea dim) (field site, frame 0, frame 1) _ = _
  refine (slot_derivative dim (field site) frame row (frame col) independent).trans ?_
  have identity : Matrix.of (fun first last => if first = row then inner ℝ (frame col) (frame last) else 0) =
      Matrix.single row col 1 * gram := by
    ext first last; by_cases equal : first = row
    · subst first; simp [Matrix.single_mul_apply_same, gram, Matrix.gram_apply]
    · simp [equal]
  have unit : IsUnit gram.det := isUnit_iff_ne_zero.mpr (Matrix.det_gram_ne_zero_iff_linearIndependent.mpr independent)
  rw [identity, ← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_nonsing_inv_cancel_left _ _ unit]
  by_cases equal : row = col
  · subst col; simp [jet, frame]
  · simp [equal]

theorem coefficient_perp (dim : ℕ) (field : Plane → Point) (site : Plane) (row : Fin 2) (vector : Point)
    (independent : LinearIndependent ℝ (fun index => tangent field index site))
    (perp : ∀ index, inner ℝ vector (tangent field index site) = 0) :
    coefficient (meridianArea dim) field (slot row) site vector = 0 := by
  change fderiv ℝ (meridianArea dim) (field site, tangent field 0 site, tangent field 1 site) _ = _
  refine (slot_derivative dim (field site) (fun index => tangent field index site) row vector independent).trans ?_
  have zero : Matrix.of (fun first last : Fin 2 => if first = row then inner ℝ vector (tangent field last site) else 0) = 0 := by
    ext; simp [perp]
  rw [zero, Matrix.mul_zero, Matrix.trace_zero, mul_zero]

private theorem tangent_derivative {field : Plane → Point} {site : Plane} (regular : ContDiffAt ℝ 2 field site) (index : Fin 2) :
    fderiv ℝ (jet field) site (axis index) = jet (tangent field index) site := by
  let _ : ContinuousSMul ℝ Jet := ⟨(continuous_fst.smul (continuous_fst.comp continuous_snd)).prodMk
    ((continuous_fst.smul (continuous_fst.comp (continuous_snd.comp continuous_snd))).prodMk
      (continuous_fst.smul (continuous_snd.comp (continuous_snd.comp continuous_snd))))⟩
  have differential := (regular.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have coordinate (col : Fin 2) := (ContinuousLinearMap.apply ℝ Point (axis col)).hasFDerivAt.comp site differential.hasFDerivAt
  have reg (col : Fin 2) : HasFDerivAt (tangent field col) _ site := coordinate col
  have jetDeriv := (regular.differentiableAt (by decide)).hasFDerivAt.prodMk ((reg 0).prodMk (reg 1))
  change fderiv ℝ (fun loc => (field loc, tangent field 0 loc, tangent field 1 loc)) site (axis index) = _
  have isDer : HasFDerivAt (jet field) ((fderiv ℝ field site).prod
      ((((ContinuousLinearMap.apply ℝ Point) (axis 0)).comp (fderiv ℝ (fderiv ℝ field) site)).prod
       (((ContinuousLinearMap.apply ℝ Point) (axis 1)).comp (fderiv ℝ (fderiv ℝ field) site)))) site := jetDeriv
  have full := isDer.fderiv
  have core := congrArg (fun linear : Plane →L[ℝ] Jet => linear (axis index)) full
  refine core.trans (Prod.ext rfl (Prod.ext ?_ ?_))
  · change fderiv ℝ (fderiv ℝ field) site (axis index) (axis 0) = fderiv ℝ (tangent field index) site (axis 0)
    rw [(reg index).fderiv]; exact (regular.isSymmSndFDerivAt (by simp)).eq ..
  · change fderiv ℝ (fderiv ℝ field) site (axis index) (axis 1) = fderiv ℝ (tangent field index) site (axis 1)
    rw [(reg index).fderiv]; exact (regular.isSymmSndFDerivAt (by simp)).eq ..

theorem residual_tangent {field : Plane → Point} {site : Plane} (dim : ℕ) (index : Fin 2)
    (regular : ContDiffAt ℝ 2 field site) (independent : ∀ᶠ loc in 𝓝 site, LinearIndependent ℝ (fun col => tangent field col loc)) :
    residual (meridianArea dim) field site (tangent field index site) = 0 := by
  have nonzero : blade (tangent field 0 site) (tangent field 1 site) ≠ 0 := PhysicalChamberAreaBlade.minors_ne_zero _
    ((PhysicalChamberAreaBlade.det_ne_zero_iff _).mp (Matrix.det_gram_ne_zero_iff_linearIndependent.mpr independent.self_of_nhds))
  have areaReg := (area_regular (data := jet field site) dim nonzero).of_le (by simp : (2 : ℕ∞ω) ≤ ∞)
  have diff := (jet_regular regular).differentiableAt one_ne_zero
  have deriv (coord) : tangent ((meridianArea dim) ∘ jet field) coord site = fderiv ℝ (meridianArea dim) (jet field site) (jet (tangent field coord) site) := by
    rw [tangent, fderiv_comp _ (areaReg.differentiableAt (by decide)) diff, ContinuousLinearMap.comp_apply, tangent_derivative regular]
  have equation := rate_divergence (density := meridianArea dim) (speed := tangent field index) regular areaReg
    (((regular.fderiv_right (m := 1) (by decide)).clm_apply contDiffAt_const).differentiableAt one_ne_zero)
  have flux (col : Fin 2) : (fun loc => coefficient (meridianArea dim) field (slot col) loc (tangent field index loc)) =ᶠ[𝓝 site]
      if col = index then (meridianArea dim) ∘ jet field else (0 : Plane → ℝ) := by
    filter_upwards [independent] with loc li
    rw [coefficient_tangent dim field loc col index li]; split <;> rfl
  have first := (flux 0).fderiv_eq (𝕜 := ℝ)
  have second := (flux 1).fderiv_eq (𝕜 := ℝ)
  simp only [slot, one_ne_zero, ↓reduceIte] at first second
  dsimp only [tangent] at equation
  dsimp only [tangent] at first second
  rw [first, second, ← deriv] at equation
  rcases (show index = 0 ∨ index = 1 by omega) with rfl | rfl <;>
    simp [tangent] at equation ⊢ <;> linarith only [equation]

end Cartan.MeridianReparametrizationIdentity
