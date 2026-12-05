import Cartan.Lib.FoldedPhysicalTraceFrame
import Cartan.Lib.FoldedSectionWallReflection

noncomputable section

open Function
open scoped InnerProductSpace

namespace Cartan.FoldedTraceMotion

open Folded FoldedMeridianCofactor FoldedSignedAxialSlice FoldedPhysicalTraceFrame

inductive Mirror where
  | axial | wall | seam
  deriving DecidableEq

def Mirror.apply : Mirror → Vec 4 → Vec 4
  | .axial, point => flipAxis point
  | .wall, point => !₂[(point 0 + √3 * point 1) / 2, (√3 * point 0 - point 1) / 2, point 2, point 3]
  | .seam, point => FoldedLabelReflection.mirror point

def Mirror.linear (motion : Mirror) : Vec 4 →L[ℝ] Vec 4 := LinearMap.toContinuousLinearMap
  { toFun := motion.apply
    map_add' := fun left right => by cases motion <;> ext i <;> fin_cases i <;> simp [Mirror.apply, flipAxis, FoldedLabelReflection.mirror] <;> ring
    map_smul' := fun scalar point => by cases motion <;> ext i <;> fin_cases i <;> simp [Mirror.apply, flipAxis, FoldedLabelReflection.mirror] <;> ring }

theorem Mirror.invol (motion : Mirror) (point : Vec 4) : motion.linear (motion.linear point) = point := by
  change motion.apply (motion.apply point) = point
  cases motion <;> ext i <;> fin_cases i <;> simp [Mirror.apply, flipAxis, FoldedLabelReflection.mirror] <;> ring_nf <;> norm_num <;> ring

theorem Mirror.inner (motion : Mirror) (left right : Vec 4) : ⟪motion.linear left, motion.linear right⟫_ℝ = ⟪left, right⟫_ℝ := by
  change ⟪motion.apply left, motion.apply right⟫_ℝ = _
  cases motion <;> simp [FoldedSlice.inner4, Mirror.apply, flipAxis, FoldedLabelReflection.mirror] <;> ring_nf <;> norm_num <;> ring

theorem Mirror.norm (motion : Mirror) (point : Vec 4) : ‖motion.linear point‖ = ‖point‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simpa only [real_inner_self_eq_norm_sq] using motion.inner point point

theorem Mirror.map_direction (motion : Mirror) (point : Vec 4) : direction (motion.linear point) = motion.linear (direction point) := by
  simp [Cartan.direction, motion.norm]

def Mirror.sign : Mirror → ℝ | .seam => -1 | _ => 1

def Mirror.swapAxis : Mirror → Bool | .axial => true | _ => false

def Mirror.labelOrigin : Mirror → ℝ | .wall => 2 * (Real.pi / 6) | _ => 0

def Mirror.beta (motion : Mirror) (value : ℝ) := if motion.swapAxis then Real.pi - value else value

def Mirror.label (motion : Mirror) (value : ℝ) := if motion.swapAxis then value else motion.labelOrigin - value

def Mirror.rate (motion : Mirror) (index : Fin 2) : ℝ :=
  if index = 0 then (if motion.swapAxis then -1 else 1) else (if motion.swapAxis then 1 else -1)

theorem Mirror.wall_eq (point : Vec 4) : FoldedSectionWallReflection.mirrorSection (Real.pi / 6) point = Mirror.wall.linear point := by
  change _ = Mirror.wall.apply point
  ext i
  fin_cases i <;> simp [FoldedSectionWallReflection.mirrorSection, Mirror.apply, show 2 * (Real.pi / 6) = Real.pi / 3 by ring,
    Real.cos_pi_div_three, Real.sin_pi_div_three] <;> ring

theorem Mirror.physical (motion : Mirror) (data : MovingData) (rows : BandRows) (param beta label : ℝ) :
    FoldedPhysicalTraceFrame.physical data rows param (motion.beta beta) (motion.label label) = motion.linear (FoldedPhysicalTraceFrame.physical data rows param beta label) := by
  have raw (point : Vec 4) : (!₂[motion.linear point 0, motion.linear point 1, motion.linear point 2 / √param, motion.linear point 3] : Vec 4) =
      motion.linear !₂[point 0, point 1, point 2 / √param, point 3] := by
    cases motion <;> ext i <;> fin_cases i <;> simp [Mirror.linear, Mirror.apply, flipAxis, FoldedLabelReflection.mirror, neg_div]
  have eq : roundSection data rows (motion.beta beta) (motion.label label) = motion.linear (roundSection data rows beta label) := by
    cases motion with
    | axial => exact roundSection_flipAxis _ _ _ _
    | seam => change roundSection data rows beta (0 - label) = FoldedLabelReflection.mirror _
              rw [zero_sub, FoldedLabelReflection.round_neg]
    | wall => exact (FoldedSectionWallReflection.round_reflect data rows (wall := Real.pi / 6)
        (by rw [show 3 * (Real.pi / 6) = Real.pi / 2 by ring, Real.cos_pi_div_two]) beta label).trans (Mirror.wall_eq _)
  simp only [FoldedPhysicalTraceFrame.physical, dilatedSection, eq, raw, motion.map_direction]

theorem Mirror.map_deriv (motion : Mirror) (curve : ℝ → Vec 4) (value : ℝ) :
    deriv (fun arg => motion.linear (curve arg)) value = motion.linear (deriv curve value) := by
  by_cases diff : DifferentiableAt ℝ curve value
  · exact (motion.linear.hasFDerivAt.comp_hasDerivAt value diff.hasDerivAt).deriv
  · have other : ¬DifferentiableAt ℝ (fun arg => motion.linear (curve arg)) value := by
      intro good
      exact diff (by simpa only [Function.comp_def, motion.invol] using motion.linear.differentiableAt.comp value good)
    rw [deriv_zero_of_not_differentiableAt other, deriv_zero_of_not_differentiableAt diff, map_zero]

def Transforms (motion : Mirror) (weight : ℝ) (field : Field (Vec 4)) :=
  ∀ beta label, field (motion.beta beta) (motion.label label) = weight • motion.linear (field beta label)

theorem Mirror.partial (motion : Mirror) {weight : ℝ} {field : Field (Vec 4)} (eq : Transforms motion weight field) (i : Fin 2) :
    Transforms motion (motion.rate i * weight) (derivAxis i field) := by
  intro beta label
  have first := congrArg (fun curve : ℝ → Vec 4 => deriv curve beta) (funext fun arg => eq arg label)
  have second := congrArg (fun curve : ℝ → Vec 4 => deriv curve label) (funext fun arg => eq beta arg)
  simp only [deriv_fun_const_smul_field, motion.map_deriv] at first second
  have shift (origin fixed : ℝ) : deriv (fun arg => field (origin - arg) fixed) beta =
      -deriv (fun arg => field arg fixed) (origin - beta) := deriv_comp_const_sub (f := fun arg => field arg fixed) origin beta
  cases flag : motion.swapAxis <;> by_cases zero : i = 0 <;>
    simp only [Mirror.beta, Mirror.label, Mirror.rate, flag, Bool.false_eq_true, derivAxis,
      zero, ↓reduceIte, shift, deriv_comp_const_sub, neg_one_mul, one_mul, neg_smul] at first second ⊢ <;>
    first | exact first | exact second | exact (neg_eq_iff_eq_neg.mp first) | exact (neg_eq_iff_eq_neg.mp second)

set_option maxHeartbeats 1400000 in
theorem Mirror.area (motion : Mirror) (point first second : Vec 4) :
    areaNormal (motion.linear point) (motion.rate 0 • motion.linear first) (motion.rate 1 • motion.linear second) =
      motion.sign • motion.linear (areaNormal point first second) := by
  change areaNormal (motion.apply point) (motion.rate 0 • motion.apply first) (motion.rate 1 • motion.apply second) =
    motion.sign • motion.apply (areaNormal point first second)
  cases motion <;> ext index <;> fin_cases index <;>
    simp [area_entries, Mirror.apply, Mirror.sign, Mirror.rate, Mirror.swapAxis, flipAxis, FoldedLabelReflection.mirror] <;>
    ring_nf <;> norm_num <;> ring

theorem Mirror.normal (motion : Mirror) {field : Field (Vec 4)} (eq : Transforms motion 1 field) :
    Transforms motion motion.sign (compactNormal field) := by
  intro beta label
  change direction (areaNormal _ _ _) = _
  rw [eq, motion.partial eq 0, motion.partial eq 1, one_smul, mul_one, mul_one, motion.area]
  have sign_dir (point : Vec 4) : direction (motion.sign • point) = motion.sign • direction point := by
    cases motion <;> simp [Mirror.sign, Cartan.direction]
  rw [sign_dir, motion.map_direction]
  rfl

theorem Mirror.physical_normal (motion : Mirror) (data : MovingData) (rows : BandRows) (param : ℝ) :
    Transforms motion motion.sign (compactNormal (FoldedPhysicalTraceFrame.physical data rows param)) :=
  motion.normal (fun beta label => (motion.physical data rows param beta label).trans (one_smul ℝ _).symm)

end Cartan.FoldedTraceMotion
