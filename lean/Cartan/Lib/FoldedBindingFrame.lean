import Cartan.Lib.FoldedBindingTurn
import Cartan.Lib.MovingFoldedFrameSmooth

noncomputable section

open scoped ContDiff

namespace Cartan.FoldedBindingFrame

open FoldedBindingTurn FoldedSlice

def meridian (beta label : ℝ) (coeff : Vec 4) :=
  let radius := Real.sin beta
  rotateSection label !₂[radius * coeff 0 + radius^2 * Real.sin (3*label) * coeff 1,
    radius^2 * Real.cos (3*label) * coeff 1, Real.cos beta * coeff 2, coeff 3]

def normSq (pos : ℝ × ℝ) (coeff : Vec 4) :=
  pos.1 * coeff 0 ^ 2 + 2 * pos.2 * coeff 0 * coeff 1 + pos.1^2 * coeff 1 ^ 2 +
    (1-pos.1) * coeff 2 ^ 2 + coeff 3 ^ 2

def unit (pos : ℝ × ℝ) (coeff : Vec 4) := (√(normSq pos coeff))⁻¹ • coeff

def parameters (beta label : ℝ) : ℝ × ℝ := (Real.sin beta ^ 2, Real.sin beta ^ 3 * Real.sin (3*label))

theorem rotate_add (alpha beta : ℝ) (vec : Vec 4) :
    rotateSection (alpha+beta) vec = rotateSection alpha (rotateSection beta vec) := by
  ext idx; fin_cases idx <;> simp [rotateSection, Real.sin_add, Real.cos_add] <;> ring

theorem rotate_smul (angle scalar : ℝ) (vec : Vec 4) :
    rotateSection angle (scalar • vec) = scalar • rotateSection angle vec := by
  ext idx; fin_cases idx <;> simp [rotateSection] <;> ring

theorem meridian_smul (beta label scalar : ℝ) (coeff : Vec 4) :
    meridian beta label (scalar • coeff) = scalar • meridian beta label coeff := by
  ext idx; fin_cases idx <;> simp [meridian, rotateSection] <;> ring

theorem meridian_add (beta label : ℝ) (first second : Vec 4) :
    meridian beta label (first+second) = meridian beta label first + meridian beta label second := by
  ext idx; fin_cases idx <;> simp [meridian, rotateSection] <;> ring

theorem meridian_norm_sq (beta label : ℝ) (coeff : Vec 4) :
    ‖meridian beta label coeff‖ ^ 2 = normSq (parameters beta label) coeff := by
  simp only [meridian, rotate_norm, norm4_sq, normSq, parameters]
  dsimp only [Matrix.cons_val, WithLp.ofLp_toLp]
  linear_combination (Real.sin beta)^4 * (coeff 1)^2 * Real.sin_sq_add_cos_sq (3*label) +
    (coeff 2)^2 * Real.sin_sq_add_cos_sq beta

theorem meridian_unit (beta label : ℝ) (coeff : Vec 4) :
    meridian beta label (unit (parameters beta label) coeff) = direction (meridian beta label coeff) := by
  rw [unit, meridian_smul, ← meridian_norm_sq, Real.sqrt_sq (norm_nonneg _), direction]

def squarePos (pos : ℝ × ℝ) : ℝ × ℝ := (pos.1, pos.2^2)
def cosTurn (base : FoldedBase) (pos : ℝ × ℝ) :=
  (√(1 + pos.2^2 * (pos.1^3 - pos.2^2) * factor base (squarePos pos)^2))⁻¹

def ray (base : FoldedBase) (pos : ℝ × ℝ) : Vec 4 :=
  let turn := factor base (squarePos pos)
  let amp := cosTurn base pos
  !₂[(1-pos.2^2*turn)*amp, pos.1*pos.2*turn*amp, 1, pos.2*heightAt base pos.1]

def normal (base : FoldedBase) (pos : ℝ × ℝ) : Vec 4 :=
  let turn := factor base (squarePos pos)
  let amp := cosTurn base pos
  let height := heightAt base pos.1
  let tangent := tangentExt base (squarePos pos)
  let corr := slopeFactor base (squarePos pos)
  let slope := -3*height + pos.1*corr
  let diff := corr - height*tangent - slope
  let mer := -3*height + pos.1*diff
  !₂[pos.2*((1-pos.2^2*turn)*diff + 3*pos.1^2*height*turn)*amp,
    (-3*height + pos.2^2*mer*turn)*amp, pos.2*(-height*tangent-slope), tangent]

private theorem square_parameters (beta label : ℝ) : squarePos (parameters beta label) =
    (Real.sin beta^2,(Real.sin beta^2)^3 * Real.sin (3*label)^2) := by
  apply Prod.ext <;> dsimp [parameters, squarePos] <;> ring

private theorem trig_turn (base : FoldedBase) (beta label : ℝ) :
    let radius := Real.sin beta
    let sine := Real.sin (3*label)
    let cosine := Real.cos (3*label)
    let turn := turning base (radius^2) (sine^2)
    let pos := parameters beta label
    Real.cos (Real.arctan (sine * cosine * turn)) = cosTurn base pos ∧
    Real.sin (Real.arctan (sine * cosine * turn)) = sine * cosine * (radius^2)^3 *
      factor base (squarePos pos) * cosTurn base pos := by
  dsimp only
  rw [turning_eq, ← square_parameters, Real.cos_arctan, Real.sin_arctan]
  have sqeq : (Real.sin (3*label) * Real.cos (3*label) * ((Real.sin beta^2)^3 *
      factor base (squarePos (parameters beta label))))^2 =
      (parameters beta label).2^2 * ((parameters beta label).1^3 - (parameters beta label).2^2) *
        factor base (squarePos (parameters beta label))^2 := by
    generalize factor base (squarePos (parameters beta label)) = coeff
    dsimp [parameters]
    linear_combination (Real.sin beta)^12 * Real.sin (3*label)^2 * coeff^2 * Real.sin_sq_add_cos_sq (3*label)
  rw [sqeq]; unfold cosTurn; constructor <;> ring

theorem ray_eq (base : FoldedBase) (beta label : ℝ) :
    meridian beta label (ray base (parameters beta label)) = rotateSection (rotAngle base beta label) (baseRay base beta label) := by
  rw [rotAngle, rotate_add, meridian]
  apply congrArg (rotateSection label)
  ext idx
  fin_cases idx <;> simp [ray, rotateSection, baseRay, rayVec, (trig_turn base beta label).1,
    (trig_turn base beta label).2, parameters] <;> ring

set_option maxHeartbeats 1000000 in
theorem normal_eq (base : FoldedBase) (beta label : ℝ) :
    meridian beta label (normal base (parameters beta label)) = rotateSection (rotAngle base beta label) (baseNormal base beta label) := by
  rw [rotAngle, rotate_add, meridian]
  apply congrArg (rotateSection label)
  simp only [baseNormal, slopes _ _ _ (sq_nonneg _), tangents _ _ _ (sq_nonneg _), ← square_parameters]
  ext idx
  fin_cases idx <;> simp [normal, rotateSection, normalVec, (trig_turn base beta label).1,
    (trig_turn base beta label).2]
  all_goals
    generalize factor base (squarePos (parameters beta label)) = turn
    generalize cosTurn base (parameters beta label) = amp
    generalize tangentExt base (squarePos (parameters beta label)) = tangent
    generalize slopeFactor base (squarePos (parameters beta label)) = corr
    dsimp only [parameters]
    first | solve | ring | linear_combination -3 * Real.sin beta ^ 8 * Real.sin (3*label) * heightAt base (Real.sin beta^2) * turn * amp * Real.sin_sq_add_cos_sq (3*label)

theorem smooth_pair (base : FoldedBase) : ContDiffAt ℝ ∞ (ray base) (0,0) ∧ ContDiffAt ℝ ∞ (normal base) (0,0) := by
  have ⟨hf, _, ht, hc⟩ := smooth_fields base
  have hs : ContDiff ℝ ∞ squarePos := by unfold squarePos; fun_prop
  have atZero : squarePos (0,0) = (0,0) := by simp [squarePos]
  rw [← atZero] at hf ht hc
  have hheight : ContDiffAt ℝ ∞ (heightAt base) 0 := FoldedBindingPolynomials.row_at_zero _ (by norm_num [firstScale])
  have ha : ContDiffAt ℝ ∞ (cosTurn base) (0,0) := by unfold cosTurn; fun_prop (disch := norm_num)
  constructor
  · unfold ray; apply MovingFoldedFrameSmooth.vec4 <;> fun_prop
  · unfold normal; apply MovingFoldedFrameSmooth.vec4 <;> fun_prop

theorem unit_smooth {field : ℝ × ℝ → Vec 4} (smooth : ContDiffAt ℝ ∞ field (0,0))
    (positive : 0 < normSq (0,0) (field (0,0))) :
    ContDiffAt ℝ ∞ (fun pos => unit pos (field pos)) (0,0) := by
  have hcoord := (contDiffAt_piLp 2).mp smooth
  have hsq : ContDiffAt ℝ ∞ (fun pos => normSq pos (field pos)) (0,0) := by unfold normSq; fun_prop
  unfold unit
  exact ((hsq.sqrt positive.ne').inv (Real.sqrt_pos.mpr positive).ne').smul smooth

end Cartan.FoldedBindingFrame
