import Cartan.Lib.FoldedMeridianCofactor
import Cartan.Lib.FoldedMeridianUndilation

noncomputable section

namespace Cartan.FoldedForceRayAlgebra

open FoldedMeridianCofactor FoldedSlice
open scoped InnerProductSpace

abbrev axialStretch := FoldedMeridianUndilation.stretch

structure Jet where
  point : Vec 4
  tangent : Fin 2 → Vec 4
  second : Fin 2 → Fin 2 → Vec 4

def jetAt (field : Field (Vec 4)) (beta label : ℝ) : Jet :=
  ⟨field beta label, fun axis => derivAxis axis field beta label,
    fun first second => derivAxis first (derivAxis second field) beta label⟩

def divisor (radius : ℝ) (axis : Fin 2) : ℝ := if axis = 0 then 1 else radius

def other (axis : Fin 2) : Fin 2 := ![1,0] axis

def scaled (jet : Jet) (radius : ℝ) (axis : Fin 2) := (divisor radius axis)⁻¹ • jet.tangent axis

def blade (jet : Jet) (radius : ℝ) := areaNormal jet.point (jet.tangent 0) (scaled jet radius 1)

def wedge (base side : Vec 4) (row col : Fin 4) := base row * side col - base col * side row

def wedgePair (param : ℝ) (base left right : Vec 4) : ℝ :=
  ∑ row : Fin 4, ∑ col : Fin 4, if row < col then (if row = 2 ∨ col = 2 then 1 else param) *
    wedge base left row col * wedge base right row col else 0

def coefficient (jet : Jet) (param radius : ℝ) (first second : Fin 2) :=
  (-1 : ℝ) ^ (first.val + second.val) *
    wedgePair param jet.point (scaled jet radius (other first)) (scaled jet radius (other second))

def contraction (jet : Jet) (param radius : ℝ) := ∑ first : Fin 2, ∑ second : Fin 2,
  coefficient jet param radius first second * ⟪blade jet radius, jet.second first second⟫_ℝ /
    divisor radius first / divisor radius second

def mass (param : ℝ) (normal : Vec 4) := ∑ slot : Fin 4, (if slot = 2 then param else 1) * normal slot ^ 2

def rayTrace (jet : Jet) (param radius : ℝ) :=
  let normal := blade jet radius
  (contraction jet param radius / mass param normal -
    (∑ idx : Fin 3, gap normal.ofLp idx / gap jet.point.ofLp idx) - 3 * normal 2 / jet.point 2) / ‖normal‖

theorem stretch_inner {scale : ℝ} (positive : 0 < scale) (left right : Vec 4) :
    ⟪axialStretch scale⁻¹ left, axialStretch scale right⟫_ℝ = ⟪left,right⟫_ℝ := by
  simp [inner4, axialStretch, FoldedMeridianUndilation.stretch] <;> field_simp <;> ring

theorem gap_scale (factor scale : ℝ) (point : Vec 4) (idx : Fin 3) :
    gap (factor • axialStretch scale point).ofLp idx = factor * gap point.ofLp idx := by
  fin_cases idx <;> simp [axialStretch, FoldedMeridianUndilation.stretch, gap, PiLp.smul_apply] <;> ring

theorem mass_stretch (scale factor : ℝ) (pos : 0 < scale) (normal : Vec 4) :
    mass (scale^2) (factor • axialStretch scale⁻¹ normal) = factor^2 * ‖normal‖^2 := by
  rw [norm4_sq]
  simp [mass, Fin.sum_univ_four, axialStretch, FoldedMeridianUndilation.stretch, PiLp.smul_apply]
  field_simp <;> ring

theorem wedgePair_transform (scale factor weightL weightR driftL driftR : ℝ) (base left right : Vec 4) :
    wedgePair (scale^2) (axialStretch scale (factor • base))
      (weightL • axialStretch scale (factor • left + driftL • base))
      (weightR • axialStretch scale (factor • right + driftR • base)) =
    scale^2 * factor^4 * weightL * weightR *
      (⟪base,base⟫_ℝ * ⟪left,right⟫_ℝ - ⟪base,left⟫_ℝ * ⟪base,right⟫_ℝ) := by
  norm_num [wedgePair, Fin.sum_univ_four, wedge, axialStretch, FoldedMeridianUndilation.stretch,
    inner4, norm4_sq, PiLp.smul_apply, PiLp.add_apply] <;> ring

theorem blade_transform (scale factor weight driftL driftR : ℝ) (pos : 0 < scale) (base left right : Vec 4) :
    areaNormal (axialStretch scale (factor • base)) (axialStretch scale (factor • left + driftL • base))
      (weight • axialStretch scale (factor • right + driftR • base)) =
    (factor^3 * scale * weight) • axialStretch scale⁻¹ (areaNormal base left right) := by
  ext idx
  fin_cases idx <;> simp [area_entries, axialStretch, FoldedMeridianUndilation.stretch, PiLp.smul_apply, PiLp.add_apply] <;>
    field_simp <;> ring

theorem sphere_gram (base left right : Vec 4) (unit : ⟪base,base⟫_ℝ = 1)
    (perpL : ⟪base,left⟫_ℝ = 0) (perpR : ⟪base,right⟫_ℝ = 0) :
    ‖areaNormal base left right‖ ^ 2 = (Matrix.gram ℝ ![left,right]).det := by
  rw [area_sq, Matrix.det_fin_three, Matrix.det_fin_two]
  rw [real_inner_self_eq_norm_sq] at unit
  simp [Matrix.gram_apply, unit, perpL, perpR]

end Cartan.FoldedForceRayAlgebra
