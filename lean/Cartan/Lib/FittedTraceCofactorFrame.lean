import Cartan.Lib.FoldedMeridianCofactor
import Cartan.Lib.FoldedMeridianUndilation

noncomputable section

open scoped InnerProductSpace Matrix

namespace Cartan.FittedTraceCofactorFrame

open FoldedMeridianCofactor FoldedMeridianUndilation

local notation "axStretch" => FoldedMeridianUndilation.stretch

def wedgeEntry (base tangent : Vec 4) (row col : Fin 4) :=
  base row * tangent col - base col * tangent row

def wedgePair (param : ℝ) (base left right : Vec 4) :=
  ∑ row : Fin 4, ∑ col : Fin 4, if row < col then
    (if row = 2 ∨ col = 2 then 1 else param) * wedgeEntry base left row col * wedgeEntry base right row col else 0

def opposite : Fin 2 → Fin 2 := ![1, 0]

def minorWeight (param : ℝ) (base : Vec 4) (tangent : Fin 2 → Vec 4) (first second : Fin 2) :=
  (-1 : ℝ) ^ (first.val + second.val) * wedgePair param base (tangent (opposite first)) (tangent (opposite second))

def weightedNormalSq (param : ℝ) (normal : Vec 4) :=
  ∑ slot : Fin 4, (if slot = 2 then param else 1) * normal slot ^ 2

def dualStretch (scale : ℝ) (normal : Vec 4) : Vec 4 :=
  !₂[scale * normal 0, scale * normal 1, normal 2, scale * normal 3]

theorem area_rescale (length firstRate secondRate : ℝ) (base first second : Vec 4) :
    areaNormal (length • base) (firstRate • base + length • first) (secondRate • base + length • second) =
      length ^ 3 • areaNormal base first second := by
  ext slot
  fin_cases slot <;> simp [area_entries, PiLp.smul_apply] <;> ring

theorem area_stretch (scale : ℝ) (base left right : Vec 4) :
    areaNormal (axStretch scale base) (axStretch scale left) (axStretch scale right) =
      dualStretch scale (areaNormal base left right) := by
  ext slot
  fin_cases slot <;> simp [area_entries, FoldedMeridianUndilation.stretch, dualStretch] <;> ring

theorem weighted_dual_sq (length scale : ℝ) (normal : Vec 4) :
    weightedNormalSq (scale ^ 2) (length ^ 3 • dualStretch scale normal) =
      length ^ 6 * scale ^ 2 * ‖normal‖ ^ 2 := by
  simp [weightedNormalSq, dualStretch, Fin.sum_univ_four, FoldedSlice.norm4_sq, PiLp.smul_apply]
  ring

theorem wedge_rescale (param length leftRate rightRate : ℝ) (base left right : Vec 4) :
    wedgePair param (length • base) (leftRate • base + length • left) (rightRate • base + length • right) =
      length ^ 4 * wedgePair param base left right := by
  have entry (rate : ℝ) (tangent : Vec 4) (row col : Fin 4) :
      wedgeEntry (length • base) (rate • base + length • tangent) row col = length ^ 2 * wedgeEntry base tangent row col := by
    simp [wedgeEntry, PiLp.smul_apply]; ring
  simp only [wedgePair, entry, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro row _
  apply Finset.sum_congr rfl; intro col _
  split <;> ring

theorem wedge_stretch (scale : ℝ) (base left right : Vec 4) :
    wedgePair (scale ^ 2) (axStretch scale base) (axStretch scale left) (axStretch scale right) =
      scale ^ 2 * (⟪base,base⟫_ℝ * ⟪left,right⟫_ℝ - ⟪base,left⟫_ℝ * ⟪base,right⟫_ℝ) := by
  simp only [wedgePair, Fin.sum_univ_four]
  norm_num [wedgeEntry, FoldedMeridianUndilation.stretch, FoldedSlice.inner4, FoldedSlice.norm4_sq]
  ring

theorem dual_pair (scale : ℝ) (normal vec : Vec 4) :
    ⟪dualStretch scale normal, axStretch scale vec⟫_ℝ = scale * ⟪normal,vec⟫_ℝ := by
  simp [dualStretch, FoldedMeridianUndilation.stretch, FoldedSlice.inner4]; ring

theorem gap_scale (weight : ℝ) (vec : Vec 4) (index : Fin 3) :
    gap (weight • vec).ofLp index = weight * gap vec.ofLp index := by
  fin_cases index <;> simp [gap, PiLp.smul_apply] <;> ring

theorem gap_stretch (scale : ℝ) (vec : Vec 4) (index : Fin 3) :
    gap (axStretch scale vec).ofLp index = gap vec.ofLp index := by
  fin_cases index <;> rfl

theorem gap_dual (scale : ℝ) (vec : Vec 4) (index : Fin 3) :
    gap (dualStretch scale vec).ofLp index = scale * gap vec.ofLp index := by
  fin_cases index <;> simp [dualStretch, gap] <;> ring

theorem weightedNormalSq_eq (param : ℝ) (normal : Vec 4) :
    weightedNormalSq param normal = ‖normal‖ ^ 2 - (1 - param) * normal 2 ^ 2 := by
  simp [weightedNormalSq, Fin.sum_univ_four, FoldedSlice.norm4_sq]; ring

end Cartan.FittedTraceCofactorFrame
