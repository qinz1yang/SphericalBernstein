import Cartan.Lib.FoldedChamberChordCoordinates
import Cartan.Lib.PhysicalGraphPlacement
import Cartan.Lib.FoldedLabelReflection

noncomputable section

open Set
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

namespace Cartan.FoldedNormalOrbitComparison

open FoldedOrbitChordTransfer PhysicalChamberOrbitChords PhysicalGraphPlacement FoldedGapSpectralRecovery

def ordered (coord : Vec 4) := Sorted coord ∧ 0 ≤ coord 2

def orderedPair (bound : ℝ) (point normal : Vec 4) :=
  ordered (bound • point + normal) ∧ ordered (bound • point - normal)

theorem inner_le_aligned {dim : ℕ} (left right : Rotation) {axis other : Vec dim}
    (unit : ‖axis‖ = 1) (unitOther : ‖other‖ = 1) {first second : Vec 4}
    (firstOrder : ordered first) (secondOrder : ordered second) :
    ⟪place left axis unit first, place right other unitOther second⟫_ℝ ≤ ⟪first, second⟫_ℝ := by
  have chord := section_chord_le unit unitOther left right firstOrder.1 secondOrder.1 firstOrder.2 secondOrder.2
  change dist first second ≤ dist (place left axis unit first) (place right other unitOther second) at chord
  have square := (sq_le_sq₀ dist_nonneg dist_nonneg).mpr chord
  simp only [dist_eq_norm, norm_sub_sq_real, LinearIsometry.norm_map] at square
  linarith

theorem transfer {dim : ℕ} (left right : Rotation) {axis other : Vec dim} (unit : ‖axis‖ = 1)
    (unitOther : ‖other‖ = 1) {bound : ℝ} (nonnegative : 0 ≤ bound)
    {first second firstNormal secondNormal : Vec 4} (orderedFirst : orderedPair bound first firstNormal)
    (orderedSecond : orderedPair bound second secondNormal) (meridian : dist firstNormal secondNormal ≤ bound * dist first second) :
    dist (placed left axis firstNormal) (placed right other secondNormal) ≤
      bound * dist (placed left axis first) (placed right other second) := by
  have plus := inner_le_aligned left right unit unitOther orderedFirst.1 orderedSecond.2
  have minus := inner_le_aligned left right unit unitOther orderedFirst.2 orderedSecond.1
  simp only [map_add, map_sub, map_smul, inner_add_left, inner_sub_left, inner_sub_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_right] at plus minus
  have square := (sq_le_sq₀ dist_nonneg (mul_nonneg nonnegative dist_nonneg)).mpr meridian
  change dist (place left axis unit firstNormal) (place right other unitOther secondNormal) ≤
    bound * dist (place left axis unit first) (place right other unitOther second)
  apply (sq_le_sq₀ dist_nonneg (mul_nonneg nonnegative dist_nonneg)).mp
  simp only [mul_pow, dist_eq_norm, norm_sub_sq_real, LinearIsometry.norm_map] at square ⊢
  linarith only [square, plus, minus]

theorem ordered_iff (coord : Vec 4) : ordered coord ↔ (∀ index, 0 ≤ gap coord.ofLp index) ∧ 0 ≤ coord 2 := by
  refine ⟨fun sorted => ⟨?_, sorted.2⟩, fun h => ⟨FoldedChamberChordCoordinates.sorted_of_gaps
    (fun index => (FoldedChamberChordCoordinates.planeGap_eq coord index).symm ▸ h.1 index), h.2⟩⟩
  intro index
  have dif : 0 ≤ differences (Polar.eigenvalues coord) index := by
    obtain ⟨⟨lower, upper⟩, _⟩ := sorted
    fin_cases index
    · exact sub_nonneg.mpr (lower.trans upper)
    · exact sub_nonneg.mpr upper
    · exact sub_nonneg.mpr lower
  rwa [differences_eq, FoldedChamberChordCoordinates.planeGap_eq, mul_nonneg_iff_of_pos_left (difference_scale_pos index)] at dif

theorem ordered_of_ratios {bound : ℝ} {point normal : Vec 4} (siteOrder : ordered point)
    (axial : |normal 2| ≤ bound * |point 2|) (gaps : ∀ index, |gap normal.ofLp index| ≤ bound * |gap point.ofLp index|) :
    orderedPair bound point normal := by
  obtain ⟨nonnegative, axialNonneg⟩ := (ordered_iff point).mp siteOrder
  rw [abs_of_nonneg axialNonneg] at axial
  have both (index : Fin 3) := abs_le.mp ((abs_of_nonneg (nonnegative index)) ▸ gaps index :
    |gap normal.ofLp index| ≤ bound * gap point.ofLp index)
  constructor <;> apply (ordered_iff _).mpr <;> constructor
  · intro index
    have lower := (both index).1
    fin_cases index <;> simp [gap] at lower ⊢ <;> linarith
  · change 0 ≤ bound * point 2 + normal 2
    linarith [(abs_le.mp axial).1]
  · intro index
    have upper := (both index).2
    fin_cases index <;> simp [gap] at upper ⊢ <;> linarith
  · exact sub_nonneg.mpr (abs_le.mp axial).2

open FoldedLabelReflection

theorem mirror_ordered {coord : Vec 4} (order : ordered coord) : ordered (mirror coord) := by
  rw [ordered_iff] at order ⊢
  refine ⟨fun index => ?_, order.2⟩
  have first := order.1 0
  have second := order.1 1
  have third := order.1 2
  fin_cases index <;> simp [gap, mirror] at * <;> linarith

theorem mirror_pair {bound : ℝ} {point normal : Vec 4} (order : orderedPair bound point normal) :
    orderedPair bound (mirror point) (-mirror normal) := by
  have mirrorNeg (value : Vec 4) : mirror (-value) = -mirror value := by
    simpa using mirror_smul (-1) value
  constructor
  · simpa only [sub_eq_add_neg, mirror_add, mirror_smul, mirrorNeg] using mirror_ordered order.2
  · simpa only [mirror_add, mirror_smul, sub_neg_eq_add] using mirror_ordered order.1

theorem mirror_dist (first second : Vec 4) : dist (mirror first) (mirror second) = dist first second := by
  have mirrorNeg : mirror (-second) = -mirror second := by simpa using mirror_smul (-1) second
  rw [dist_eq_norm, dist_eq_norm, sub_eq_add_neg, ← mirrorNeg, ← mirror_add, norm_mirror, ← sub_eq_add_neg]

end Cartan.FoldedNormalOrbitComparison
