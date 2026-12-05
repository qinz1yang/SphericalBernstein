import Cartan.Lib.FoldedCenterPreparation
import Cartan.Lib.FoldedSliceRadial

noncomputable section

open Set

namespace Cartan.FoldedSquareInverse

open Folded FoldedCenterPreparation

abbrev logSquare := FoldedSlice.targetLevel

theorem logSquare_mem (time : ℝ) : logSquare time ∈ Ioo (0 : ℝ) 1 := FoldedSlice.targetLevel_mem time

def axialSquare (sectionMap : Field (Vec 4)) (label radial : ℝ) :=
  (sectionMap (Real.arcsin (√radial)) label 2) ^ 2

theorem existsUnique_square {sectionMap : Field (Vec 4)} (buffer : SectionBuffer sectionMap)
    {label square : ℝ} (inLabel : label ∈ Icc (-(Real.pi / 6)) (Real.pi / 6))
    (inSquare : square ∈ Icc (0 : ℝ) 1) :
    ∃! radial, radial ∈ Icc (0 : ℝ) 1 ∧ axialSquare sectionMap label radial = square := by
  obtain ⟨left, right, _, descent⟩ := buffer.radial label inLabel
  change ∀ radial ∈ Icc (0 : ℝ) 1, derivWithin (axialSquare sectionMap label) (Icc 0 1) radial < 0 at descent
  have continuous : ContinuousOn (axialSquare sectionMap label) (Icc 0 1) := by
    intro radial inside
    apply DifferentiableWithinAt.continuousWithinAt (𝕜 := ℝ)
    by_contra fail
    exact (descent radial inside).ne (derivWithin_zero_of_not_differentiableWithinAt fail)
  have decreasing : StrictAntiOn (axialSquare sectionMap label) (Icc 0 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) continuous
    intro radial inside
    have nhds := mem_interior_iff_mem_nhds.mp inside
    rw [← derivWithin_of_mem_nhds nhds]
    exact descent radial (interior_subset inside)
  have rangeTest : square ∈ Icc (axialSquare sectionMap label 1) (axialSquare sectionMap label 0) := by
    simpa only [axialSquare, left, right, one_pow, zero_pow (by decide : 2 ≠ 0)] using inSquare
  obtain ⟨radial, inside, value⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) continuous rangeTest
  exact ⟨radial, ⟨inside, value⟩, fun other test => decreasing.injOn test.1 inside (test.2.trans value.symm)⟩

theorem inf_square_eq {sectionMap : Field (Vec 4)} (buffer : SectionBuffer sectionMap)
    {label square radial : ℝ} (inLabel : label ∈ Icc (-(Real.pi / 6)) (Real.pi / 6))
    (inSquare : square ∈ Icc (0 : ℝ) 1) (inside : radial ∈ Icc (0 : ℝ) 1)
    (value : axialSquare sectionMap label radial = square) :
    sInf {source ∈ Icc (0 : ℝ) 1 | axialSquare sectionMap label source = square} = radial := by
  obtain ⟨witness, _, unique⟩ := existsUnique_square buffer inLabel inSquare
  have single : {source ∈ Icc (0 : ℝ) 1 | axialSquare sectionMap label source = square} = {radial} := by
    ext other
    exact ⟨fun test => (unique other test).trans (unique radial ⟨inside, value⟩).symm,
      fun eq => (mem_singleton_iff.mp eq) ▸ ⟨inside, value⟩⟩
  rw [single, csInf_singleton]

theorem sectionBeta_facts {sectionMap : Field (Vec 4)} (buffer : SectionBuffer sectionMap)
    (time : ℝ) {label : ℝ} (inLabel : label ∈ Icc (-(Real.pi / 6)) (Real.pi / 6)) :
    let beta := sectionBeta sectionMap time label
    beta ∈ Ioo (0 : ℝ) (Real.pi / 2) ∧ 0 < sectionMap beta label 2 ∧
      (sectionMap beta label 2) ^ 2 = logSquare time := by
  have bounds := logSquare_mem time
  obtain ⟨radial, ⟨inside, value⟩, _⟩ := existsUnique_square buffer inLabel (Ioo_subset_Icc_self bounds)
  have infimum := inf_square_eq buffer inLabel (Ioo_subset_Icc_self bounds) inside value
  have betaEq : sectionBeta sectionMap time label = Real.arcsin (√radial) := congrArg
    (fun arg : ℝ => Real.arcsin (√arg)) infimum
  obtain ⟨left, right, positive, _⟩ := buffer.radial label inLabel
  have radialBounds : radial ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨lt_of_le_of_ne inside.1 ?_, lt_of_le_of_ne inside.2 ?_⟩
    · rintro rfl
      have eq := value
      simp only [axialSquare, left, one_pow] at eq
      linarith [bounds.2]
    · rintro rfl
      have eq := value
      simp only [axialSquare, right, zero_pow (by decide : 2 ≠ 0)] at eq
      linarith [bounds.1]
  dsimp only
  rw [betaEq]
  exact ⟨⟨Real.arcsin_pos.mpr (Real.sqrt_pos.2 radialBounds.1),
    Real.arcsin_lt_pi_div_two.mpr ((Real.sqrt_lt' (by norm_num)).2 (by simpa using radialBounds.2))⟩,
    positive radial radialBounds, value⟩

theorem slice_eq_at_logSquare (sectionMap : Field (Vec 4)) (time : ℝ) :
    sectionSlice sectionMap time = sliceAtSquare sectionMap (logSquare time) := rfl

end Cartan.FoldedSquareInverse
