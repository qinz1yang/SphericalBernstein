import Cartan.Lib.FoldedParallelWallReflection
import Cartan.Lib.FoldedSliceFrame

noncomputable section

namespace Cartan.FoldedSectionWallReflection

open Folded FoldedSlice

def mirrorSection (wall : ℝ) (point : Vec 4) : Vec 4 :=
  !₂[Real.cos (2 * wall) * point 0 + Real.sin (2 * wall) * point 1,
    Real.sin (2 * wall) * point 0 - Real.cos (2 * wall) * point 1, point 2, point 3]

private def flipTransverse (point : Vec 4) : Vec 4 := !₂[point 0, -point 1, point 2, point 3]

private theorem direction_flipTransverse (point : Vec 4) :
    direction (flipTransverse point) = flipTransverse (direction point) := by
  have same : ‖flipTransverse point‖ = ‖point‖ := by
    simp [flipTransverse, EuclideanSpace.norm_eq, Fin.sum_univ_four]
  simp only [direction, same]
  ext index
  fin_cases index <;> simp [flipTransverse]

private theorem rotate_reflected (wall angle : ℝ) (point : Vec 4) :
    rotateSection (2 * wall - angle) (flipTransverse point) =
      mirrorSection wall (rotateSection angle point) := by
  ext index
  fin_cases index <;> simp [rotateSection, mirrorSection, flipTransverse, Real.cos_sub, Real.sin_sub] <;> ring

private theorem mirror_combination (wall first second : ℝ) (ray normal : Vec 4) :
    mirrorSection wall (first • ray + second • normal) =
      first • mirrorSection wall ray + second • mirrorSection wall normal := by
  ext index
  fin_cases index <;> simp [mirrorSection] <;> ring

theorem wall_phases {wall : ℝ} (boundary : Real.cos (3 * wall) = 0) (label : ℝ) :
    Real.sin (3 * (2 * wall - label)) = Real.sin (3 * label) ∧
    Real.cos (3 * (2 * wall - label)) = -Real.cos (3 * label) := by
  rw [show 3 * (2 * wall - label) = 2 * (3 * wall) - 3 * label by ring]
  simp [Real.sin_sub, Real.cos_sub, Real.sin_two_mul, Real.cos_two_mul, boundary]

theorem round_reflect (data : MovingData) (rows : BandRows) {wall : ℝ}
    (boundary : Real.cos (3 * wall) = 0) (beta label : ℝ) :
    roundSection data rows beta (2 * wall - label) = mirrorSection wall (roundSection data rows beta label) := by
  obtain ⟨sine, cosine⟩ := wall_phases boundary label
  have ray : baseRay data.base beta (2 * wall - label) = flipTransverse (baseRay data.base beta label) := by
    ext index
    fin_cases index <;> simp [baseRay, rayVec, flipTransverse, sine]
  have normal : baseNormal data.base beta (2 * wall - label) = flipTransverse (baseNormal data.base beta label) := by
    ext index
    fin_cases index <;> simp [baseNormal, normalVec, flipTransverse, sine, cosine]
  have turn : rotAngle data.base beta (2 * wall - label) = 2 * wall - rotAngle data.base beta label := by
    simp only [rotAngle, sine, cosine, mul_neg, neg_mul, Real.arctan_neg]
    ring
  simp only [roundSection, frame_eq, sine, ray, normal, turn,
    direction_flipTransverse, rotate_reflected, mirror_combination]

theorem square_reflect {sectionMap : Field (Vec 4)} {wall : ℝ}
    (reflect : ∀ beta label, sectionMap beta (2 * wall - label) = mirrorSection wall (sectionMap beta label))
    (square label : ℝ) :
    FoldedCenterPreparation.sliceAtSquare sectionMap square (2 * wall - label) =
      FoldedParallelWallReflection.mirror wall (FoldedCenterPreparation.sliceAtSquare sectionMap square label) := by
  let levels := fun angle => {radial ∈ Set.Icc (0 : ℝ) 1 |
    (sectionMap (Real.arcsin (√radial)) angle 2) ^ 2 = square}
  have same : levels (2 * wall - label) = levels label := by
    ext radial
    simp only [levels, Set.mem_ofPred_eq, reflect, mirrorSection, WithLp.ofLp_toLp, Matrix.cons_val]
  let beta := fun angle => Real.arcsin (√(sInf (levels angle)))
  have beta_eq : beta (2 * wall - label) = beta label := by simp only [beta, same]
  let project := fun point : Vec 4 => (!₂[point 0, point 1, point 3] : Vec 3)
  change direction (project (sectionMap (beta (2 * wall - label)) (2 * wall - label))) =
    FoldedParallelWallReflection.mirror wall (direction (project (sectionMap (beta label) label)))
  rw [beta_eq, reflect, ← FoldedParallelWallReflection.direction_mirror]
  rfl

end Cartan.FoldedSectionWallReflection
