import Cartan.Lib.FoldedSmoothCenters

noncomputable section

namespace Cartan.FoldedLabelReflection

open Cartan.Folded

def mirror (point : Vec 4) : Vec 4 := !₂[point 0, -point 1, point 2, -point 3]

theorem norm_mirror (point : Vec 4) : ‖mirror point‖ = ‖point‖ := by
  simp [mirror, EuclideanSpace.norm_eq, Fin.sum_univ_four]

theorem mirror_smul (scalar : ℝ) (point : Vec 4) : mirror (scalar • point) = scalar • mirror point := by
  ext index
  fin_cases index <;> simp [mirror]

theorem mirror_add (left right : Vec 4) : mirror (left + right) = mirror left + mirror right := by
  ext index
  fin_cases index <;> simp [mirror, add_comm]

theorem mirror_direction (point : Vec 4) : direction (mirror point) = mirror (direction point) := by
  rw [direction, norm_mirror, direction, mirror_smul]

theorem rotate_mirror (angle : ℝ) (point : Vec 4) :
    rotateSection (-angle) (mirror point) = mirror (rotateSection angle point) := by
  ext index
  fin_cases index <;> simp [rotateSection, mirror] <;> ring

theorem rotate_neg (angle : ℝ) (point : Vec 4) : rotateSection angle (-point) = -rotateSection angle point := by
  ext index
  fin_cases index <;> simp [rotateSection] <;> ring

theorem odd_cheb (band : ℕ) (sine : ℝ) : cheb (2 * band + 1) (-sine) = -cheb (2 * band + 1) sine := by
  unfold cheb
  rw [Polynomial.Chebyshev.T_eval_neg, Int.negOnePow_odd]
  · simp
  · exact ⟨(band : ℤ), by push_cast; ring⟩

theorem odd_legendre (band : ℕ) (sine : ℝ) :
    legendre (2 * band + 1) (-sine) = -legendre (2 * band + 1) sine := by
  have symmetry := Polynomial.shiftedLegendre_eval_symm (2 * band + 1) ((1 - -sine) / 2)
  rw [show 1 - (1 - -sine) / 2 = (1 - sine) / 2 by ring,
    (show Odd (2 * band + 1) from ⟨band, rfl⟩).neg_one_pow, neg_one_mul] at symmetry
  exact symmetry

theorem seed_neg (first second : ℝ) (seed : Seed) (radial sine : ℝ) :
    seedAngle first second seed radial (-sine) = -seedAngle first second seed radial sine := by
  simp [seedAngle, odd_cheb, Finset.sum_neg_distrib]

private theorem rotated_ray (angle radius axial height : ℝ) :
    rotateSection (-angle) (direction !₂[radius, 0, axial, -height]) =
      mirror (rotateSection angle (direction !₂[radius, 0, axial, height])) := by
  have reflected : (!₂[radius, 0, axial, -height] : Vec 4) = mirror !₂[radius, 0, axial, height] := by
    ext index; fin_cases index <;> simp [mirror]
  rw [reflected, mirror_direction, rotate_mirror]

private theorem rotated_normal (angle radial angular axial height : ℝ) :
    rotateSection (-angle) (direction !₂[-radial, angular, -axial, height]) =
      -mirror (rotateSection angle (direction !₂[radial, angular, axial, height])) := by
  have reflected : (!₂[-radial, angular, -axial, height] : Vec 4) = -mirror !₂[radial, angular, axial, height] := by
    ext index; fin_cases index <;> simp [mirror]
  rw [reflected, direction, norm_neg, norm_mirror, smul_neg, ← mirror_smul, rotate_neg, rotate_mirror]
  rfl

theorem frame_neg (first second : ℝ) (base : FoldedBase) (beta label : ℝ) :
    foldedFrame first second base beta (-label) =
      (mirror (foldedFrame first second base beta label).1,
        -mirror (foldedFrame first second base beta label).2) := by
  unfold foldedFrame
  dsimp only
  simp only [mul_neg, Real.sin_neg, Real.cos_neg, neg_sq, neg_mul, Real.arctan_neg, ← neg_add]
  exact Prod.ext (rotated_ray _ _ _ _) (rotated_normal _ _ _ _ _)

theorem round_neg (data : MovingData) (rows : BandRows) (beta label : ℝ) :
    roundSection data rows beta (-label) = mirror (roundSection data rows beta label) := by
  unfold roundSection
  simp only [mul_neg, Real.sin_neg, frame_neg, seed_neg, odd_legendre, neg_mul, Finset.sum_neg_distrib,
    ← neg_add, Real.cos_neg, Real.sin_neg, neg_smul, smul_neg, neg_neg, mirror_add, mirror_smul]

theorem dilated_neg (data : MovingData) (rows : BandRows) (param beta label : ℝ) :
    dilatedSection param (roundSection data rows) beta (-label) =
      mirror (dilatedSection param (roundSection data rows) beta label) := by
  unfold dilatedSection
  rw [round_neg, ← mirror_direction]
  dsimp only
  congr 1

end Cartan.FoldedLabelReflection
