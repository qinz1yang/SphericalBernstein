import Cartan.Lib.MovingCofactorJets

noncomputable section

open Complex
open scoped ComplexConjugate

namespace Cartan.MovingCofactorRealSlice

open MovingCofactorJets

private theorem control_real (profile : Profile) (band : Fin 96) (index : Fin 525) (param : ℝ) :
    conj (fitControl profile band index param) = fitControl profile band index param := by
  unfold fitControl
  split
  · exact map_zero _
  · simp only [map_sum, map_mul, map_prod, map_div₀, map_sub, map_ratCast, Complex.conj_ofReal]

theorem ray_real (data : MovingData) (param beta label : ℝ) (slot : Fin 4) :
    conj (ray data param beta label slot) = ray data param beta label slot := by
  have angle_real (radial sine : ℝ) : conj (normalAngle data.seed data.profile param radial sine) = normalAngle data.seed data.profile param radial sine := by
    simp [normalAngle, control_real]
  simp [ray, rawRay, ← Complex.cos_conj, ← Complex.sin_conj, angle_real]

private theorem real_deriv {field : ℝ → SectionVec} (real : ∀ pos slot, conj (field pos slot) = field pos slot)
    (pos : ℝ) (slot : Fin 4) : conj (deriv field pos slot) = deriv field pos slot := by
  by_cases diff : DifferentiableAt ℝ field pos
  · let projection : SectionVec →L[ℝ] ℝ := Complex.imCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℂ) slot)
    have zero : projection ∘ field = fun _ => 0 := funext fun arg => Complex.conj_eq_iff_im.mp (real arg slot)
    have eq := (projection.hasFDerivAt.comp_hasDerivAt pos diff.hasDerivAt).deriv
    rw [zero, deriv_const] at eq
    exact Complex.conj_eq_iff_im.mpr eq.symm
  · simp [deriv_zero_of_not_differentiableAt diff]

private theorem real_axis {field : Field SectionVec} (real : ∀ beta label slot, conj (field beta label slot) = field beta label slot)
    (axis : Fin 2) (beta label : ℝ) (slot : Fin 4) : conj (derivAxis axis field beta label slot) = derivAxis axis field beta label slot := by
  by_cases ha : axis = 0
  · simpa only [derivAxis, ha, ↓reduceIte] using real_deriv (field := fun arg => field arg label) (fun arg index => real arg label index) beta slot
  · simpa only [derivAxis, ha, ↓reduceIte] using real_deriv (field := field beta) (real beta) label slot

private theorem gap_real {vec : SectionVec} (real : ∀ slot, conj (vec slot) = vec slot) (index : Fin 3) :
    conj (gap vec index) = gap vec index := by
  fin_cases index <;> simp [gap, real, Complex.ofRealHom_eq_coe]

theorem numerator_real (data : MovingData) (param radial angular : ℝ) : (numerator data param radial angular).im = 0 := by
  let pair := coordinatesAt (radial, angular)
  let cols := rawColumns (ray data param) pair.1 pair.2
  have rr := ray_real data param
  have first (axis : Fin 2) := real_axis rr axis
  have second (axis other : Fin 2) := real_axis (first other) axis
  have rc (row : Fin 3) (slot : Fin 4) : conj (cols row slot) = cols row slot := by
    fin_cases row
    · exact rr _ _ slot
    · exact first 0 _ _ slot
    · change conj (derivAxis 1 (ray data param) pair.1 pair.2 slot / (Real.sin pair.1 : ℂ)) = _
      rw [map_div₀, first, Complex.conj_ofReal]
      rfl
  have normal (slot : Fin 4) : conj (exteriorNormal cols slot) = exteriorNormal cols slot := by
    simp [exteriorNormal, Matrix.det_fin_three, rc]
  have weight (first second : Fin 2) : conj (weightedCofactor cols param first second) = weightedCofactor cols param first second := by
    simp [weightedCofactor, apply_ite, rc]
  apply Complex.conj_eq_iff_im.mp
  rw [show numerator data param radial angular = cleared (inputs data (param, pair)) from numerator_eq data param (radial, angular)]
  have weights (index : Fin 4) : conj ((inputs data (param, pair)).2.2.2.2 index) = (inputs data (param, pair)).2.2.2.2 index := by
    fin_cases index <;> apply (Complex.conj_inv _).trans <;> rw [Complex.conj_ofReal] <;> rfl
  change conj (cleared ((param : ℂ), ray data param pair.1 pair.2, cols,
    (fun axis other => derivAxis axis (derivAxis other (ray data param)) pair.1 pair.2), (inputs data (param, pair)).2.2.2.2)) =
    cleared ((param : ℂ), ray data param pair.1 pair.2, cols,
    (fun axis other => derivAxis axis (derivAxis other (ray data param)) pair.1 pair.2), (inputs data (param, pair)).2.2.2.2)
  simp only [cleared, map_sub, map_add, map_mul, map_pow, map_prod, map_sum, apply_ite, map_one, map_ofNat, Complex.conj_ofReal,
    gap_real (rr _ _), gap_real normal, normal, rr, second, weight, weights]

end Cartan.MovingCofactorRealSlice
