import Cartan.Lib.UnitCylinderChartCometric
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.LineDeriv.Basic

noncomputable section

open Set Filter Topology

namespace Cartan.EqualMagnitudeDifferential

theorem differential_eq_or_neg {Space : Type*} [NormedAddCommGroup Space] [NormedSpace ℝ Space]
    {first second : Space → ℝ} {site : Space} (firstDiff : DifferentiableAt ℝ first site)
    (secondDiff : DifferentiableAt ℝ second site)
    (agrees : ∀ᶠ point in 𝓝 site, |first point| = |second point|) :
    fderiv ℝ first site = fderiv ℝ second site ∨ fderiv ℝ first site = -fderiv ℝ second site := by
  let left := fderiv ℝ first site
  let right := fderiv ℝ second site
  have alternatives (vec : Space) : left vec = right vec ∨ left vec = -right vec := by
    let path := fun step : ℝ => site + step • vec
    have near : Tendsto path (𝓝[≠] 0) (𝓝 site) := by
      have continuousPath : Continuous path := continuous_const.add (continuous_id.smul continuous_const)
      simpa [path] using (continuousPath.tendsto 0).mono_left nhdsWithin_le_nhds
    have signs : ∀ᶠ step in 𝓝[≠] (0 : ℝ),
        first (path step) - second (path step) = 0 ∨ first (path step) + second (path step) = 0 := by
      filter_upwards [near.eventually agrees] with step same
      exact mul_eq_zero.mp (by nlinarith only [(sq_eq_sq_iff_abs_eq_abs _ _).mpr same])
    have firstRate : HasDerivAt (fun step => first (path step)) (left vec) 0 := firstDiff.hasFDerivAt.hasLineDerivAt vec
    have secondRate : HasDerivAt (fun step => second (path step)) (right vec) 0 := secondDiff.hasFDerivAt.hasLineDerivAt vec
    rcases frequently_or_distrib.mp signs.frequently with equal | opposite
    · have zero := deriv_zero_of_frequently_const (f := fun step => first (path step) - second (path step)) equal
      exact Or.inl (sub_eq_zero.mp ((firstRate.sub secondRate).deriv.symm.trans zero))
    · have zero := deriv_zero_of_frequently_const (f := fun step => first (path step) + second (path step)) opposite
      exact Or.inr (eq_neg_of_add_eq_zero_left ((firstRate.add secondRate).deriv.symm.trans zero))
  by_cases same : ∀ vec, left vec = right vec
  · exact Or.inl (ContinuousLinearMap.ext same)
  · push_neg at same
    obtain ⟨witness, differs⟩ := same
    right
    apply ContinuousLinearMap.ext
    intro vec
    change left vec = -right vec
    rcases alternatives vec with positive | negative
    · have signs := alternatives (witness + vec)
      simp only [map_add] at signs
      rcases signs with agreesSum | oppositeSum
      · exact (differs (by linarith only [agreesSum, positive])).elim
      · linarith only [oppositeSum, (alternatives witness).resolve_left differs, positive]
    · exact negative

private theorem coordinate_eq {field : Coords 6 → ℝ} {site : Coords 6}
    (diff : DifferentiableAt ℝ field site) (index : Fin 6) :
    coordinateDeriv field site index = fderiv ℝ field site (Pi.single index 1) := by
  exact (diff.hasFDerivAt.comp_hasDerivAt_of_eq (site index) (hasDerivAt_update site index _) (by simp)).deriv

theorem chart_readout {chart : Coords 6 → AngularCylinder.Point 6} {site : Coords 6}
    {field : AngularCylinder.Point 6 → ℝ} {metric : SqMat 6} {model : Coords 6 → ℝ}
    (chartDiff : DifferentiableAt ℝ chart site) (unit : ∀ᶠ coord in 𝓝 site, ‖(chart coord).2‖ = 1)
    (fieldDiff : DifferentiableAt ℝ field (chart site)) (modelDiff : DifferentiableAt ℝ model site)
    (entries : ∀ row col, metric row col = AngularCylinder.pairing (coordinateDeriv chart site row) (coordinateDeriv chart site col))
    (positive : metric.PosDef) (agrees : ∀ᶠ coord in 𝓝 site, |field (chart coord)| = |model coord|) :
    AngularCylinder.length (AngularCylinder.grad field (chart site)) = Real.sqrt (quadratic metric⁻¹ (coordinateDeriv model site)) := by
  have pullDiff := fieldDiff.comp site chartDiff
  have squared := UnitCylinderChartCometric.squared_gradient chartDiff unit fieldDiff entries positive
  rw [← Real.sqrt_sq (AngularCylinder.length_nonneg (AngularCylinder.grad field (chart site))), squared]
  rcases differential_eq_or_neg pullDiff modelDiff agrees with equal | opposite
  · have jets : coordinateDeriv (field ∘ chart) site = coordinateDeriv model site := by
      funext index
      rw [coordinate_eq pullDiff, coordinate_eq modelDiff, equal]
    rw [jets]
  · have jets : coordinateDeriv (field ∘ chart) site = -coordinateDeriv model site := by
      funext index
      simp only [Pi.neg_apply, coordinate_eq pullDiff, coordinate_eq modelDiff, opposite, ContinuousLinearMap.neg_apply]
    simp [jets, quadratic, Matrix.mulVec_neg]

end Cartan.EqualMagnitudeDifferential
