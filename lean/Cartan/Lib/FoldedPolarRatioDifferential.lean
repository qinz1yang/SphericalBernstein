import Cartan.Lib.BindingCollarRadiusCalculus
import Cartan.Lib.FoldedTubeVolumeJets

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace Cartan.FoldedPolarRatioDifferential

open FoldedBindingCollar BindingCollarRadiusCalculus FoldedAngularSpliceAssembly FoldedTubeVolumeJets

private abbrev Site := (ℝ × ℝ) × ℝ

private def polarSite (param : ℝ) (coord : Coords 6) : Site :=
  ((radiusAt param (coord 0), coord 1), coord 2)

private def polarRatio (curvature : Fin 4 → ℝ × ℝ → ℝ) (site : Site) : ℝ :=
  ∏ index, (Real.cos site.2 - curvature index site.1 * Real.sin site.2)

private theorem ratio_smooth {curvature : Fin 4 → ℝ × ℝ → ℝ} {site : Site}
    (smooth : ∀ index, ContDiffAt ℝ ∞ (curvature index) site.1) :
    ContDiffAt ℝ ∞ (polarRatio curvature) site :=
  contDiffAt_prod (t := Finset.univ) (f := fun index (site : Site) =>
    Real.cos site.2 - curvature index site.1 * Real.sin site.2)
    (fun index _ => contDiffAt_snd.cos.sub (((smooth index).comp site contDiffAt_fst).mul contDiffAt_snd.sin))

private theorem partial_bound {param : ℝ} (positive : 0 < param) {coord : Coords 6}
    {jacobian : Coords 6 → ℝ} {model : Site → ℝ}
    (agreement : jacobian =ᶠ[𝓝 coord] fun site => model (polarSite param site))
    (smooth : DifferentiableAt ℝ model (polarSite param coord)) (index : Fin 6) :
    |coordinateDeriv jacobian coord index| ≤ ‖fderiv ℝ model (polarSite param coord)‖ := by
  let step := fun slot : Fin 6 => if slot = index then (1 : ℝ) else 0
  have update (slot : Fin 6) : HasDerivAt (fun arg => Function.update coord index arg slot) (step slot) (coord index) := by
    by_cases equal : slot = index
    · subst slot
      simpa only [Function.update_self, step, ite_true] using hasDerivAt_id' (coord index)
    · simpa [step, Function.update_of_ne equal, equal] using hasDerivAt_const (coord index) (coord slot)
  let radial := radiusAt param (coord 0)
  let rate := -radial * (1 - radial ^ 2)
  let tangent : Site := ((rate * step 0, step 1), step 2)
  have radialDer : HasDerivAt (fun arg => radiusAt param (Function.update coord index arg 0))
      (rate * step 0) (coord index) :=
    (radius_hasDerivAt positive (coord 0)).comp_of_eq _ (update 0) (by rw [Function.update_eq_self])
  have inputDer : HasDerivAt (fun arg => polarSite param (Function.update coord index arg)) tangent (coord index) :=
    (radialDer.prodMk (update 1)).prodMk (update 2)
  have modelDer := smooth.hasFDerivAt.comp_hasDerivAt_of_eq (coord index) inputDer (by rw [Function.update_eq_self])
  have line : Tendsto (Function.update coord index) (𝓝 (coord index)) (𝓝 coord) := by
    simpa only [Function.update_eq_self] using (hasDerivAt_update coord index (coord index)).continuousAt.tendsto
  have atIndex : coordinateDeriv jacobian coord index = fderiv ℝ model (polarSite param coord) tangent :=
    (agreement.comp_tendsto line).deriv_eq.trans modelDer.deriv
  have stepBound (slot : Fin 6) : ‖step slot‖ ≤ 1 := by by_cases equal : slot = index <;> simp [step, equal]
  have rateBound : ‖rate‖ ≤ 1 := (abs_radius_rate_le positive _).trans (radius_lt_one positive _).le
  have tangentBound : ‖tangent‖ ≤ 1 := by
    refine norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr ⟨?_, stepBound 1⟩, stepBound 2⟩
    exact (norm_mul_le ..).trans ((mul_le_mul_of_nonneg_left (stepBound 0) (norm_nonneg rate)).trans (by simpa using rateBound))
  rw [atIndex]
  exact ((fderiv ℝ model (polarSite param coord)).le_opNorm tangent).trans
    (mul_le_of_le_one_right (norm_nonneg _) tangentBound)

theorem coordinate_bound {param : ℝ} {sectionMap : Field (Vec 4)} (positive : 0 < param)
    (extension : CurvatureExtension param sectionMap) :
    ∃ width > (0 : ℝ), ∃ bound : ℝ, ∀ coord : Coords 6,
      coord 1 ∈ Ioo 0 (Real.pi / 6) → |coord 2| ≤ 1 / 2 ^ 22 → radiusAt param (coord 0) < width →
      ∀ index, |coordinateDeriv (chartLift (ratio param sectionMap)) coord index| ≤ bound := by
  obtain ⟨width, widthPos, curvature, reg, samples⟩ := extension
  let box : Set Site := (Icc 0 width ×ˢ Icc 0 (Real.pi / 6)) ×ˢ Icc (-(1 / 2 ^ 22)) (1 / 2 ^ 22)
  have compact : IsCompact box := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  have smooth (site : Site) (mem : site ∈ box) : ContDiffAt ℝ ∞ (polarRatio curvature) site :=
    ratio_smooth fun index => reg index _ mem.1.1 _ mem.1.2
  have continuous : ContinuousOn (fun site => ‖fderiv ℝ (polarRatio curvature) site‖) box :=
    fun site mem => ((smooth site mem).continuousAt_fderiv (by simp)).norm.continuousWithinAt
  obtain ⟨bound, bounded⟩ := (compact.image_of_continuousOn continuous).bddAbove
  refine ⟨width, widthPos, bound, ?_⟩
  intro coord labelMem heightMem small index
  have mem : polarSite param coord ∈ box :=
    ⟨⟨⟨(radius_pos positive _).le, small.le⟩, Ioo_subset_Icc_self labelMem⟩, abs_le.mp heightMem⟩
  have neighborhood : ∀ᶠ site : Coords 6 in 𝓝 coord, site 1 ∈ Ioo 0 (Real.pi / 6) :=
    (continuous_apply 1).continuousAt (isOpen_Ioo.mem_nhds labelMem)
  have nearby : ∀ᶠ site : Coords 6 in 𝓝 coord, radiusAt param (site 0) < width :=
    (continuous_apply (0 : Fin 6)).continuousAt.tendsto
      ((radius_hasDerivAt positive (coord 0)).continuousAt (Iio_mem_nhds small))
  have agree : chartLift (ratio param sectionMap) =ᶠ[𝓝 coord] fun site => polarRatio curvature (polarSite param site) := by
    filter_upwards [neighborhood, nearby] with site valid short
    simp only [chartLift, ratio, polarRatio, polarSite, samples _ _ valid short]
  exact (partial_bound positive agree ((smooth _ mem).differentiableAt (by simp)) index).trans
    (bounded (mem_image_of_mem _ mem))

end Cartan.FoldedPolarRatioDifferential
