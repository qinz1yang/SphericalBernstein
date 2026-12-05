import Cartan.Lib.PhysicalSlopeCharts

noncomputable section

open Metric Set
open scoped InnerProductSpace

namespace Cartan.CompactSlopeJetBounds

open DivergenceJets PhysicalSlopeCharts

variable {dim : ℕ}

def box (dim : ℕ) (heightBound slopeBound : ℝ) : Set (ℝ × Jet dim) :=
  Icc 0 1 ×ˢ (closedBall 0 3 ×ˢ (Icc (-heightBound) heightBound ×ˢ closedBall 0 slopeBound))

theorem bounds {heightBound slopeBound : ℝ} {areaFlux : ℝ → Jet dim → Vec dim}
    {areaSource : ℝ → Jet dim → ℝ}
    (regular : ∀ site ∈ box dim heightBound slopeBound,
      ContDiffAt ℝ 1 (Function.uncurry areaFlux) site ∧ ContDiffAt ℝ 1 (Function.uncurry areaSource) site)
    (positive : ∀ site ∈ box dim heightBound slopeBound, ∀ vec : Vec dim, vec ≠ 0 →
      0 < ⟪vec, slopeDerivative (areaFlux site.1) site.2 vec⟫_ℝ) :
    ∃ lower cap : ℝ, 0 < lower ∧ 0 ≤ cap ∧ ∀ time : Icc (0 : ℝ) 1,
      BoundsOnBox heightBound slopeBound lower cap (areaFlux time) (areaSource time) := by
  let region := box dim heightBound slopeBound
  have compact : IsCompact region := isCompact_Icc.prod ((isCompact_closedBall _ _).prod
    (isCompact_Icc.prod (isCompact_closedBall _ _)))
  have deriv_cont (site : ℝ × Jet dim) (hs : site ∈ region) :
      ContinuousAt (fun pt : ℝ × Jet dim => fderiv ℝ (areaFlux pt.1) pt.2) site := by
    apply ContDiffAt.continuousAt (𝕜 := ℝ) (n := 0)
    apply ContDiffAt.fderiv (n := 1) (f := fun (pt : ℝ × Jet dim) jet => areaFlux pt.1 jet)
    · exact (regular site hs).1.comp (f := fun pair : (ℝ × Jet dim) × Jet dim => (pair.1.1, pair.2)) (site, site.2) (by fun_prop)
    · fun_prop
    · norm_num
  have slope_cont (site : ℝ × Jet dim) (hs : site ∈ region) :
      ContinuousAt (fun pt : ℝ × Jet dim => slopeDerivative (areaFlux pt.1) pt.2) site := by
    apply ContDiffAt.continuousAt (𝕜 := ℝ) (n := 0)
    apply ContDiffAt.fderiv (n := 1) (f := fun (pt : ℝ × Jet dim) slope => areaFlux pt.1 (pt.2.1, pt.2.2.1, slope))
    · exact (regular site hs).1.comp
        (f := fun pair : (ℝ × Jet dim) × Vec dim => (pair.1.1, pair.1.2.1, pair.1.2.2.1, pair.2)) (site, site.2.2.2) (by fun_prop)
    · fun_prop
    · norm_num
  let size := fun pt : ℝ × Jet dim => max ‖fderiv ℝ (areaFlux pt.1) pt.2‖ |areaSource pt.1 pt.2|
  have size_reg : ContinuousOn size region := by
    intro pt hpt
    apply ContinuousAt.continuousWithinAt
    exact (deriv_cont pt hpt).norm.max (regular pt hpt).2.continuousAt.abs
  obtain ⟨cap, hcap⟩ := compact.bddAbove_image size_reg
  let directions := region ×ˢ sphere (0 : Vec dim) 1
  let evalDir := fun pair : (ℝ × Jet dim) × Vec dim =>
    ⟪pair.2, slopeDerivative (areaFlux pair.1.1) pair.1.2 pair.2⟫_ℝ
  have dcompact : IsCompact directions := compact.prod (isCompact_sphere _ _)
  have eval_reg : ContinuousOn evalDir directions := by
    intro pt hpt
    exact (continuousAt_snd.inner (((slope_cont pt.1 hpt.1).comp continuousAt_fst).clm_apply continuousAt_snd)).continuousWithinAt
  have eval_pos : ∀ pt ∈ directions, 0 < evalDir pt := by
    intro pt hpt
    apply positive pt.1 hpt.1 pt.2
    have hu : ‖pt.2‖ = 1 := by simpa [mem_sphere, dist_zero_right] using hpt.2
    intro hz
    simp [hz] at hu
  have unit_bound : ∃ lower : ℝ, 0 < lower ∧ ∀ pt ∈ directions, lower ≤ evalDir pt := by
    by_cases hne : directions.Nonempty
    · obtain ⟨pt, hpt, hmin⟩ := dcompact.exists_isMinOn hne eval_reg
      exact ⟨_, eval_pos pt hpt, fun other hother => hmin hother⟩
    · exact ⟨1, zero_lt_one, fun pt hpt => (hne ⟨pt, hpt⟩).elim⟩
  obtain ⟨lower, hlower, hunit⟩ := unit_bound
  refine ⟨lower, max cap 0, hlower, le_max_right .., ?_⟩
  intro time base hb value hv slope hs
  let jet : Jet dim := (base, value, slope)
  let site : ℝ × Jet dim := (time.val, jet)
  have hsite : site ∈ region := ⟨time.property, ball_subset_closedBall hb, abs_le.mp hv,
    by simpa [mem_closedBall, dist_zero_right] using hs⟩
  have hsize : size site ≤ cap := hcap (mem_image_of_mem _ hsite)
  have hreg := regular site hsite
  have slice : ContDiffAt ℝ 1 (fun arg : Jet dim => (time.val, arg)) jet := by fun_prop
  refine ⟨hreg.1.comp (f := fun arg : Jet dim => (time.val, arg)) jet slice,
    hreg.2.comp (f := fun arg : Jet dim => (time.val, arg)) jet slice,
    (le_max_left ..).trans (hsize.trans (le_max_left ..)),
    (le_max_right ..).trans (hsize.trans (le_max_left ..)), ?_⟩
  intro vec
  by_cases hz : vec = 0
  · simp [hz]
  let unit := ‖vec‖⁻¹ • vec
  have hu : unit ∈ sphere (0 : Vec dim) 1 := by simp [unit, mem_sphere, norm_smul, hz]
  have recover : ‖vec‖ • unit = vec := by simp [unit, smul_smul, hz]
  let lin := slopeDerivative (areaFlux time) jet
  have hvu : lower ≤ ⟪unit, lin unit⟫_ℝ := hunit (site, unit) ⟨hsite, hu⟩
  have scaling (factor : ℝ) (arg : Vec dim) : ⟪factor • arg, lin (factor • arg)⟫_ℝ =
      ⟪arg, lin arg⟫_ℝ * factor ^ 2 := by rw [map_smul, real_inner_smul_left, real_inner_smul_right]; ring
  calc lower * ‖vec‖ ^ 2 ≤ ⟪unit, lin unit⟫_ℝ * ‖vec‖ ^ 2 := mul_le_mul_of_nonneg_right hvu (sq_nonneg _)
    _ = ⟪‖vec‖ • unit, lin (‖vec‖ • unit)⟫_ℝ := (scaling _ _).symm
    _ = _ := by rw [recover]

end Cartan.CompactSlopeJetBounds
