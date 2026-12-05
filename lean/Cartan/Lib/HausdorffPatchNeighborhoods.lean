import Cartan.Spec.round_patch_hausdorff_area_formula
import Cartan.Lib.AngularAreaRegularity
import Cartan.Lib.EmbeddedPatchGerms

noncomputable section

open Set Filter Topology Metric MeasureTheory Cartan.Round Cartan.EmbeddedPatchGerms
open scoped ContDiff InnerProductSpace

namespace Cartan.HausdorffPatchNeighborhoods

variable {dim amb : ℕ}

theorem density_continuousAt {chart : Space dim → Space amb} {base : Space dim}
    (smooth : ContDiffAt ℝ ∞ chart base) : ContinuousAt (Axial.areaElement chart) base := by
  have cont (idx : Fin dim) : ContDiffAt ℝ ∞ (fun coord => first chart coord idx) base :=
    (smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  exact (Angular.contDiffAt_coordinateDet (fun row col => (cont row).inner ℝ (cont col))).continuousAt.sqrt

theorem local_mass (formula : Spec.round_patch_hausdorff_area_formula) {k : ℕ}
    {surface : Set (Space (k + 6))} {patch : Patch (k + 4) (k + 6)} {point : Space (k + 6)}
    (atPatch : patch.At surface point) :
    (μH[(k : ℝ) + 4]).FiniteAtFilter (𝓝[surface] point) ∧
    ∀ region ∈ 𝓝[surface] point, 0 < μH[(k : ℝ) + 4] region := by
  obtain ⟨normalization, normPos, law⟩ := formula k
  obtain ⟨rfl, domain, inside, param⟩ := atPatch
  let density := fun coord => normalization * Axial.areaElement patch.chart coord
  have cont : ContinuousAt density patch.base := continuousAt_const.mul
    (density_continuousAt (param.2.1.contDiffAt (param.1.mem_nhds inside)))
  have pos : 0 < density patch.base := mul_pos normPos (Real.sqrt_pos_of_pos
    (Angular.metric_det_pos (param.2.2.1 _ inside)))
  have nearDomain : ∀ᶠ coord in 𝓝 patch.base, coord ∈ domain := param.1.mem_nhds inside
  constructor
  · let upper := density patch.base + 1
    have near : ∀ᶠ coord in 𝓝 patch.base, density coord < upper := cont.eventually_lt_const (by dsimp [upper]; linarith)
    obtain ⟨radius, radPos, sub⟩ := Metric.mem_nhds_iff.mp (nearDomain.and near)
    let piece := ball patch.base radius
    refine ⟨patch.chart '' piece, chart_image_mem param inside (ball_mem_nhds _ radPos), ?_⟩
    rw [law surface patch.chart domain param piece measurableSet_ball (fun coord hc => (sub hc).1)]
    calc
      _ ≤ ∫⁻ _ in piece, ENNReal.ofReal upper ∂volume :=
        setLIntegral_mono' measurableSet_ball (fun coord hc => ENNReal.ofReal_le_ofReal (sub hc).2.le)
      _ < ⊤ := by
        rw [setLIntegral_const]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_ball_lt_top (μ := volume))
  · intro region regionNear
    have nearRegion := (chart_tendstoWithin param inside) regionNear
    let lower := density patch.base / 2
    have lowerPos : 0 < lower := half_pos pos
    have near : ∀ᶠ coord in 𝓝 patch.base, lower < density coord := cont.eventually_const_lt (half_lt_self pos)
    obtain ⟨radius, radPos, sub⟩ := Metric.mem_nhds_iff.mp (nearDomain.and (near.and nearRegion))
    let piece := ball patch.base radius
    have leMass : μH[(k : ℝ) + 4] (patch.chart '' piece) ≤ μH[(k : ℝ) + 4] region :=
      measure_mono (Set.image_subset_iff.mpr (fun coord hc => (sub hc).2.2))
    apply lt_of_lt_of_le _ leMass
    rw [law surface patch.chart domain param piece measurableSet_ball (fun coord hc => (sub hc).1)]
    calc
      0 < ∫⁻ _ in piece, ENNReal.ofReal lower ∂volume := by
        rw [setLIntegral_const]
        exact pos_iff_ne_zero.mpr (mul_ne_zero (ENNReal.ofReal_pos.mpr lowerPos).ne' (measure_ball_pos volume _ radPos).ne')
      _ ≤ _ := setLIntegral_mono' measurableSet_ball (fun coord hc => ENNReal.ofReal_le_ofReal (sub hc).2.1.le)

theorem compact_mass_lt_top (formula : Spec.round_patch_hausdorff_area_formula) {k : ℕ}
    {surface : Set (Space (k + 6))} (compact : IsCompact surface) (reg : Regular (k + 4) surface) :
    μH[(k : ℝ) + 4] surface < ⊤ := by
  apply compact.measure_lt_top_of_nhdsWithin
  intro point inside
  obtain ⟨patch, atPatch⟩ := reg point inside
  exact (local_mass formula atPatch).1

end Cartan.HausdorffPatchNeighborhoods
