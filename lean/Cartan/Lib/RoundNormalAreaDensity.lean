import Cartan.Lib.RoundNormalAreaCoordinates
import Cartan.Lib.RoundNormalAreaElement

noncomputable section

open Set Filter Topology Cartan.Round Cartan.NormalTube Cartan.Axial
open scoped ContDiff

namespace Cartan.RoundAreaTransport

variable {dim : ℕ} {carrier : Set (Space (dim + 2))}
  {normal deform : Space (dim + 2) → Space (dim + 2)}

def areaRatio (dim : ℕ) (carrier : Set (Space (dim + 2)))
    (deform : Space (dim + 2) → Space (dim + 2)) (point : Space (dim + 2)) : ℝ :=
  let patch := patchAt dim carrier point
  areaElement (deform ∘ patch.chart) patch.base / areaElement patch.chart patch.base

theorem areaRatio_nonneg (point : Space (dim + 2)) : 0 ≤ areaRatio dim carrier deform point :=
  div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem areaRatio_on_chart {chart : Space dim → Space (dim + 2)} {dom : Set (Space dim)}
    (hc : IsNormalChart carrier normal chart dom) (hdeform : SmoothAlong dim carrier deform)
    {base : Space dim} (hb : base ∈ dom) :
    areaRatio dim carrier deform (chart base) = areaElement (deform ∘ chart) base / areaElement chart base := by
  classical
  let chosen := patchAt dim carrier (chart base)
  have hchosen : chosen.At carrier (chart base) := by
    have hex : ∃ patch : Patch dim (dim + 2), patch.At carrier (chart base) := ⟨_, hc.patchAt hb⟩
    simpa [chosen, patchAt, hex] using hex.choose_spec
  obtain ⟨heq, srcDom, hsrc, hparam⟩ := hchosen
  have ho : IsNormalChart carrier normal chosen.chart srcDom := ⟨hparam, hc.sphere, hc.unit⟩
  obtain ⟨coord, hs, hbase, hcomp⟩ := chartTransition hc hb ho hsrc heq
  have hcoord := hs.differentiableAt (by simp)
  have hchart := hc.diffX hb
  have hmoved := (hc.contDiffAt_comp hdeform hb).differentiableAt (by simp)
  rw [← hbase] at hchart hmoved
  have hdenom := (areaElement_congr hcomp.symm).trans (areaElement_comp hchart hcoord)
  have hmoveEq : (deform ∘ chosen.chart) =ᶠ[𝓝 chosen.base] (deform ∘ chart) ∘ coord :=
    hcomp.mono fun _ he => congrArg deform he.symm
  have hnum := (areaElement_congr hmoveEq).trans (areaElement_comp hmoved hcoord)
  rw [hbase] at hdenom hnum
  have hne : areaElement coord chosen.base ≠ 0 := by
    intro hz
    have hpos := areaElement_pos (ho.injective_fderiv hsrc)
    rw [hdenom, hz, mul_zero] at hpos
    exact lt_irrefl _ hpos
  change areaElement (deform ∘ chosen.chart) chosen.base / areaElement chosen.chart chosen.base = _
  rw [hnum, hdenom, mul_div_mul_right _ _ hne]

theorem continuousOn_areaRatio (hreg : Regular dim carrier) (hsphere : ∀ point ∈ carrier, ‖point‖ = 1)
    (hunit : UnitNormal dim carrier normal) (hdeform : SmoothAlong dim carrier deform) :
    ContinuousOn (areaRatio dim carrier deform) carrier := by
  apply continuousOn_of_chartwise hreg hsphere hunit
  rintro patch ⟨_, dom, hb, hparam⟩
  have hc : IsNormalChart carrier normal patch.chart dom := ⟨hparam, hsphere, hunit⟩
  have hlocal := (continuousAt_areaElement (hc.contDiffAt_comp hdeform hb)).div
    (continuousAt_areaElement (hc.contDiffAt_X hb)) (areaElement_pos (hc.injective_fderiv hb)).ne'
  apply hlocal.congr_of_eventuallyEq
  filter_upwards [hc.eventually_mem hb] with base hbase
  exact areaRatio_on_chart hc hdeform hbase

end Cartan.RoundAreaTransport
