import Cartan.Lib.AngularChartWeightSmooth
import Cartan.Lib.AngularPatchDescent

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Cartan.AngularSurfaceDensityModels

open Cartan.Round Cartan.Axial Cartan.Angular Cartan.NormalTube
open Cartan.AngularChartIncrement Cartan.AngularPatchDescent Cartan.AngularChartWeightSmooth

variable {surface : Set (Cartan.Sphere 6)} {normal : Space 7 → Space 7} {speed : Space 7 → ℝ}

def position (point : surface) : Space 7 := point.val.val

def density (scale : ℝ) (surface : Set (Cartan.Sphere 6)) (normal : Space 7 → Space 7)
    (speed : Space 7 → ℝ) (q : ℝ × surface) :=
  chosenIncrement scale (move normal speed q.1) (inSpace surface) (position q.2)

theorem increment_off_support {point : Space 7} (member : point ∈ inSpace surface)
    (regular : Regular 5 (inSpace surface))
    (outside : point ∉ closure (Function.support speed ∩ inSpace surface)) (normal : Space 7 → Space 7)
    (scale time : ℝ) : chosenIncrement scale (move normal speed time) (inSpace surface) point = 0 := by
  let patch := Round.patchAt 5 (inSpace surface) point
  obtain ⟨atPoint, domain, inside, param⟩ := chosen_at regular member
  change patch.chart patch.base = point at atPoint
  obtain ⟨domainOpen, smooth, _, _, region, _, image⟩ := param
  have near : ∀ᶠ base in 𝓝 patch.base, patch.chart base ∉ closure (Function.support speed ∩ inSpace surface) :=
    (smooth.contDiffAt (domainOpen.mem_nhds inside)).continuousAt
      (isClosed_closure.isOpen_compl.mem_nhds (by change patch.chart patch.base ∉ _; rwa [atPoint]))
  have agree : move normal speed time ∘ patch.chart =ᶠ[𝓝 patch.base] patch.chart := by
    filter_upwards [near, domainOpen.mem_nhds inside] with base hb hdom
    have belongs := mem_image_of_mem patch.chart hdom
    rw [image] at belongs
    have zero : speed (patch.chart base) = 0 := by
      by_contra nz; exact hb (subset_closure ⟨nz, belongs.1⟩)
    simp [Function.comp_apply, move, zero, move_zero_angle]
  change (weightedElement scale (move normal speed time ∘ patch.chart) patch.base - weightedElement scale patch.chart patch.base) /
    areaElement patch.chart patch.base = 0
  rw [weightedElement_congr_germ agree]; simp

theorem density_local_model (regular : Reflected surface normal) (test : InteriorTest surface normal speed)
    {scale : ℝ} (nonneg : 0 ≤ scale) (point : surface) :
    ∃ field : ℝ × Space 7 → ℝ, ContDiffAt ℝ 2 field (0, position point) ∧
      density scale surface normal speed =ᶠ[𝓝 (0, point)] fun q => field (q.1, position q.2) := by
  have posCont : Continuous (position (surface := surface)) := continuous_subtype_val.comp continuous_subtype_val
  have onSurface (p : surface) : position p ∈ inSpace surface := ⟨p.val, p.property, rfl⟩
  have cont : Continuous (fun q : ℝ × surface => position q.2) := posCont.comp continuous_snd
  by_cases active : position point ∈ closure (Function.support speed ∩ inSpace surface)
  · obtain ⟨model, atPoint⟩ := exists_tubeChart (fun _ hp => sphere_of_mem hp) regular.2.1 regular.1 (onSurface point)
    let coord := AngularPatchDescent.coordinates model
    have baseInside : model.y ∈ Metric.ball model.y model.ε := Metric.mem_ball_self model.ε_pos
    have center : coord (position point) = model.y := by rw [← atPoint]; exact coordinates_chart model baseInside
    have coSmooth : ContDiffAt ℝ ∞ coord (position point) := by rw [← atPoint]; exact coordinates_smooth model baseInside
    obtain ⟨height, proj⟩ := test.2 point.val point.property active
    have heightAt : axial (model.X model.y) ∈ Ioo 0 1 := by rw [atPoint]; exact height.2
    have projAt : 0 < ‖sliceProjection normal (model.X model.y)‖ := by rw [atPoint]; exact proj
    let coords := fun q : ℝ × Space 7 => (q.1, coord q.2)
    let chartDensity := fun q : Parameter 5 => increment scale (move normal speed q.1) model.X q.2
    have modelSmooth : ContDiffAt ℝ ∞ chartDensity (0, model.y) :=
      smooth_increment model.chart test.1 model.hy heightAt projAt nonneg
    have coordsSmooth : ContDiffAt ℝ ∞ coords (0, position point) :=
      (contDiffAt_fst (p := ((0 : ℝ), position point))).prodMk
        (ContDiffAt.comp (g := coord) (f := (Prod.snd : ℝ × Space 7 → Space 7))
          ((0 : ℝ), position point) coSmooth contDiffAt_snd)
    have coordCenter : coords (0, position point) = (0, model.y) := Prod.ext rfl center
    have modelAt : ContDiffAt ℝ ∞ chartDensity (coords (0, position point)) := by rwa [coordCenter]
    refine ⟨chartDensity ∘ coords, (modelAt.comp _ coordsSmooth).of_le (by decide), ?_⟩
    let lift := fun q : ℝ × surface => (q.1, coord (position q.2))
    have liftCont : ContinuousAt lift (0, point) := continuousAt_fst.prodMk
      (ContinuousAt.comp (g := coord) (f := fun q : ℝ × surface => position q.2)
        (x := (0, point)) coSmooth.continuousAt cont.continuousAt)
    have liftTends : Tendsto lift (𝓝 (0, point)) (𝓝 (0, model.y)) := by
      rw [← coordCenter]; exact liftCont
    let field : Family 5 := fun q => move normal speed q.1 (model.X q.2)
    have smoothField : ContDiffAt ℝ ∞ field (0, model.y) := smooth_move model.chart test.1 model.hy heightAt projAt 0
    have localDiff : ∀ᶠ q in 𝓝 (0, point), DifferentiableAt ℝ field (lift q) :=
      liftTends (((smoothField.of_le (show 1 ≤ (∞ : ℕ∞ω) by decide)).eventually (by decide)).mono
        fun _ hs => hs.differentiableAt (by decide))
    have near : ∀ᶠ q : ℝ × surface in 𝓝 (0, point), position q.2 ∈ Metric.ball (model.X model.y) model.η :=
      cont.continuousAt (x := (0, point)) (Metric.isOpen_ball.mem_nhds (by rw [atPoint]; exact Metric.mem_ball_self model.η_pos))
    filter_upwards [localDiff, near] with q hd hn
    apply chosenIncrement_eq_chart model regular.1 (onSurface q.2) hn
    exact hd.comp (coord (position q.2)) (differentiableAt_const q.1 |>.prodMk differentiableAt_id)
  · refine ⟨fun _ => 0, contDiffAt_const, ?_⟩
    have hcompl : (closure (Function.support speed ∩ inSpace surface))ᶜ ∈ 𝓝 (position point) :=
      isClosed_closure.isOpen_compl.mem_nhds active
    have near : ∀ᶠ q : ℝ × surface in 𝓝 (0, point), position q.2 ∉ closure (Function.support speed ∩ inSpace surface) :=
      cont.continuousAt (x := (0, point)) hcompl
    exact near.mono fun q hq => increment_off_support (onSurface q.2) regular.1 hq normal scale q.1

end Cartan.AngularSurfaceDensityModels
