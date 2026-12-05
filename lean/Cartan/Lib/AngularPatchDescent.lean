import Cartan.Lib.AngularChartIncrement
import Cartan.Lib.NormalTubeCoords

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Cartan.AngularPatchDescent

open Cartan.Round Cartan.NormalTube Cartan.AngularChartIncrement

variable {dim amb : ℕ} {surface : Set (Space (dim + 2))}
  {normal : Space (dim + 2) → Space (dim + 2)}

theorem chosen_at {carrier : Set (Space amb)} (regular : Regular dim carrier)
    {point : Space amb} (hp : point ∈ carrier) : (Round.patchAt dim carrier point).At carrier point := by
  simpa only [Round.patchAt, dif_pos (regular point hp)] using (regular point hp).choose_spec

def coordinates (model : TubeChart surface normal) (point : Space (dim + 2)) := (model.G point).1

theorem coordinates_chart (model : TubeChart surface normal) {base : Space dim}
    (inside : base ∈ Metric.ball model.y model.ε) : coordinates model (model.X base) = base := by
  have hb : (base, (0 : ℝ), (1 : ℝ)) ∈ chartBox model.y model.ε :=
    ⟨inside, Metric.mem_ball_self model.ε_pos, Metric.mem_ball_self model.ε_pos⟩
  simpa [coordinates, tubeMap, normalPoint] using congrArg Prod.fst (model.left_inv _ hb)

theorem coordinates_near (model : TubeChart surface normal) {point : Space (dim + 2)}
    (member : point ∈ surface) (near : point ∈ Metric.ball (model.X model.y) model.η) :
    coordinates model point ∈ Metric.ball model.y model.ε ∧ model.X (coordinates model point) = point := by
  obtain ⟨base, inside, rfl⟩ := model.cover point member near
  rw [coordinates_chart model inside]; exact ⟨inside, rfl⟩

theorem coordinates_smooth (model : TubeChart surface normal) {base : Space dim}
    (inside : base ∈ Metric.ball model.y model.ε) : ContDiffAt ℝ ∞ (coordinates model) (model.X base) := by
  have boxOpen : IsOpen (chartBox model.y model.ε) := Metric.isOpen_ball.prod (Metric.isOpen_ball.prod Metric.isOpen_ball)
  have imageOpen := model.img_open _ Subset.rfl boxOpen
  have pos : model.X base ∈ tubeMap normal model.X '' chartBox model.y model.ε := by
    refine ⟨(base, 0, 1), ⟨inside, Metric.mem_ball_self model.ε_pos, Metric.mem_ball_self model.ε_pos⟩, ?_⟩
    simp [tubeMap, normalPoint]
  exact (model.smooth.contDiffAt (imageOpen.mem_nhds pos)).fst

def chosenIncrement (scale : ℝ) (deform : Space 7 → Space 7) (carrier : Set (Space 7)) (point : Space 7) :=
  let patch := Round.patchAt 5 carrier point
  increment scale deform patch.chart patch.base

theorem chosenIncrement_eq_chart {carrier : Set (Space 7)} {unitNormal : Space 7 → Space 7}
    (model : TubeChart carrier unitNormal) (regular : Regular 5 carrier) {point : Space 7}
    (member : point ∈ carrier) (near : point ∈ Metric.ball (model.X model.y) model.η)
    {deform : Space 7 → Space 7} (smooth : DifferentiableAt ℝ (deform ∘ model.X) (coordinates model point))
    (scale : ℝ) : chosenIncrement scale deform carrier point = increment scale deform model.X (coordinates model point) := by
  let chosen := Round.patchAt 5 carrier point
  obtain ⟨atPoint, domain, inside, param⟩ := chosen_at regular member
  change chosen.chart chosen.base = point at atPoint
  have chart : IsNormalChart carrier unitNormal chosen.chart domain := ⟨param, model.chart.sphere, model.chart.unit⟩
  let transition := coordinates model ∘ chosen.chart
  have coordAt : transition chosen.base = coordinates model point := congrArg (coordinates model) atPoint
  obtain ⟨coordinateIn, back⟩ := coordinates_near model member near
  have coordSmooth := coordinates_smooth model coordinateIn
  rw [back, ← atPoint] at coordSmooth
  have localNear : ∀ᶠ base in 𝓝 chosen.base, chosen.chart base ∈ Metric.ball (model.X model.y) model.η :=
    (chart.diffX inside).continuousAt (Metric.isOpen_ball.mem_nhds (by rw [atPoint]; exact near))
  have agree : chosen.chart =ᶠ[𝓝 chosen.base] model.X ∘ transition := by
    filter_upwards [localNear, chart.eventually_mem inside] with base hb hdom
    exact (coordinates_near model (chart.mem hdom) hb).2.symm
  change increment scale deform chosen.chart chosen.base = _
  rw [← coordAt]
  apply increment_of_transition agree (coordSmooth.differentiableAt (by decide) |>.comp _ (chart.diffX inside))
  · rw [coordAt]; exact model.chart.diffX (model.ball_sub coordinateIn)
  · exact chart.injective_fderiv inside
  · rwa [coordAt]

end Cartan.AngularPatchDescent
