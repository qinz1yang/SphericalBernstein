import Cartan.Spec.physical_schauder_chart_linear_data
import Cartan.Spec.physical_schauder_patch_ray_rank
import Cartan.Spec.physical_schauder_flux_mixed_jet_regularity
import Cartan.Spec.physical_schauder_gram_slope_positivity
import Cartan.Spec.schauder_first_jet_divergence_contraction
import Cartan.Spec.schauder_finite_compact_jet_estimates

namespace Cartan.Glue

open PhysicalSchauderAtlas PhysicalSchauderLinearJets

theorem physical_schauder_chart_linear_data :
    Spec.physical_schauder_patch_ray_rank →
    Spec.physical_schauder_flux_mixed_jet_regularity →
    Spec.physical_schauder_gram_slope_positivity →
    Spec.schauder_first_jet_divergence_contraction →
    Spec.schauder_finite_compact_jet_estimates →
    Spec.physical_schauder_chart_linear_data := by
  intro ray mixed positive expand estimates
  intro k center normal tube atlas exponent chartBound hexponent hexponent' hchartBound
  let coef := fun (index : Fin atlas.count) (pair : ℝ × DivergenceJets.Jet (k + 4)) =>
    DivergenceJets.slopeDerivative (flux (atlas.patch index).chart normal pair.1) pair.2
  let data := fun (index : Fin atlas.count) (pair : ℝ × DivergenceJets.Jet (k + 4)) =>
    forcing (flux (atlas.patch index).chart normal pair.1)
      (source (atlas.patch index).chart normal pair.1) pair.2
  have rank (index : Fin atlas.count) (jet : DivergenceJets.Jet (k + 4))
      (hjet : jet ∈ openJets (k + 4)) :=
    (ray k center normal tube (atlas.patch index)).2 jet.1 hjet.1 jet.2.1 hjet.2.1
  have regular (index : Fin atlas.count) :=
    mixed (k + 4) (k + 6) (atlas.patch index).chart normal (atlas.patch index).regular
      (ray k center normal tube (atlas.patch index)).1 (rank index)
  have jetsInside : compactJets (k + 4) chartBound ⊆ openJets (k + 4) := by
    intro jet hjet
    refine ⟨?_, ⟨?_, ?_⟩, Set.mem_univ _⟩
    · exact Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hjet.1)
        (by norm_num : (2 : ℝ) < 3))
    · exact lt_of_lt_of_le (by norm_num [heightCap]) hjet.2.1.1
    · exact lt_of_le_of_lt hjet.2.1.2 (by norm_num [heightCap])
  obtain ⟨lower, upper, bound, hlower, hupper, hbound, uniform⟩ :=
    estimates (k + 4) atlas.count exponent chartBound hexponent hexponent' hchartBound coef data
      (fun index =>
        ⟨(regular index).2.1.mono (fun _ h => ⟨Set.mem_univ _, jetsInside h.2⟩),
         (regular index).2.2.mono (fun _ h => ⟨Set.mem_univ _, jetsInside h.2⟩)⟩)
      (fun index pair h =>
        positive (k + 4) (k + 6) (atlas.patch index).chart normal pair.1 pair.2
          (rank index pair.2 (jetsInside h.2)))
  refine ⟨lower, upper, bound, hlower, hupper, hbound, ?_⟩
  intro index time height hheight hgate
  dsimp only
  intro hjet heqn
  let patch := atlas.patch index
  let graph := height ∘ patch.chart
  have ballInside : ball (k + 4) 2 ⊆ ball (k + 4) 3 := Metric.ball_subset_ball (by norm_num)
  have heightSmall (point : Vec (k + 4)) (hp : point ∈ ball (k + 4) 2) :
      |graph point| ≤ heightCap := by
    obtain ⟨region, _, himage⟩ := patch.image
    have hcarrier : patch.chart point ∈ PhysicalDistanceSchauder.centerSet k center := by
      have hin : patch.chart point ∈ patch.chart '' ball (k + 4) 3 := ⟨point, ballInside hp, rfl⟩
      rw [himage] at hin
      exact hin.1
    have h := hgate (patch.chart point) hcarrier
    change |height (patch.chart point)| ≤ (1 : ℝ) / 320000
    linarith
  obtain ⟨inside, heightBound, symmetric, elliptic, coefBound, rhsBound⟩ :=
    uniform index time graph heightSmall hjet
  have graphRegular (point : Vec (k + 4)) (hp : point ∈ ball (k + 4) 2) :
      ContDiffAt ℝ 2 graph point :=
    hheight.contDiffAt.comp point
      ((patch.regular.contDiffAt (Metric.isOpen_ball.mem_nhds (ballInside hp))).of_le (by decide))
  refine ⟨fun point => data index (↑time, DivergenceJets.firstJet graph point),
    ⟨fun point hp => (graphRegular point hp).contDiffWithinAt, symmetric, elliptic, ?_⟩,
    heightBound, coefBound, rhsBound⟩
  intro point hp
  exact expand (k + 4) (flux patch.chart normal time) (source patch.chart normal time) graph point
    (graphRegular point hp) ((regular index).1 time _ (jetsInside (inside point hp).2)) (heqn point hp)

end Cartan.Glue
