import Cartan.Spec.closed_submanifold_integrated_bochner
import Cartan.Spec.smooth_immersion_bochner_balance
import Cartan.Spec.c2_immersion_bochner_balance
import Cartan.Spec.bochner_chart_area_transport
import Cartan.Spec.closed_bochner_partition_balance
import Cartan.Spec.bochner_reaction_flux_bound
import Cartan.Spec.bochner_area_comparison

namespace Cartan.Glue

theorem closed_submanifold_integrated_bochner :
    Cartan.Spec.smooth_immersion_bochner_balance → Cartan.Spec.c2_immersion_bochner_balance →
    Cartan.Spec.bochner_chart_area_transport → Cartan.Spec.closed_bochner_partition_balance →
    Cartan.Spec.bochner_reaction_flux_bound → Cartan.Spec.bochner_area_comparison →
    Cartan.Spec.closed_submanifold_integrated_bochner := by
  intro smoothBalance extendBalance transport assemble estimate compare
  intro amb half surface distance energy scale trace drift scaleNonneg driftNonneg charts
    distanceSmooth energyEq laplace gauss
  apply compare amb half surface distance energy scale trace _ _ charts distanceSmooth energyEq
  · apply assemble amb half surface distance scale trace charts
    intro point member
    obtain ⟨domain, target, chart, inside, param⟩ := charts.2.exists_localParametrization member
    refine ⟨target, param.isOpen_target, inside, ?_⟩
    apply transport amb half surface domain target chart distance scale trace charts param distanceSmooth
    apply extendBalance smoothBalance (2 * half) amb domain chart (distance ∘ chart) scale trace
      param.isOpen_source param.contDiffOn (fun _ member => param.injective_fderiv member)
    exact (distanceSmooth.of_le (by decide)).comp_contDiffOn param.contDiffOn
  · intro test _ nonneg
    exact estimate amb surface distance test scale trace drift scaleNonneg driftNonneg laplace gauss nonneg

end Cartan.Glue
