import Cartan.Spec.binding_disk_graph_sheet_window
import Cartan.Proof.binding_disk_graph_sheet_window.Estimates
import Cartan.Proof.binding_disk_graph_sheet_window.Presents

noncomputable section

open Set Metric Filter

namespace Cartan.Proof

open BindingSheetFrame

theorem binding_disk_graph_sheet_window : Cartan.Spec.binding_disk_graph_sheet_window := by
  intro dim surfaces heights radius slab dimPos radPos radSmall slabPos slabSmall graphs smooth bounds point binding
  cases dim with
  | zero => omega
  | succ rank =>
    obtain ⟨turn, center⟩ := binding_frame point binding
    have regular := chart_estimates turn radPos radSmall slabSmall surfaces heights graphs smooth bounds
    refine ⟨window turn (radius / 8) slab, fun index => chart turn (radius / 8) (heights index), ?_,
      Eventually.of_forall (fun index => presents turn radPos radSmall slabPos slabSmall (graphs index)
        (regular.smooth index)), ?_⟩
    · change ‖(read turn point.val).1‖ < radius / 8 ∧ 0 < (read turn point.val).2.1 ∧
        |(read turn point.val).2.2| < slab
      rw [center]
      simpa using And.intro (show (0 : ℝ) < radius / 8 by positivity) (And.intro (zero_lt_one (α := ℝ)) slabPos)
    · intro order
      obtain ⟨bound, upper⟩ := regular.bounds order
      exact ⟨bound, Eventually.of_forall upper⟩

end Cartan.Proof
