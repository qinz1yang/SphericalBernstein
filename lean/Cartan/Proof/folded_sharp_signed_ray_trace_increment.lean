import Cartan.Spec.folded_sharp_signed_ray_trace_increment
import Cartan.Proof.cartan_folded_smoothed_slice_buffer
import Cartan.Lib.FoldedSignedParallelTraceValue
import Cartan.Lib.FoldedSignedTraceIncrementClosure

noncomputable section

open Set
open scoped ContDiff

namespace Cartan.Proof

theorem folded_sharp_signed_ray_trace_increment : Cartan.Spec.folded_sharp_signed_ray_trace_increment := by
  intro moving dim dimension param tube _
  have positive : 0 < param := by
    have large : (1:ℝ) < (dim:ℝ) := by exact_mod_cast (show 1 < dim by omega)
    exact div_pos (by norm_num) (sub_pos.mpr large)
  obtain ⟨cutoff,cutoffPos,fine⟩ := cartan_folded_smoothed_slice_buffer moving dim dimension tube
  refine ⟨cutoff,cutoffPos,?_⟩
  intro rows force ready sectionMap height graph pres quotient differentiable level logq label valid angle small rot time clock
  have smooth : ∀ band, ContDiff ℝ ∞ (rows band) := fun band => (ready.1 band).1
  have buffer := fine rows (fun band => ⟨smooth band,(ready.1 band).2.1⟩) (fun band => (ready.1 band).2.2)
  apply FoldedSignedTraceIncrementClosure.close_labels tube smooth buffer pres differentiable.continuousOn small rot clock _ label valid
  intro arg inside
  have interior : arg ∈ FoldedSignedTraceRegularFrame.interior := abs_lt.mp inside.2
  rw [level logq arg inside angle small rot time clock]
  exact FoldedSignedParallelTraceValue.increment pres positive buffer (fun xx _ hz =>
    FoldedSignedTraceRegularFrame.frame_at tube smooth buffer xx hz) interior small rot clock

end Cartan.Proof
