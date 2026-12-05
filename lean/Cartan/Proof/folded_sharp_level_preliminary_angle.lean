import Cartan.Spec.folded_sharp_level_preliminary_angle
import Cartan.Lib.FoldedLevelSignedRayAngle
import Cartan.Lib.FoldedHessianPreparedCoefficients
import Cartan.Proof.cartan_folded_smoothed_slice_buffer

namespace Cartan.Proof

open Folded SharpContinuation FoldedCenterPreparation FoldedLevelAngleClosure

theorem folded_sharp_level_preliminary_angle : Cartan.Spec.folded_sharp_level_preliminary_angle := by
  intro moving dim dimension
  dsimp only
  intro tube cylinder
  let param := parameter dim
  have hp : 0 < param := by
    have size : (8:ℝ) ≤ (dim:ℝ) := by exact_mod_cast dimension
    exact div_pos (by norm_num) (by linarith : 0 < (dim:ℝ) - 1)
  obtain ⟨cutoff,positive,atRows⟩ := cartan_folded_smoothed_slice_buffer moving dim dimension tube
  have buffer : FineCenters moving dim (fun rows _ => SectionBuffer (roundSection moving rows)) := by
    refine ⟨cutoff,positive,?_⟩
    intro rows force ready
    exact atRows rows (fun band => ⟨(ready.1 band).1,(ready.1 band).2.1⟩) (fun band => (ready.1 band).2.2)
  have coefficients := FoldedHessianPreparedCoefficients.prepared_coefficients moving dim dimension tube cylinder 1 (by norm_num)
  obtain ⟨cut,pos,both⟩ := buffer.and coefficients
  refine ⟨cut,pos,?_⟩
  intro rows force ready height odd jet graph presentation bound heightBound point member
  obtain ⟨buffered,_,_,_,budget⟩ := both rows force ready
  have rayBound := FoldedLevelSignedRayAngle.ray_discrepancy hp tube (fun band => (ready.1 band).1) buffered budget presentation odd jet
  have angle := angle_of_discrepancy member (discrepancy_on_carrier presentation jet rayBound member)
  exact ⟨angle.1,distance_bound presentation jet heightBound member,angle.2⟩

end Cartan.Proof
