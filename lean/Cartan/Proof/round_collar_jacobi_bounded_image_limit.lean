import Cartan.Spec.round_collar_jacobi_bounded_image_limit
import Cartan.Lib.SignedCollarJetSubsequence
import Cartan.Lib.RoundJacobiJetConvergence
import Cartan.Lib.SignedGraphResidualReadout

noncomputable section

open Filter Set Topology

namespace Cartan.Proof

open PhysicalHolderJetBounds

theorem round_collar_jacobi_bounded_image_limit : Cartan.Spec.round_collar_jacobi_bounded_image_limit := by
  intro dim surface regular normal force time collar operator action heights load bounded traceLimit
  obtain ⟨bound, boundHeights⟩ := bounded
  obtain ⟨subseq, height, strict, jets⟩ :=
    SignedCollarJetSubsequence.uniform_section_two_jets collar heights boundHeights
  refine ⟨height, sub_eq_zero.mp ?_⟩
  apply (SignedGraphResidualReadout.section_zero_iff collar (operator height - load)).2
  intro point member
  change collar.rep (operator height) point - collar.rep load point = 0
  apply sub_eq_zero.mpr
  obtain ⟨patch, here⟩ := regular point member
  have jacobiConv := RoundJacobiJetConvergence.jacobi_of_jet_tendsto patch.chart patch.base
    (normal point) (fields := fun index => collar.rep (heights (subseq index))) (field := collar.rep height)
    here.smoothAt (fun index => (contDiffOn_univ.mp (jetBound_norm (heights (subseq index)).val).regular).contDiffAt)
    (contDiffOn_univ.mp (jetBound_norm height.val).regular).contDiffAt
    (jets.tendsto_at (mem_univ (patch.chart patch.base)))
  have valueConv : Tendsto (fun index => collar.rep (heights (subseq index)) point) atTop
      (𝓝 (collar.rep height point)) := (jets.tendsto_at (mem_univ point)).fst_nhds.fst_nhds
  have imageConv : Tendsto (fun index => collar.rep (operator (heights (subseq index))) point) atTop
      (𝓝 (collar.rep (operator height) point)) := by
    simp_rw [fun index => action (heights (subseq index)) point patch here, action height point patch here]
    exact jacobiConv.sub (tendsto_const_nhds.mul (((fderiv ℝ force point).continuous.tendsto _).comp
      (valueConv.smul_const (normal point))))
  exact tendsto_nhds_unique imageConv ((traceLimit point member).comp strict.tendsto_atTop)

end Cartan.Proof
