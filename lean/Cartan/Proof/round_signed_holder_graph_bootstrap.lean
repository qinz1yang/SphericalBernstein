import Cartan.Spec.round_signed_holder_graph_bootstrap
import Cartan.Lib.SignedHolderCutoffRegularity
import Cartan.Lib.NormalGraphAffineJetCoefficients
import Cartan.Lib.QuasilinearHessianRegularity
import Cartan.Lib.NormalTubeCoords

noncomputable section

open Set
open scoped ContDiff

namespace Cartan.Proof

open Round NormalTube SignedNormalHolderChart NormalGraphAffineJetCoefficients
open DivergenceJets (Jet firstJet)

theorem round_signed_holder_graph_bootstrap : Cartan.Spec.round_signed_holder_graph_bootstrap := by
  intro dim surface normal force hypersurface forcing collar
  obtain ⟨radius, tube⟩ := exists_tubeData hypersurface.closed hypersurface.unit
  refine ⟨radius, tube.pos, ?_⟩
  intro next height small equation
  apply SignedHolderCutoffRegularity.rep_smooth_of_smoothAlong collar hypersurface.closed.2.2 height
  intro point patch atPatch
  obtain ⟨_, domain, baseMem, param⟩ := atPatch
  have chart : IsNormalChart (inSpace surface) normal patch.chart domain := ⟨param, tube.sphere, hypersurface.unit⟩
  let value := collar.rep height ∘ patch.chart
  let chartNormal := normal ∘ patch.chart
  let strip := {jet : Jet (dim + 4) | jet.1 ∈ domain ∧ |jet.2.1| < radius}
  have stripOpen : IsOpen strip := (chart.isOpen.preimage continuous_fst).inter
    (isOpen_lt ((continuous_fst.comp continuous_snd).abs) continuous_const)
  have maps : MapsTo (firstJet value) domain strip := by
    intro loc member
    have bounded := PhysicalHolderAmbient.norm_contDiffHolderSpace_apply_le height.val (patch.chart loc)
    exact ⟨member, (show |value loc| ≤ ‖height‖ from bounded).trans_lt small⟩
  have positive (jet : Jet (dim + 4)) (inside : jet ∈ strip) : (coefficient patch.chart chartNormal jet).PosDef := by
    have same : affine jet jet.1 = jet.2.1 := by simp [affine]
    apply chart.graphSymbol_posDef inside.1 ((affine_smooth jet).differentiable (by simp) _)
    exact tube.immersion chart inside.1 (same.symm ▸ inside.2)
  have coeffReg (jet) (inside : jet ∈ strip) := coefficients_smooth (by omega : 0 < dim + 4)
    (chart.contDiffAt_X inside.1) (chart.contDiffAt_N inside.1) (positive jet inside)
  let source := fun jet : Jet (dim + 4) => (1 - (next : ℝ)) *
    force (normalPoint (patch.chart jet.1) (chartNormal jet.1) jet.2.1) - flatTrace patch.chart chartNormal jet
  have sourceReg : ContDiffOn ℝ ∞ source strip := by
    intro jet inside
    have xreg := (chart.contDiffAt_X inside.1).comp jet contDiffAt_fst
    have nreg := (chart.contDiffAt_N inside.1).comp jet contDiffAt_fst
    have hreg : ContDiffAt ℝ ∞ (fun jet : Jet (dim + 4) => jet.2.1) jet := contDiffAt_fst.comp jet contDiffAt_snd
    exact ((contDiffAt_const.mul (forcing.1.contDiffAt.comp jet
      ((hreg.cos.smul xreg).add (hreg.sin.smul nreg)))).sub (coeffReg jet inside).2).contDiffWithinAt
  have initial := SignedHolderCutoffRegularity.rep_comp_localHolder collar height chart.isOpen chart.contDiffOn_X
  have smooth := QuasilinearHessianRegularity.smooth_of_jet_equation (height := value)
    (by omega) chart.isOpen stripOpen (by norm_num) (by norm_num) initial maps
    (fun row col jet inside => ((coeffReg jet inside).1 row col).contDiffWithinAt) sourceReg
    (fun loc member => positive _ (maps member)) (by
      intro loc member
      have diff := trace_decomposition ((chart.contDiffAt_X member).of_le (by simp))
        ((chart.contDiffAt_N member).of_le (by simp)) (initial.1.contDiffAt (chart.isOpen.mem_nhds member))
      have prescribed := equation.2 _ _ (chart.patchAt member)
      exact diff.symm.trans (congrArg (· - flatTrace patch.chart chartNormal (firstJet value loc)) prescribed))
  exact smooth.contDiffAt (chart.isOpen.mem_nhds baseMem)

end Cartan.Proof
