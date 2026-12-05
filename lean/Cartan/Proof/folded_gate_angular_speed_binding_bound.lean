import Cartan.Spec.folded_gate_angular_speed_binding_bound
import Cartan.Lib.BindingSpeedQuotientModel

noncomputable section

open Set Filter Topology
open Function (uncurry)
open scoped ContDiff

namespace Cartan.Proof

open Folded SharpContinuation FoldedCenterPreparation FoldedGateNormalChart FoldedGateSpeedTransfer
  FoldedSpeedRayTransversality BindingSpeedCompactJets BindingSpeedCompactFrame BindingSpeedQuotientModel

theorem folded_gate_angular_speed_binding_bound : Cartan.Spec.folded_gate_angular_speed_binding_bound := by
  intro moving dim large
  cases dim with
  | zero => omega
  | succ size =>
    intro param tube rows cap sectionMap buffer force phase map height sol gate normal signed speed smooth speedSign field _ rep
    have hp : 0 < param := div_pos (by norm_num) (sub_pos.mpr (by exact_mod_cast (show 1 < size+1 by omega)))
    obtain ⟨polar⟩ := cartan_folded_binding_polar_meridian moving param hp tube rows cap buffer
    have models := frames hp tube cap buffer polar
    obtain ⟨centerBound,centerEst⟩ := uniform_center models
    obtain ⟨metricBound,metricEst⟩ := metric_directions buffer hp centerEst
    obtain ⟨poleMem,fixed⟩ := BindingSpeedRadialDivision.pole_facts hp sol (axis := BindingSpeedQuotientModel.axis size) (by simp [Round.axis])
    obtain ⟨coefficient,coeffNe,read⟩ := BindingSpeedRadialDivision.pole_pairing signed poleMem fixed
    obtain ⟨speedQuot,speedReg,speedEq⟩ := BindingSpeedRadialDivision.speed_factor signed.closed poleMem fixed smooth speedSign
    obtain ⟨normalExt,normalReg,_,normalEq⟩ := RoundVar.exists_global_extension
      (signed.closed.2.1.image continuous_subtype_val) signed.closed.2.2 (k := 1) le_rfl signed.unit.1
    let sites : Set Plane := Ici 0 ×ˢ closedLabels
    let jet := fun site : Plane => max |uncurry field site| (if site.2 ∈ chamber then
      √(slopeSq param sectionMap field site.1 site.2) else |uncurry field site|)
    have valid {label : ℝ} (hl : label ∈ closedLabels) : label ∈ labels := ⟨by linarith [hl.1,Real.pi_pos],hl.2⟩
    have contained : MapsTo (graph height) sites inputBox := by
      intro site member
      exact ⟨base_mem member.1 member.2, abs_le.mp (gate.1 site.1 site.2 (valid member.2))⟩
    obtain ⟨bound,est⟩ : ∃ bound : ℝ, ∀ site ∈ sites, jet site ≤ bound := by
      apply compact_bound ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc) sites (graph height) jet contained
      intro arg member
      obtain ⟨frame⟩ := models arg.1 member.1
      obtain ⟨quotient,reg,agrees⟩ := quotient_model hp tube cap buffer sol gate signed rep
        (by exact_mod_cast normalReg) normalEq speedReg speedEq poleMem coeffNe read arg member frame
      obtain ⟨bound,near⟩ := local_jet sol.smoothHeight gate metricEst reg agrees
      refine ⟨bound,near.mono ?_⟩
      intro other nearSite site hit eqn
      obtain ⟨val,slope⟩ := nearSite site hit.1 hit.2 eqn
      exact max_le val (by split <;> first | assumption | exact slope (by assumption))
    refine ⟨bound,?_,?_⟩
    · intro time ht label hl
      have positive (angle : ℝ) (inside : angle ∈ closedLabels) : |field time angle| ≤ bound :=
        (le_max_left ..).trans (est (time,angle) ⟨ht,inside⟩)
      rcases le_total 0 label with nonneg | nonpos
      · exact positive label ⟨nonneg,hl.2⟩
      · have inside : -label ∈ closedLabels := ⟨neg_nonneg.mpr nonpos,neg_le.mp hl.1⟩
        have odd := FoldedSpeedRayReflection.odd hp tube cap buffer sol gate signed speedSign rep time inside
        rw [neg_neg] at odd
        rw [odd,abs_neg]; exact positive _ inside
    · intro time ht label hl
      have atSite := est (time,label) ⟨ht,Ioo_subset_Icc_self hl⟩
      exact (le_max_right ..).trans (by simpa only [jet,if_pos hl] using atSite)

end Cartan.Proof
