import Cartan.Spec.folded_gate_smooth_limit_height
import Cartan.Spec.folded_gate_height_exp_strip_control
import Cartan.Spec.folded_gate_height_strip_ascoli
import Cartan.Spec.folded_gate_height_range_limit
import Cartan.Spec.folded_gate_sheet_chamber_two_jet
import Cartan.Spec.folded_gate_height_trace_stability

namespace Cartan.Glue

open Filter Topology Folded SharpContinuation FoldedGateSheetLimits FoldedGateHeightLimits

theorem folded_gate_smooth_limit_height : Cartan.Spec.folded_gate_height_exp_strip_control →
    Cartan.Spec.folded_gate_height_strip_ascoli → Cartan.Spec.folded_gate_height_range_limit →
    Cartan.Spec.folded_gate_sheet_chamber_two_jet → Cartan.Spec.folded_gate_height_trace_stability →
    Cartan.Spec.folded_gate_smooth_limit_height := by
  intro control extract ranges recover pass moving dim rows force tolerance large
  dsimp only
  intro tube _cylinder ready buffer states limit gate times sheets map embedding onto
  let sectionMap := roundSection moving rows
  have positive : 0 < parameter dim := by
    have above : (1 : ℝ) < dim := by exact_mod_cast (show 1 < dim by omega)
    exact div_pos (by norm_num) (sub_pos.mpr above)
  have cap : FoldedCenterPreparation.SmoothCapRows (fittedRows moving (parameter dim)) rows :=
    fun band => ⟨(ready.1 band).1, (ready.1 band).2.1⟩
  have forceContinuous : Continuous force := ready.2.2.2.2.1.continuous
  have witnesses (index : ℕ) : ∃ model height,
      Solution dim sectionMap force (states index).1 model height ∧
      ClosedJet (parameter dim) sectionMap height ∧ Set.range model = ((states index).2 : Set _) :=
    gate index
  choose models heights solutions bounds images using witnesses
  have signed (index : ℕ) : SignedContinuous (heights index) :=
    ⟨(solutions index).continuousHeight, (solutions index).odd⟩
  have smooth (index : ℕ) := (solutions index).smoothHeight
  have image (index : ℕ) : graphRange dim sectionMap (heights index) = ((states index).2 : Set _) :=
    (solutions index).image.symm.trans (images index)
  have modulus := control moving rows (parameter dim) positive tube cap buffer heights signed smooth bounds
  obtain ⟨select, height, increasing, signedHeight, values⟩ :=
    extract heights (1 / 2 ^ 23) signed (fun index => (bounds index).1) modulus
  let surfaces := fun index => (states (select index)).2
  let selected := fun index => heights (select index)
  have sheetLimit : SmoothSheetLimit surfaces limit.2 := sheets_subsequence sheets increasing
  have rangeLimit := ranges moving dim rows positive tube cap buffer selected height surfaces limit.2
    (fun index => image (select index)) sheetLimit.1 values
  obtain ⟨regular, jets⟩ := recover moving dim rows positive tube cap buffer selected height surfaces limit.2
    (fun index => signed (select index)) (fun index => smooth (select index))
    (fun index => bounds (select index)) (fun index => image (select index)) sheetLimit signedHeight values rangeLimit
  have closed := closedJet_of_limits (fun index => bounds (select index)) values jets
  have timeLimit : Tendsto (fun index => ((states (select index)).1 : ℝ)) atTop (𝓝 (limit.1 : ℝ)) :=
    (continuous_subtype_val.tendsto limit.1).comp (times.comp increasing.tendsto_atTop)
  have equation := pass moving dim rows positive tube cap buffer force _ _ selected height forceContinuous
    timeLimit (fun index => smooth (select index)) regular closed values jets (fun index => (solutions (select index)).trace)
  exact ⟨height, ⟨embedding, onto.trans rangeLimit.symm, signedHeight.continuousHeight, regular,
    signedHeight.odd, equation⟩, closed⟩

end Cartan.Glue
