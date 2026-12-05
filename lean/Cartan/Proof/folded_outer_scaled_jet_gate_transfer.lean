import Cartan.Spec.folded_outer_scaled_jet_gate_transfer
import Cartan.Lib.FoldedOuterScaledCoefficients
import Cartan.Proof.folded_outer_scaled_jet_gate_transfer.Slope

namespace Cartan.Proof

open Folded SharpContinuation FoldedOuterMeridian

theorem folded_outer_scaled_jet_gate_transfer : Cartan.Spec.folded_outer_scaled_jet_gate_transfer := by
  intro moving dim large param tube rows cap sectionMap buffer height improved cut cutPos
  obtain ⟨bound, boundPos, coefficients⟩ := FoldedOuterScaledCoefficients.bounds large tube rows cap buffer cutPos
  let valueMargin : ℝ := 1 / 2 ^ 23 - 19 / 10 ^ 9
  let slopeMargin : ℝ := 1 / 120000 - 83 / 10 ^ 7
  have valuePos : 0 < valueMargin := by norm_num [valueMargin]
  have slopePos : 0 < slopeMargin := by norm_num [slopeMargin]
  let tolerance := min valueMargin (slopeMargin / (3 * bound))
  have denomPos : 0 < 3 * bound := by positivity
  have tolPos : 0 < tolerance := lt_min valuePos (div_pos slopePos denomPos)
  refine ⟨tolerance, tolPos, ?_⟩
  intro angle values derivatives
  constructor
  · intro time label inTime inLabel
    have error := (values time inTime label inLabel).trans (min_le_left ..)
    have original := improved.1 time label inLabel
    calc
      |angle time label| = |(angle time label - height time label) + height time label| := by rw [sub_add_cancel]
      _ ≤ |angle time label - height time label| + |height time label| := abs_add_le ..
      _ ≤ _ := by dsimp only [valueMargin] at error; linarith only [error, original]
  · intro time label inTime inLabel
    obtain ⟨clockLe, driftLe, invLe⟩ := coefficients time inTime label inLabel
    obtain ⟨radial, angular⟩ := derivatives time inTime label inLabel
    have estimate := OuterScaledJetTransfer.slope_le (sectionMap := sectionMap) boundPos tolPos
      clockLe driftLe invLe radial angular
    have budget : tolerance * (3 * bound) ≤ slopeMargin := (le_div_iff₀ denomPos).mp (min_le_right ..)
    dsimp only [slopeMargin] at budget
    linarith only [estimate, improved.2 time label inLabel, budget]

end Cartan.Proof
