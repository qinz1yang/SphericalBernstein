import Cartan.Defs
import Cartan.Spec.folded_contact_euler_normal_speed
import Cartan.Spec.folded_parallel_signed_speed_density

namespace Cartan.Spec

/-- The Euler and transverse-speed identities give a single sign on the entire open chamber. At every height in the closed gate this sign converts an amplitude derivative of the parallel-weighted physical trace into the Euler trace derivative. -/
def folded_chamber_oriented_euler_rate : Prop :=
  Cartan.Spec.folded_contact_euler_normal_speed → Cartan.Spec.folded_parallel_signed_speed_density → ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → ∀ rows : Cartan.Folded.BandRows, Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows moving param) rows → let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∃ orientation : ℝ, |orientation| = 1 ∧ ∀ height speed : Cartan.Field ℝ, Cartan.SharpContinuation.ChamberSmooth height → Cartan.SharpContinuation.ChamberSmooth speed → ∀ logq label : ℝ, label ∈ Set.Ioo (0 : ℝ) (Real.pi / 6) → |height logq label| ≤ 1 / 2 ^ 23 → let path := fun amp : ℝ => height + amp • speed; ∀ rate : ℝ, HasDerivAt (fun amp : ℝ => Cartan.FoldedContactNormalVariation.parallelWeight param sectionMap logq label (path amp logq label) * Cartan.FoldedContactNormalVariation.graphTrace dim sectionMap (path amp) logq label) rate 0 → HasDerivAt (fun amp : ℝ => Cartan.contactTrace (Cartan.Folded.sectionSlice sectionMap) param (path amp) logq label) (orientation * rate) 0

end Cartan.Spec
