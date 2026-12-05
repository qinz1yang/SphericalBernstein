import Cartan.Lib.FoldedGateSpeedTransfer

noncomputable section

namespace Cartan.FoldedGateAxialSpeedSamples

open Folded FoldedLogMeridianModel SharpContinuation

def radiusBox : Set (ℝ × ℝ) := Set.prod (Set.Ioc (0 : ℝ) 1) labels

theorem radiusBox_bounded : Bornology.IsBounded radiusBox := by
  have compact : IsCompact (Set.prod (Set.Icc (0 : ℝ) 1) labels) :=
    isCompact_Icc.prod isCompact_Icc
  exact compact.isBounded.subset fun _ member => ⟨⟨member.1.1.le, member.1.2⟩, member.2⟩

def meridianRay (param : ℝ) (sectionMap : Field (Vec 4)) (site : ℝ × ℝ) (angle : ℝ) : Vec 4 :=
  model param sectionMap (fun _ _ => angle) (Real.log site.1) site.2

def rayJet {dim : ℕ} (sectionMap : Field (Vec 4)) (height : Field ℝ) (axis : Vec dim)
    (site : ℝ × ℝ) : Vec (dim + 6) × Vec (dim + 6) :=
  let logq := Real.log site.1
  let param := parameter dim
  (meridianPoint axis (model param sectionMap height logq site.2),
    deriv (fun angle => meridianPoint axis (meridianRay param sectionMap site angle)) (height logq site.2))

def meridianPairing (param : ℝ) (sectionMap : Field (Vec 4)) (height : Field ℝ)
    (site : ℝ × ℝ) : ℝ :=
  let logq := Real.log site.1
  inner ℝ (deriv (meridianRay param sectionMap site) (height logq site.2))
    (compactNormal (physicalAngularGraph param sectionMap height) (sectionBeta sectionMap logq site.2) site.2)

end Cartan.FoldedGateAxialSpeedSamples
