import Cartan.Lib.FoldedSpeedRayTransversality
import Cartan.Lib.PhysicalFrameOrbitTransport

noncomputable section

open Set Function Real
open scoped InnerProductSpace

namespace Cartan.FoldedSpeedRayReflection

open Folded SharpContinuation FoldedCenterPreparation FoldedSpeedRayTransversality FoldedLogMeridianModel
  FoldedGateNormalChart FoldedGateSpeedTransfer

set_option maxRecDepth 4000
set_option maxHeartbeats 900000

theorem ray_derivative {size : ℕ} (sectionMap : Field (Vec 4)) (site : ℝ × ℝ) (amount : ℝ) :
    HasDerivAt (physicalRay (size := size) sectionMap site)
      (placement size (FoldedLogMeridianModel.insert (FoldedLogMeridianWeights.radius (parameter (size+1)) site.1 •
        parallelSlice (sectionSlice sectionMap) site.1 site.2 (amount+π/2),0))) amount := by
  let points := sectionSlice sectionMap
  let param := parameter (size+1)
  have turn := ((Real.hasDerivAt_cos amount).smul_const (points site.1 site.2)).add
    ((Real.hasDerivAt_sin amount).smul_const (sliceNormal points site.1 site.2))
  have packed := FoldedLogMeridianModel.insert.hasFDerivAt.comp_hasDerivAt amount
    ((turn.const_smul (FoldedLogMeridianWeights.radius param site.1)).prodMk (hasDerivAt_const amount (FoldedLogMeridianWeights.axis param site.1)))
  simpa only [parallelSlice,Real.cos_add_pi_div_two,Real.sin_add_pi_div_two] using!
    (placement size).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt amount packed

theorem rep_at {size : ℕ} {sectionMap : Field (Vec 4)} {height : Field ℝ} {normal speed angular}
    (rep : Represents (size+1) sectionMap height normal speed angular) (site : ℝ × ℝ) (hl : site.2 ∈ labels) :
    let ray := physicalRay (size := size) sectionMap site
    let amount := uncurry height site
    speed (ray amount) = uncurry angular site * ⟪deriv ray amount,normal (ray amount)⟫_ℝ :=
  rep site.1 site.2 hl (Round.axis (0 : Fin (size+1))) (by simp [Round.axis])

private theorem reflect_model (data : MovingData) (rows : BandRows) (param time label amount : ℝ) :
    model param (roundSection data rows) (fun _ _ => -amount) time (-label) =
      FoldedLabelReflection.mirror (model param (roundSection data rows) (fun _ _ => amount) time label) := by
  unfold model lift ray
  rw [FoldedEndpointSignedGraph.parallel_reflect]
  have mirror (vec : Vec 3) : FoldedOrbitGapReflection.mirror vec = !₂[vec 0,-vec 1,-vec 2] := rfl
  ext idx; fin_cases idx <;> simp [FoldedLabelReflection.mirror,FoldedLogMeridianModel.insert,
    mirror,PiLp.smul_apply]

attribute [local irreducible] roundSection model

theorem odd {size : ℕ} {data : MovingData} {rows : BandRows} {force phase map height}
    (hp : 0 < parameter (size+1)) (tube : BufferedTube data (parameter (size+1)))
    (cap : SmoothCapRows (fittedRows data (parameter (size+1))) rows) (buffer : SectionBuffer (roundSection data rows))
    (sol : Solution (size+1) (roundSection data rows) force phase map height)
    (gate : ClosedJet (parameter (size+1)) (roundSection data rows) height) {normal speed angular}
    (signed : SignedHypersurface (size+1) (range map) normal) (speedSign : SignedOn (size+1) (range map) speed)
    (rep : Represents (size+1) (roundSection data rows) height normal speed angular) (time : ℝ) {label : ℝ}
    (hl : label ∈ Icc 0 (π/6)) : angular time (-label) = -angular time label := by
  let pos := physicalRay (size := size) (roundSection data rows) (time,label)
  let neg := physicalRay (size := size) (roundSection data rows) (time,-label)
  let amount := height time label
  have valid : label ∈ labels := ⟨by linarith [hl.1,pi_pos],hl.2⟩
  have validNeg : -label ∈ labels := ⟨by linarith [hl.2],by linarith [hl.1,pi_pos]⟩
  have negAmount : height time (-label) = -amount := sol.odd _ _ valid
  obtain ⟨rotation,order⟩ := PhysicalFrameOrbitTransport.uniform_reorder
  let reflect := reflection (size+1)
  let rotate := Polar.actLinearIsometry (dim := size+1) rotation 1
  have same (val : ℝ) : reflect (pos val) = rotate (neg (-val)) := by
    change reflection _ (meridianPoint _ _) = act rotation 1 (meridianPoint _ _)
    rw [order,reflect_model]
  have posDeriv := (ray_derivative (size := size) (roundSection data rows) (time,label) amount).differentiableAt.hasDerivAt
  have negDeriv := (ray_derivative (size := size) (roundSection data rows) (time,-label) (-amount)).differentiableAt.hasDerivAt
  change HasDerivAt pos (deriv pos amount) amount at posDeriv
  change HasDerivAt neg (deriv neg (-amount)) (-amount) at negDeriv
  have swapped := (rotate.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (-amount) negDeriv).scomp amount (hasDerivAt_id amount).neg
  have tangent : reflect (deriv pos amount) = -rotate (deriv neg (-amount)) := by
    have equal := ((reflect.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt amount posDeriv).congr_of_eventuallyEq (Filter.Eventually.of_forall (fun val => (same val).symm))).unique swapped
    change reflect (deriv pos amount) = (-1:ℝ) • rotate (deriv neg (-amount)) at equal
    simpa only [neg_one_smul] using equal
  have onPos : pos amount ∈ Round.inSpace (range map) := ray_member hp tube cap buffer sol (site := (time,label)) valid
  have onNeg := ray_member hp tube cap buffer sol (site := (time,-label)) validNeg
  change neg (height time (-label)) ∈ _ at onNeg
  rw [negAmount] at onNeg
  have nEq : rotate (normal (neg (-amount))) = -reflect (normal (pos amount)) :=
    (signed.rotated rotation 1 _ onNeg).symm.trans ((congrArg normal (same amount).symm).trans (signed.reflected _ onPos))
  have vEq : speed (neg (-amount)) = -speed (pos amount) :=
    (speedSign.1 rotation 1 _ onNeg).symm.trans ((congrArg speed (same amount).symm).trans (speedSign.2 _ onPos))
  have pair : ⟪deriv neg (-amount), normal (neg (-amount))⟫_ℝ = ⟪deriv pos amount, normal (pos amount)⟫_ℝ := by
    rw [← rotate.inner_map_map, nEq, neg_eq_iff_eq_neg.mp tangent.symm,inner_neg_neg,reflect.inner_map_map]
  have posRep := rep_at rep (time,label) valid
  have negRep := rep_at rep (time,-label) validNeg
  change speed (pos amount) = angular time label * _ at posRep
  change speed (neg (height time (-label))) = angular time (-label) * ⟪deriv neg (height time (-label)), normal (neg (height time (-label)))⟫_ℝ at negRep
  rw [negAmount,pair,vEq,posRep,← neg_mul] at negRep
  exact mul_right_cancel₀ (positive_coefficient hp tube cap buffer sol gate signed time hl) negRep.symm

end Cartan.FoldedSpeedRayReflection
