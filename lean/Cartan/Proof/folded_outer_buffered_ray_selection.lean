import Cartan.Spec.folded_outer_buffered_ray_selection
import Cartan.Lib.FoldedOuterCompactIncidence
import Cartan.Lib.RoundCompactRaySelection
import Cartan.Lib.FoldedBracketingCoefficients
import Cartan.Lib.PhysicalSectionRealization

noncomputable section

open Set Function Filter Topology
open scoped ContDiff

namespace Cartan.Proof

open Folded SharpContinuation FoldedCenterPreparation FoldedOuterMeridian FoldedOuterCompactRay

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

attribute [local irreducible] mer FoldedLogMeridianModel.model FoldedAngularSpliceAssembly.sample

private theorem outer_exp_bound {dim : ℕ} (hp : 0 < parameter dim) {cut : ℝ} (hc : 0 < cut)
    {time : ℝ} (member : time ∈ logZone dim cut) : Real.exp time ≤ √(parameter dim) / cut := by
  change cut < √(parameter dim / (parameter dim + Real.exp (2*time))) at member
  have expEq : Real.exp (2*time) = (Real.exp time)^2 := by rw [two_mul,Real.exp_add,pow_two]
  rw [expEq] at member
  have sqv := (Real.lt_sqrt hc.le).mp member
  have clear := (lt_div_iff₀ (by positivity : 0 < parameter dim + (Real.exp time)^2)).mp sqv
  apply (le_div_iff₀ hc).mpr
  apply (sq_le_sq₀ (mul_nonneg (Real.exp_pos _).le hc.le) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt hp.le,mul_pow]
  nlinarith [mul_nonneg (sq_nonneg cut) hp.le]

private theorem path_selection {moving : MovingData} {rows : BandRows} {dim : ℕ} (hd : 8 ≤ dim)
    (tube : BufferedTube moving (parameter dim)) (cap : SmoothCapRows (fittedRows moving (parameter dim)) rows)
    (buffer : SectionBuffer (roundSection moving rows)) {base : Set (Sphere (dim+5))} {height : Field ℝ}
    {normal : Vec (dim+6) → Vec (dim+6)} (present : FoldedShortAngularCover.Presentation dim (roundSection moving rows) base height)
    (signed : FoldedGateNormalChart.SignedHypersurface dim base normal) {cut : ℝ} (hc : 0 < cut)
    (trans : Transverse dim (roundSection moving rows) normal height cut)
    {tolerance : ℝ} (tol : 0 < tolerance) :
    ∃ radius > (0:ℝ), ∀ offset : Vec (dim+6) → ℝ, ContDiff ℝ ∞ offset →
      FoldedGateNormalChart.SmallJet dim base 2 radius offset → invariant (Round.graph base normal offset) →
      ∀ time ∈ logZone dim cut, ∀ label ∈ labels, ∃ root, |root| ≤ width ∧ |root-height time label| ≤ tolerance ∧
        ∀ amount, |amount| ≤ width → ((rayOrbit dim (roundSection moving rows) time label amount ∩
          Round.graph base normal offset).Nonempty ↔ amount = root) := by
  have hp := (FoldedBracketingCoefficients.parameters hd).1
  letI : NeZero dim := ⟨by omega⟩
  let axis := PhysicalSectionRealization.sectionAxis dim
  have unitAxis : ‖axis‖ = 1 := PhysicalSectionRealization.sectionAxis_unit dim
  let put := PhysicalGraphPlacement.meridian axis unitAxis
  let slab : Set Site := Icc 0 (√(parameter dim)/cut) ×ˢ labels
  letI : CompactSpace slab := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  let lift := fun p : slab × ℝ => (p.1.val,p.2)
  have lc : Continuous lift := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  let physical := put ∘ mer moving rows (parameter dim)
  have smooth (p : slab × ℝ) : ContDiffAt ℝ ∞ physical (lift p) :=
    put.toContinuousLinearMap.contDiff.contDiffAt.comp (lift p)
      (mer_smooth hp tube cap buffer (point := lift p) p.1.property.2)
  let path := physical ∘ lift
  let direction : Site × ℝ := (0,1)
  let velocity := fun p : slab × ℝ => fderiv ℝ physical (lift p) direction
  have pathCont : Continuous path := continuous_iff_continuousAt.mpr fun p =>
    (smooth p).continuousAt.comp (f := lift) lc.continuousAt
  have velCont : Continuous velocity := continuous_iff_continuousAt.mpr fun p =>
    (((smooth p).fderiv_right (m := ∞) (by simp)).continuousAt.comp (f := lift) lc.continuousAt).clm_apply continuousAt_const
  have rate (site : slab) (amount : ℝ) : HasDerivAt (fun t => path (site,t)) (velocity (site,amount)) amount :=
    ((smooth (site,amount)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt amount
      ((hasDerivAt_const amount site.val).prodMk (hasDerivAt_id amount))
  have unitPath (p : slab × ℝ) : ‖path p‖ = 1 := (put.norm_map _).trans (mer_unit hp tube cap buffer p.1.property.1.1 p.1.property.2 p.2)
  obtain ⟨extended,he,reads,small⟩ := extended_height hp tube cap buffer present rfl
  let h := extended ∘ (Subtype.val : slab → Site)
  have hCont : Continuous h := he.comp continuous_subtype_val
  have center (site : slab) : path (site,h site) ∈ Round.inSpace base :=
    FoldedOuterCompactIncidence.base_center hp tube cap buffer present he reads unitAxis site.property.1.1 site.property.2
  have unique (site : slab) (amount : ℝ) (ha : |amount| ≤ width) (hit : path (site,amount) ∈ Round.inSpace base) : amount = h site := by
    obtain ⟨point,member,eqn⟩ := hit
    have onRay : point ∈ meridianOrbit dim (mer moving rows (parameter dim) (site.val,amount)) :=
      ⟨axis,unitAxis,1,(by rw [FoldedOrbitSymmetries.act_identity]; exact eqn)⟩
    exact FoldedOuterCompactIncidence.old_root hp tube cap buffer present he reads small site.property.1.1 site.property.2 ha onRay member
  obtain ⟨lower,lowerPos,steep⟩ := trans
  obtain ⟨radius,rpos,chooseRoot⟩ := RoundCompactRaySelection.select signed path velocity pathCont velCont rate unitPath h hCont
    (bound := 1/2^23) (buffer := width) (by norm_num [width]) lowerPos tol
    (fun site => small _ site.property.1.1 _ site.property.2) center unique
  refine ⟨radius,rpos,?_⟩
  intro offset sm jet inv time ht label hl
  let site : slab := ⟨(Real.exp time,label),⟨⟨(Real.exp_pos _).le,outer_exp_bound hp hc ht⟩,hl⟩⟩
  have centerEq : h site = height time label := reads time label hl
  let ray := fun amount => meridianPoint axis (FoldedAngularSpliceAssembly.sample (parameter dim) (roundSection moving rows) time label amount)
  have agrees (amount : ℝ) : path (site,amount) = ray amount := congrArg put (mer_sample hp tube buffer time hl amount)
  have speedEq (amount : ℝ) : velocity (site,amount) = deriv ray amount :=
    (rate site amount).deriv.symm.trans (congrArg (fun f : ℝ → Vec (dim+6) => deriv f amount) (funext agrees))
  have lowerAt : lower ≤ |inner ℝ (normal (path (site,h site))) (velocity (site,h site))| := by
    rw [centerEq,agrees,speedEq]; exact steep time ht label hl axis unitAxis
  obtain ⟨root,bounded,close,only⟩ := chooseRoot offset sm jet site lowerAt
  refine ⟨root,bounded,centerEq ▸ close,?_⟩
  intro amount ha
  change (meridianOrbit dim _ ∩ _).Nonempty ↔ _
  rw [← mer_sample hp tube buffer time hl amount]
  exact (FoldedOuterCompactIncidence.representative unitAxis inv).trans (only amount ha)

theorem folded_outer_buffered_ray_selection : Cartan.Spec.folded_outer_buffered_ray_selection := by
  classical
  intro moving dim hd param tube rows cap sectionMap buffer base height normal present signed cut hc trans tolerance tol
  obtain ⟨radius,rpos,atSite⟩ := path_selection hd tube cap buffer present signed hc trans tol
  refine ⟨radius,rpos,?_⟩
  intro offset smooth jet image inv
  let pick (time label : ℝ) := if active : time ∈ logZone dim cut ∧ label ∈ labels then
    (atSite offset smooth jet inv time active.1 label active.2).choose else 0
  have spec (time : ℝ) (ht : time ∈ logZone dim cut) (label : ℝ) (hl : label ∈ labels) :
      |pick time label| ≤ width ∧ |pick time label-height time label| ≤ tolerance ∧ ∀ amount, |amount| ≤ width →
        ((rayOrbit dim sectionMap time label amount ∩ image).Nonempty ↔ amount = pick time label) := by
    simpa only [pick,dif_pos (And.intro ht hl)] using (atSite offset smooth jet inv time ht label hl).choose_spec
  exact ⟨pick,fun time ht label hl => ⟨(spec time ht label hl).1,(spec time ht label hl).2.2⟩,
    fun time ht label hl => (spec time ht label hl).2.1⟩

end Cartan.Proof
