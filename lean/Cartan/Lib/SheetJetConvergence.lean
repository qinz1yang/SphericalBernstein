import Mathlib.Analysis.Calculus.ContDiff.Operations

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Cartan.SheetJetConvergence

variable {Index Base Middle Target : Type*} [NormedAddCommGroup Base] [NormedSpace ℝ Base]
  [NormedAddCommGroup Middle] [NormedSpace ℝ Middle]
  [NormedAddCommGroup Target] [NormedSpace ℝ Target] {along : Filter Index}

def JetsThrough (along : Filter Index) (order : ℕ) (family : Index → Base → Target)
    (samples : Index → Base) (limit : Base → Target) (point : Base) : Prop :=
  ∀ degree ≤ order, Tendsto (fun index => iteratedFDeriv ℝ degree (family index) (samples index))
    along (𝓝 (iteratedFDeriv ℝ degree limit point))

theorem JetsThrough.comp {order : ℕ} {inner : Index → Base → Middle} {innerLimit : Base → Middle}
    {outer : Index → Middle → Target} {outerLimit : Middle → Target}
    {samples : Index → Base} {point : Base}
    (outerJets : JetsThrough along order outer (fun index => inner index (samples index))
      outerLimit (innerLimit point))
    (innerJets : JetsThrough along order inner samples innerLimit point)
    (innerSmooth : ∀ᶠ index in along, ContDiffAt ℝ ∞ (inner index) (samples index))
    (outerSmooth : ∀ᶠ index in along, ContDiffAt ℝ ∞ (outer index) (inner index (samples index)))
    (smoothInnerLimit : ContDiffAt ℝ ∞ innerLimit point)
    (smoothOuterLimit : ContDiffAt ℝ ∞ outerLimit (innerLimit point)) :
    JetsThrough along order (fun index => outer index ∘ inner index) samples
      (outerLimit ∘ innerLimit) point := by
  intro degree bound
  rw [iteratedFDeriv_comp smoothOuterLimit smoothInnerLimit (by simp)]
  apply Filter.Tendsto.congr' (f₁ := fun index =>
    (ftaylorSeries ℝ (outer index) (inner index (samples index))).taylorComp
      (ftaylorSeries ℝ (inner index) (samples index)) degree)
  · filter_upwards [innerSmooth, outerSmooth] with index hs ht
    exact (iteratedFDeriv_comp ht hs (by simp)).symm
  · unfold FormalMultilinearSeries.taylorComp
    apply tendsto_finsetSum _
    intro partition _
    let compose := partition.compAlongOrderedFinpartitionL ℝ Base Middle Target
    apply compose.continuous_uncurry_of_multilinear.continuousAt.tendsto.comp
      (Filter.Tendsto.prodMk_nhds (outerJets _ (partition.length_le.trans bound))
        (tendsto_pi_nhds.mpr (fun slot => innerJets _ ((partition.partSize_le slot).trans bound))))

theorem jetsThrough_fixed {order : ℕ} {samples : Index → Base} {point : Base}
    {field : Base → Target} (smooth : ContDiffAt ℝ ∞ field point)
    (converges : Tendsto samples along (𝓝 point)) :
    JetsThrough along order (fun _ => field) samples field point := by
  intro degree _
  exact (smooth.continuousAt_iteratedFDeriv (by simp)).tendsto.comp converges

theorem JetsThrough.values {order : ℕ} {family : Index → Base → Target} {samples : Index → Base}
    {limit : Base → Target} {point : Base} (jets : JetsThrough along order family samples limit point) :
    Tendsto (fun index => family index (samples index)) along (𝓝 (limit point)) := by
  have conv := (continuousMultilinearCurryFin0 ℝ Base Target).continuous.continuousAt.tendsto.comp
    (jets 0 (Nat.zero_le _))
  simpa [iteratedFDeriv_zero_eq_comp, Function.comp_def] using conv

theorem jetsThrough_zero {family : Index → Base → Target} {samples : Index → Base}
    {limit : Base → Target} {point : Base}
    (conv : Tendsto (fun index => family index (samples index)) along (𝓝 (limit point))) :
    JetsThrough along 0 family samples limit point := by
  intro degree bound
  obtain rfl : degree = 0 := Nat.eq_zero_of_le_zero bound
  exact (continuousMultilinearCurryFin0 ℝ Base Target).symm.continuous.continuousAt.tendsto.comp conv

theorem JetsThrough.fderiv {order : ℕ} {family : Index → Base → Target} {samples : Index → Base}
    {limit : Base → Target} {point : Base} (jets : JetsThrough along (order + 1) family samples limit point) :
    JetsThrough along order (fun index => fderiv ℝ (family index)) samples (fderiv ℝ limit) point := by
  intro degree bound
  have conv := jets (degree + 1) (by omega)
  simp only [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply] at conv
  exact (continuousMultilinearCurryRightEquiv' ℝ degree Base Target).symm.toHomeomorph.isEmbedding.tendsto_nhds_iff.mpr conv

theorem JetsThrough.of_fderiv {order : ℕ} {family : Index → Base → Target} {samples : Index → Base}
    {limit : Base → Target} {point : Base}
    (values : Tendsto (fun index => family index (samples index)) along (𝓝 (limit point)))
    (jets : JetsThrough along order (fun index => _root_.fderiv ℝ (family index)) samples (_root_.fderiv ℝ limit) point) :
    JetsThrough along (order + 1) family samples limit point := by
  intro degree bound
  cases degree with
  | zero => exact jetsThrough_zero values 0 (le_refl _)
  | succ degree =>
    simp only [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply]
    exact (continuousMultilinearCurryRightEquiv' ℝ degree Base Target).symm.continuous.continuousAt.tendsto.comp
      (jets degree (by omega))

theorem JetsThrough.congr_germs {order : ℕ} {first second : Index → Base → Target}
    {samples : Index → Base} {firstLimit secondLimit : Base → Target} {point : Base}
    (jets : JetsThrough along order first samples firstLimit point)
    (agree : ∀ᶠ index in along, first index =ᶠ[𝓝 (samples index)] second index)
    (limitAgree : firstLimit =ᶠ[𝓝 point] secondLimit) :
    JetsThrough along order second samples secondLimit point := by
  intro degree bound
  rw [← (limitAgree.iteratedFDeriv ℝ degree).eq_of_nhds]
  exact (jets degree bound).congr' (agree.mono fun _ same => (same.iteratedFDeriv ℝ degree).eq_of_nhds)

end Cartan.SheetJetConvergence
