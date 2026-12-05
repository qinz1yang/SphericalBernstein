import Cartan.Lib.EquatorLatitudeCoordinates

noncomputable section

open Set Metric Filter Topology NormedSpace
open scoped ContDiff InnerProductSpace

namespace Cartan.Polar.Latitude

open Cartan.Round

theorem stereographic_patch {dim : ℕ} (point : sphere (0 : Vec (dim + 5)) 1) :
    ∃ (patch : Patch (dim + 4) (dim + 6)) (encode : Vec (dim + 5) → Vec (dim + 4)),
      patch.At (inSpace (equator dim)) (lift point.val) ∧ encode point.val = patch.base ∧
      ContDiffAt ℝ ∞ encode point.val ∧
      ∀ᶠ x in 𝓝 point.val, ‖x‖ = 1 → patch.chart (encode x) = lift x := by
  letI : Fact (Module.finrank ℝ (Vec (dim + 5)) = (dim + 4) + 1) := ⟨finrank_euclideanSpace_fin⟩
  let pole := -point
  let chart := stereographic' (dim + 4) pole
  let repr : (ℝ ∙ pole.val)ᗮ ≃ₗᵢ[ℝ] Vec (dim + 4) := (OrthonormalBasis.fromOrthogonalSpanSingleton (dim + 4) (ne_zero_of_mem_unit_sphere pole)).repr
  let encode := fun x : Vec (dim + 5) => repr (stereoToFun pole.val x)
  let param := fun x : Vec (dim + 4) => lift (chart.symm x).val
  have hc (x : sphere (0 : Vec (dim + 5)) 1) : encode x.val = chart x := rfl
  have hsrc (x : sphere (0 : Vec (dim + 5)) 1) : x ∈ chart.source ↔ x ≠ pole := by simp [chart]
  have htgt (x : Vec (dim + 4)) : x ∈ chart.target := by simp [chart]
  have hleft (x : sphere (0 : Vec (dim + 5)) 1) (hx : x ≠ pole) : param (encode x.val) = lift x.val :=
    congrArg (fun y => lift (Subtype.val y)) (chart.left_inv ((hsrc x).mpr hx))
  have hsmooth (x : sphere (0 : Vec (dim + 5)) 1) (hx : x ≠ pole) : ContDiffAt ℝ ∞ encode x.val := by
    apply repr.contDiff.contDiffAt.comp
    apply contDiffOn_stereoToFun.contDiffAt
    apply IsOpen.mem_nhds (isOpen_ne_fun (innerSL ℝ pole.val).continuous continuous_const)
    change inner ℝ pole.val x.val ≠ 1
    intro heq
    exact hx (Subtype.ext (((inner_eq_one_iff_of_norm_eq_one (norm_eq_of_mem_sphere pole)
      (norm_eq_of_mem_sphere x)).mp heq).symm))
  have hparam : ContDiff ℝ ∞ param := by
    apply lift_smooth.comp
    exact (contDiff_stereoInvFunAux.comp (ℝ ∙ pole.val)ᗮ.subtypeL.contDiff).comp repr.symm.contDiff
  have hpoint : point ≠ pole := ne_neg_of_mem_unit_sphere ℝ point
  refine ⟨⟨param, encode point.val⟩, encode, ⟨hleft point hpoint, univ, mem_univ _, isOpen_univ,
    hparam.contDiffOn, ?_, ?_, ?_⟩, rfl, hsmooth point hpoint, ?_⟩
  · intro site _
    have hne := (hsrc _).mp (chart.map_target (htgt site))
    have he := (hsmooth _ hne).differentiableAt (by simp)
    have hf := front_smooth.differentiable (by simp) (param site)
    have hp := hparam.differentiable (by simp) site
    have hinv : (fun x => encode (front (param x))) = id := by
      funext x; change encode (front (lift (chart.symm x).val)) = x
      rw [front_lift, hc, chart.right_inv (htgt x)]
    have he' : HasFDerivAt encode (fderiv ℝ encode (chart.symm site).val) ((front ∘ param) site) := by
      change HasFDerivAt _ _ (front (lift (chart.symm site).val)); rw [front_lift]; exact he.hasFDerivAt
    have hcomp := he'.comp site (hf.hasFDerivAt.comp site hp.hasFDerivAt)
    change HasFDerivAt (fun x => encode (front (param x))) _ _ at hcomp
    rw [hinv] at hcomp
    have hid := hcomp.unique (hasFDerivAt_id site)
    intro left right hequal
    calc
      left = _ := (DFunLike.congr_fun hid left).symm
      _ = _ := congrArg (fun x => fderiv ℝ encode (chart.symm site).val (fderiv ℝ front (param site) x)) hequal
      _ = right := DFunLike.congr_fun hid right
  · have hl : Topology.IsEmbedding (@lift (dim + 5)) := Function.LeftInverse.isEmbedding front_lift
        front_smooth.continuous lift_smooth.continuous
    exact hl.comp ((Topology.IsEmbedding.subtypeVal.comp (chart.symm.isOpenEmbedding (by simp [chart])).isEmbedding).comp
      Topology.IsEmbedding.subtypeVal)
  · refine ⟨{lift pole.val}ᶜ, isOpen_compl_singleton, ?_⟩
    ext y; constructor
    · rintro ⟨site, -, rfl⟩
      refine ⟨lift_mem (norm_eq_of_mem_sphere (chart.symm site)), ?_⟩
      intro heq
      apply (hsrc _).mp (chart.map_target (htgt site))
      apply Subtype.ext
      simpa only [param, front_lift] using congrArg front (show param site = lift pole.val from heq)
    · rintro ⟨hy, hne⟩
      let x : sphere (0 : Vec (dim + 5)) 1 := ⟨front y, mem_sphere_zero_iff_norm.mpr (norm_front hy)⟩
      have hx : x ≠ pole := fun heq => hne ((lift_front hy).symm.trans (congrArg (fun z => lift (Subtype.val z)) heq))
      exact ⟨encode x.val, mem_univ _, (hleft x hx).trans (lift_front hy)⟩
  · have hn : point.val ≠ pole.val := fun h => hpoint (Subtype.ext h)
    filter_upwards [isOpen_compl_singleton.mem_nhds hn] with x hx hnorm
    exact hleft ⟨x, mem_sphere_zero_iff_norm.mpr hnorm⟩ (fun he => hx (congrArg Subtype.val he))

def radialFamily {dim : ℕ} (family : ℝ × Vec (dim + 6) → Vec (dim + 6)) (arg : ℝ × Vec (dim + 5)) :=
  family (arg.1, lift (NormedSpace.normalize arg.2))

theorem radialFamily_smooth {dim : ℕ} {family : ℝ × Vec (dim + 6) → Vec (dim + 6)}
    (hdef : SignedDeformation (equator dim) family) {point : Vec (dim + 5)} (hp : point ≠ 0) :
    ContDiffAt ℝ ∞ (radialFamily family) (0, point) := by
  let center := NormedSpace.normalize point
  have hn := norm_normalize hp
  obtain ⟨patch, encode, hpatch, hbase, hencode, hchart⟩ := stereographic_patch
    (dim := dim) ⟨center, mem_sphere_zero_iff_norm.mpr hn⟩
  have hlocal := hdef.2.1 _ patch hpatch
  have hmap : ContDiffAt ℝ ∞ (fun arg : ℝ × Vec (dim + 5) => (arg.1, encode (NormedSpace.normalize arg.2))) (0, point) :=
    contDiffAt_fst.prodMk ((hencode.comp (f := NormedSpace.normalize) point (normalize_smooth hp)).comp (f := Prod.snd) (0, point) contDiffAt_snd)
  rw [← hbase] at hlocal
  apply (hlocal.comp (f := fun arg : ℝ × Vec (dim + 5) => (arg.1, encode (NormedSpace.normalize arg.2))) (0, point) hmap).congr_of_eventuallyEq
  have ht : Tendsto (fun arg : ℝ × Vec (dim + 5) => NormedSpace.normalize arg.2) (𝓝 (0, point)) (𝓝 center) :=
    (normalize_smooth hp).continuousAt.tendsto.comp continuous_snd.continuousAt
  filter_upwards [ht hchart, continuous_snd.continuousAt (x := ((0 : ℝ), point)) (isOpen_compl_singleton.mem_nhds hp)]
    with arg ha hb
  exact congrArg (fun x => family (arg.1, x)) (ha (norm_normalize hb)).symm

end Cartan.Polar.Latitude
