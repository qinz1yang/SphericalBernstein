import Cartan.Lib.PhysicalSchauderVariation
import Cartan.Lib.RoundEmbeddedSurface

noncomputable section

open Set Filter Topology Manifold
open scoped ContDiff Manifold

namespace Cartan.SchauderShortGraphPatchGeometry

open PhysicalSignedTube PhysicalDistanceSchauder PhysicalSchauderAtlas

variable {dim : ℕ} {center : PhysicalCenter} {normal : Vec (dim + 6) → Vec (dim + 6)}

theorem chart_mem {size amb : ℕ} {carrier : Set (Vec amb)} (patch : Patch size amb carrier)
    {point} (inside : point ∈ ball size 3) : patch.chart point ∈ carrier := by
  obtain ⟨region, _, eqn⟩ := patch.image
  exact (eqn ▸ mem_image_of_mem patch.chart inside : patch.chart point ∈ carrier ∩ region).1

theorem chart_inj {size amb : ℕ} {carrier : Set (Vec amb)} (patch : Patch size amb carrier) :
    InjOn patch.chart (ball size 3) := by
  intro left hl right hr same
  rw [← patch.leftInverse left hl, ← patch.leftInverse right hr, same]

theorem patch_graph_geometry (tube : SignedTube dim center normal)
    (patch : Patch (dim + 4) (dim + 6) (centerSet dim center)) :
    ContDiffOn ℝ 3 (normal ∘ patch.chart) (ball (dim + 4) 3) ∧
      ∀ (graph : Vec (dim + 4) → ℝ) point, point ∈ ball (dim + 4) 3 →
        DifferentiableAt ℝ graph point → |graph point| < 1 / 1024 →
        Function.Injective (fderiv ℝ (Round.graphChart patch.chart (normal ∘ patch.chart) graph) point) := by
  classical
  obtain ⟨param, emb, imageEq, _, fieldReg, _, rayRank⟩ := tube.parametrization
  let position : Sphere (dim + 4) → Vec (dim + 6) := Subtype.val ∘ param
  have embPos : Topology.IsEmbedding position := Topology.IsEmbedding.subtypeVal.comp emb.isEmbedding
  have posReg : ContMDiff (𝓡 (dim + 4)) 𝓘(ℝ, Vec (dim + 6)) 4 position :=
    (contMDiff_coe_sphere (n := dim + 5)).comp emb.contMDiff
  have hrange : range position = centerSet dim center := by
    rw [show range position = Subtype.val '' range param from Set.range_comp _ _, imageEq]
    rfl
  have preimage {point} (hp : point ∈ ball (dim + 4) 3) : patch.chart point ∈ range position := by
    rw [hrange]
    exact chart_mem patch hp
  have : Nonempty (Sphere (dim + 4)) := ⟨(preimage (Metric.mem_ball_self (by norm_num))).choose⟩
  let foot := Function.invFun position ∘ patch.chart
  have recover {point} (hp : point ∈ ball (dim + 4) 3) : position (foot point) = patch.chart point :=
    Function.invFun_eq (preimage hp)
  let domain : TopologicalSpace.Opens (Vec (dim + 4)) := ⟨ball (dim + 4) 3, Metric.isOpen_ball⟩
  have coordReg : ContMDiff 𝓘(ℝ, Vec (dim + 4)) 𝓘(ℝ, Vec (dim + 6)) 4 (fun pt : domain => patch.chart pt) :=
    fun pt => contMDiffAt_subtype_iff.mpr ((patch.regular.contDiffAt (domain.isOpen.mem_nhds pt.2)).contMDiffAt)
  have memSphere (pt : domain) : patch.chart pt ∈ Metric.sphere (0 : Vec (dim + 6)) 1 :=
    recover pt.2 ▸ (param (foot pt)).property
  have onSphere := coordReg.codRestrict_sphere (n := dim + 5) memSphere
  have regFoot : ContMDiff 𝓘(ℝ, Vec (dim + 4)) (𝓡 (dim + 4)) 4 (fun pt : domain => foot pt) := by
    apply (ContMDiff.iff_comp_isImmersion emb.isImmersion).mpr
    have eqOn : (param ∘ fun pt : domain => foot pt) = codRestrict _ _ memSphere :=
      funext fun pt => Subtype.ext (recover pt.2)
    exact ⟨emb.isEmbedding.continuous_iff.mpr (eqOn ▸ onSphere.continuous), eqOn ▸ onSphere⟩
  have regAt {pt} (hp : pt ∈ ball (dim + 4) 3) : ContMDiffAt 𝓘(ℝ, Vec (dim + 4)) (𝓡 (dim + 4)) 4 foot pt :=
    contMDiffAt_subtype_iff.mp (regFoot (⟨pt,hp⟩ : domain))
  have near {pt} (hp : pt ∈ ball (dim + 4) 3) : position ∘ foot =ᶠ[𝓝 pt] patch.chart := by
    filter_upwards [domain.isOpen.mem_nhds hp] with site hs using recover hs
  constructor
  · intro pt hp
    apply ContDiffAt.contDiffWithinAt
    apply contMDiffAt_iff_contDiffAt.mp
    apply (fieldReg.contMDiffAt.comp pt ((regAt hp).of_le (by decide))).congr_of_eventuallyEq
    exact (near hp).symm.fun_comp normal
  intro graph pt hp graphDiff short
  let lift := fun site => (foot site, graph site)
  let model := (𝓡 (dim + 4)).prod 𝓘(ℝ, ℝ)
  let read : Sphere (dim + 4) × ℝ → Vec (dim + 4) := fun pair => patch.project (position pair.1 - patch.origin)
  have readReg : ContMDiff model 𝓘(ℝ, Vec (dim + 4)) 4 read :=
    patch.project.contMDiff.comp ((posReg.comp contMDiff_fst).sub contMDiff_const)
  have liftDiff : MDifferentiableAt 𝓘(ℝ, Vec (dim + 4)) model lift pt :=
    ((regAt hp).mdifferentiableAt (by decide)).prodMk graphDiff.mdifferentiableAt
  have same : id =ᶠ[𝓝 pt] read ∘ lift := by
    filter_upwards [domain.isOpen.mem_nhds hp] with site hs
    change site = patch.project (position (foot site) - patch.origin)
    rw [recover hs, patch.leftInverse site hs]
  have liftInj : Function.Injective (mfderiv 𝓘(ℝ, Vec (dim + 4)) model lift pt) := by
    have eqn := same.mfderiv_eq (I := 𝓘(ℝ, Vec (dim + 4))) (I' := 𝓘(ℝ, Vec (dim + 4)))
    rw [mfderiv_id, mfderiv_comp pt (readReg.contMDiffAt.mdifferentiableAt (by decide)) liftDiff] at eqn
    intro left right agree
    have eq' := congrArg (fun derivative : _ →L[ℝ] _ => derivative left) eqn
    have eq'' := congrArg (fun derivative : _ →L[ℝ] _ => derivative right) eqn
    simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, agree] at eq' eq''
    exact eq'.trans eq''.symm
  have rayReg : ContMDiff model 𝓘(ℝ, Vec (dim + 6)) 3 (rayMap param normal) :=
    ((Real.contDiff_cos.contMDiff.comp contMDiff_snd).smul ((posReg.of_le (by decide)).comp contMDiff_fst)).add
      ((Real.contDiff_sin.contMDiff.comp contMDiff_snd).smul (fieldReg.comp contMDiff_fst))
  have rank := rayRank (lift pt) ⟨mem_univ _, (abs_lt.mp short).1.le, (abs_lt.mp short).2.le⟩
  have composed : Function.Injective (mfderiv 𝓘(ℝ, Vec (dim + 4)) 𝓘(ℝ, Vec (dim + 6))
      (rayMap param normal ∘ lift) pt) := by
    rw [mfderiv_comp pt (rayReg.contMDiffAt.mdifferentiableAt (by decide)) liftDiff]
    exact rank.comp liftInj
  have sameGraph : rayMap param normal ∘ lift =ᶠ[𝓝 pt] Round.graphChart patch.chart (normal ∘ patch.chart) graph := by
    filter_upwards [domain.isOpen.mem_nhds hp] with site hs
    change Round.normalPoint (position (foot site)) (normal (position (foot site))) _ = _
    rw [recover hs]
    rfl
  rw [← sameGraph.fderiv_eq (𝕜 := ℝ)]
  exact RoundVar.injective_of_mfderiv_eq composed

end Cartan.SchauderShortGraphPatchGeometry
