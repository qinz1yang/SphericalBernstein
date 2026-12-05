import Cartan.Lib.PhysicalHolderRetraction
import Cartan.Lib.PhysicalSchauderLinearJets

noncomputable section

open Set Filter Topology Manifold Function
open scoped ContDiff Manifold

namespace Cartan.SchauderChartRayImmersion

open PhysicalSignedTube PhysicalDistanceSchauder PhysicalSchauderAtlas PhysicalSchauderLinearJets

private instance dimensionFact (dim : ℕ) : Fact (Module.finrank ℝ (Vec (dim + 1)) = dim + 1) := ⟨by simp⟩

def chartRay {dim amb : ℕ} (chart : Vec dim → Vec amb) (normal : Vec amb → Vec amb) (pair : Vec dim × ℝ) :=
  Round.normalPoint (chart pair.1) (normal (chart pair.1)) pair.2

theorem rankAt_of_joint {dim amb : ℕ} {chart : Vec dim → Vec amb} {normal : Vec amb → Vec amb}
    {point : Vec dim} {height : ℝ} (smooth : DifferentiableAt ℝ (chartRay chart normal) (point, height))
    (rank : Injective (fderiv ℝ (chartRay chart normal) (point, height))) :
    rankAt chart normal point height := by
  let joint := fderiv ℝ (chartRay chart normal) (point, height)
  have horiz := (smooth.hasFDerivAt.comp (f := fun pos : Vec dim => (pos, height)) point
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) point height)).fderiv
  have vert := (smooth.hasFDerivAt.comp (f := fun value : ℝ => (point, value)) height
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) point height)).hasDerivAt
  have speed : HasDerivAt (fun value => Round.normalPoint (chart point) (normal (chart point)) value)
      (Round.normalDirection (chart point) (normal (chart point)) height) height :=
    ((Real.hasDerivAt_cos height).smul_const _).add ((Real.hasDerivAt_sin height).smul_const _)
  have vertEq : joint (0, 1) = _ := vert.unique speed
  have formula (pair : Vec dim × ℝ) : joint pair =
      fderiv ℝ (fun pos => Round.normalPoint (chart pos) (normal (chart pos)) height) point pair.1 +
        pair.2 • Round.normalDirection (chart point) (normal (chart point)) height := by
    calc
      joint pair = joint ((pair.1, 0) + pair.2 • (0, 1)) := by simp
      _ = joint (pair.1, 0) + pair.2 • joint (0, 1) := by rw [map_add, map_smul]
      _ = _ := by rw [vertEq]; exact congrArg (· + _) (DFunLike.congr_fun horiz pair.1).symm
  intro first second equal
  exact rank ((formula first).trans (equal.trans (formula second).symm))

theorem patch_data_at {dim : ℕ} {center : PhysicalCenter} {normal : Vec (dim + 6) → Vec (dim + 6)}
    (tube : SignedTube dim center normal) (patch : Patch (dim + 4) (dim + 6) (centerSet dim center))
    {point : Vec (dim + 4)} (inside : point ∈ ball (dim + 4) 3) :
    ContDiffAt ℝ 3 (normal ∘ patch.chart) point ∧
      ∀ height : ℝ, |height| ≤ 1 / 1024 → rankAt patch.chart normal point height := by
  obtain ⟨param, embed, covers, _, normalSmooth, _, fullRank⟩ := tube.parametrization
  let base : Sphere (dim + 4) → Vec (dim + 6) := Subtype.val ∘ param
  have baseSmooth : ContMDiff (𝓡 (dim + 4)) 𝓘(ℝ, Vec (dim + 6)) 4 base :=
    contMDiff_coe_sphere.comp embed.contMDiff
  have baseEmbedding : Topology.IsEmbedding base := Topology.IsEmbedding.subtypeVal.comp embed.isEmbedding
  have baseRank (foot : Sphere (dim + 4)) : Injective (mfderiv (𝓡 (dim + 4)) 𝓘(ℝ, Vec (dim + 6)) base foot) := by
    rw [show base = Subtype.val ∘ param from rfl, mfderiv_comp foot
      ((contMDiff_coe_sphere (m := 4) (param foot)).mdifferentiableAt (by decide))
      ((embed.contMDiff foot).mdifferentiableAt (by decide))]
    exact (mfderiv_coe_sphere_injective _).comp (embed.isImmersion.mfderiv_injective (by decide) foot)
  have baseRange : range base = centerSet dim center := by
    rw [show range base = Subtype.val '' range param from range_comp .., covers]
    rfl
  obtain ⟨region, _, patchImage⟩ := patch.image
  have inRange {arg : Vec (dim + 4)} (member : arg ∈ ball (dim + 4) 3) : patch.chart arg ∈ range base := by
    rw [baseRange]
    exact (patchImage ▸ mem_image_of_mem patch.chart member : patch.chart arg ∈ centerSet dim center ∩ region).1
  obtain ⟨foot, footEq⟩ := inRange inside
  obtain ⟨inverse, domain, opened, member, inverseSmooth, inverseEq⟩ :=
    PhysicalHolderRetraction.exists_local_retraction_of_embedding baseSmooth baseEmbedding foot (baseRank foot)
  rw [footEq] at member
  have ballNear := Metric.isOpen_ball.mem_nhds inside
  have chartSmooth := patch.regular.contDiffAt ballNear
  let loc := inverse ∘ patch.chart
  have locSmooth : ContMDiffAt 𝓘(ℝ, Vec (dim + 4)) (𝓡 (dim + 4)) 4 loc point :=
    ((inverseSmooth _ member).contMDiffAt (opened.mem_nhds member)).comp point chartSmooth.contMDiffAt
  have baseEq : base ∘ loc =ᶠ[𝓝 point] patch.chart := by
    filter_upwards [ballNear, chartSmooth.continuousAt.preimage_mem_nhds (opened.mem_nhds member)] with arg harg hdom
    obtain ⟨src, eq⟩ := inRange harg
    change base (inverse (patch.chart arg)) = patch.chart arg
    rw [← eq, inverseEq src (eq ▸ hdom)]
  constructor
  · apply ((normalSmooth.contMDiffAt.comp point (locSmooth.of_le (by decide))).contDiffAt).congr_of_eventuallyEq
    filter_upwards [baseEq] with arg harg
    exact congrArg normal harg.symm
  intro height short
  let model := (𝓡 (dim + 4)).prod 𝓘(ℝ, ℝ)
  let lift := fun arg : Vec (dim + 4) × ℝ => (loc arg.1, arg.2)
  let ray := fun arg : Vec (dim + 4) × ℝ => Round.normalPoint (patch.chart arg.1) (normal (patch.chart arg.1)) arg.2
  let site := (point, height)
  have liftSmooth : ContMDiffAt 𝓘(ℝ, Vec (dim + 4) × ℝ) model 4 lift site :=
    (locSmooth.comp site contDiffAt_fst.contMDiffAt).prodMk contDiffAt_snd.contMDiffAt
  let read := fun pair : Sphere (dim + 4) × ℝ => (patch.project (base pair.1 - patch.origin), pair.2)
  have readSmooth : ContMDiff model 𝓘(ℝ, Vec (dim + 4) × ℝ) 4 read := by
    apply ContMDiff.prodMk_space
    · exact patch.project.contDiff.contMDiff.comp ((baseSmooth.comp contMDiff_fst).sub contMDiff_const)
    · exact contMDiff_snd
  have baseNear : ∀ᶠ arg : Vec (dim + 4) × ℝ in 𝓝 site, base (loc arg.1) = patch.chart arg.1 :=
    (continuous_fst.tendsto site).eventually (p := fun arg => base (loc arg) = patch.chart arg) baseEq
  have recovered : read ∘ lift =ᶠ[𝓝 site] id := by
    filter_upwards [baseNear, continuousAt_fst.preimage_mem_nhds ballNear] with arg harg hball
    change (patch.project (base (loc arg.1) - patch.origin), arg.2) = arg
    rw [harg, patch.leftInverse _ hball]
  have liftRank : Injective (mfderiv 𝓘(ℝ, Vec (dim + 4) × ℝ) model lift site) := by
    have recoveredRank : Injective (mfderiv 𝓘(ℝ, Vec (dim + 4) × ℝ) 𝓘(ℝ, Vec (dim + 4) × ℝ)
        (read ∘ lift) site) := by
      rw [mfderiv_eq_fderiv, recovered.fderiv_eq, fderiv_id]
      exact fun _ _ equal => equal
    rw [mfderiv_comp site (readSmooth.mdifferentiableAt (by decide)) (liftSmooth.mdifferentiableAt (by decide))] at recoveredRank
    exact fun _ _ equal => recoveredRank (by simp only [ContinuousLinearMap.comp_apply, equal])
  have sourceRay : ContMDiff model 𝓘(ℝ, Vec (dim + 6)) 3 (rayMap param normal) :=
    ((Real.contDiff_cos.contMDiff.comp contMDiff_snd).smul ((baseSmooth.of_le (by decide)).comp contMDiff_fst)).add
      ((Real.contDiff_sin.contMDiff.comp contMDiff_snd).smul (normalSmooth.comp contMDiff_fst))
  have rayEq : ray =ᶠ[𝓝 site] rayMap param normal ∘ lift := by
    filter_upwards [baseNear] with arg harg
    change Round.normalPoint (patch.chart arg.1) (normal (patch.chart arg.1)) arg.2 =
      Round.normalPoint (base (loc arg.1)) (normal (base (loc arg.1))) arg.2
    rw [harg]
  have raySmooth : ContDiffAt ℝ 3 ray site :=
    ((sourceRay.contMDiffAt.comp site (liftSmooth.of_le (by decide))).contDiffAt).congr_of_eventuallyEq rayEq
  apply rankAt_of_joint (raySmooth.differentiableAt (by decide))
  change Injective (fderiv ℝ ray site)
  rw [rayEq.fderiv_eq]
  have composedRank : Injective (mfderiv 𝓘(ℝ, Vec (dim + 4) × ℝ) 𝓘(ℝ, Vec (dim + 6))
      (rayMap param normal ∘ lift) site) := by
    rw [mfderiv_comp site (sourceRay.mdifferentiableAt (by decide)) (liftSmooth.mdifferentiableAt (by decide))]
    exact (fullRank (lift site) ⟨mem_univ _, abs_le.mp short⟩).comp liftRank
  rw [mfderiv_eq_fderiv] at composedRank
  exact composedRank

end Cartan.SchauderChartRayImmersion
