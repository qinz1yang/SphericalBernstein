import Cartan.Lib.RoundPatchCalculus

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace Cartan.Round

theorem patchAtSubmersionFiber {dim amb : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {surface : Set (Space amb)}
    {constraint : Space amb → F} {point : Space amb}
    (size : dim + Module.finrank ℝ F = amb)
    (smooth : ∀ᶠ pos in 𝓝 point, ContDiffAt ℝ ∞ constraint pos)
    (fiber : ∀ᶠ pos in 𝓝 point, pos ∈ surface ↔ constraint pos = constraint point)
    (full : Function.Surjective (fderiv ℝ constraint point)) :
    ∃ patch : Patch dim amb, patch.At surface point := by
  classical
  let := FiniteDimensional.complete ℝ F
  let differential := fderiv ℝ constraint point
  have rangeFull : differential.range = ⊤ := LinearMap.range_eq_top.mpr full
  have rank := differential.toLinearMap.finrank_range_add_finrank_ker
  change Module.finrank ℝ differential.range + Module.finrank ℝ differential.ker = _ at rank
  rw [rangeFull, finrank_top, finrank_euclideanSpace_fin] at rank
  obtain ⟨linear⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
    (R := ℝ) (M := Space dim) (M' := differential.ker) (by rw [finrank_euclideanSpace_fin]; omega)
  let iso := linear.toContinuousLinearEquiv
  have strict : HasStrictFDerivAt constraint differential point :=
    smooth.self_of_nhds.hasStrictFDerivAt (by simp)
  let complement := differential.ker_closedComplemented_of_finiteDimensional_range
  let data := strict.implicitFunctionDataOfComplemented constraint differential rangeFull complement
  let coord := data.toOpenPartialHomeomorph
  have backSmooth : ContDiff ℝ ∞ data.rightFun := by
    change ContDiff ℝ ∞ (fun pos => Classical.choose complement (pos - point))
    fun_prop
  have coordSmooth : ∀ᶠ pos in 𝓝 point, ContDiffAt ℝ ∞ coord pos := by
    filter_upwards [smooth] with pos hs
    exact hs.prodMk backSmooth.contDiffAt
  have invAt : (fderiv ℝ coord point).IsInvertible := data.isInvertible_fderiv_prodFun
  have invNear := (coordSmooth.self_of_nhds.continuousAt_fderiv (by simp)).eventually
    invAt.eventually_nhds
  have hsource : point ∈ coord.source := data.pt_mem_toOpenPartialHomeomorph_source
  have nearSource : ∀ᶠ pos in 𝓝 point, pos ∈ coord.source := coord.open_source.mem_nhds hsource
  obtain ⟨region, hregion, openRegion, inRegion⟩ := mem_nhds_iff.mp
    (nearSource.and (fiber.and (coordSmooth.and invNear)))
  have subSource : region ⊆ coord.source := fun pos hp => (hregion hp).1
  let args := fun base : Space dim => (constraint point, iso base)
  let chart := coord.symm ∘ args
  let param := (args ⁻¹' (coord '' region))
  let recover := fun pos => iso.symm (data.rightFun pos)
  have recoverSmooth : ContDiff ℝ ∞ recover := iso.symm.contDiff.comp backSmooth
  have argsSmooth : ContDiff ℝ ∞ args := contDiff_const.prodMk iso.contDiff
  have openParam : IsOpen param := (coord.isOpen_image_of_subset_source openRegion subSource).preimage
    argsSmooth.continuous
  have argsRecover (pos) (hf : constraint pos = constraint point) : args (recover pos) = coord pos := by
    change (constraint point, iso (iso.symm (data.rightFun pos))) = (constraint pos, data.rightFun pos)
    rw [hf, iso.apply_symm_apply]
  have chartData (base) (hb : base ∈ param) : chart base ∈ region ∧ coord (chart base) = args base := by
    obtain ⟨pos, hp, heq⟩ := hb
    have he : chart base = pos := by
      change coord.symm (args base) = pos
      rw [← heq, coord.left_inv (subSource hp)]
    exact ⟨he ▸ hp, he ▸ heq⟩
  have chartSmooth (base) (hb : base ∈ param) : ContDiffAt ℝ ∞ chart base := by
    obtain ⟨hr, heq⟩ := chartData base hb
    have ht : args base ∈ coord.target := heq ▸ coord.map_source (subSource hr)
    obtain ⟨hs, hi⟩ := (hregion hr).2.2
    obtain ⟨equiv, he⟩ := hi
    have hd := (hs.differentiableAt (by simp)).hasFDerivAt
    rw [← he] at hd
    exact (coord.contDiffAt_symm ht hd hs).comp base argsSmooth.contDiffAt
  have recChart (base) (hb : base ∈ param) : recover (chart base) = base := by
    have he := congrArg Prod.snd (chartData base hb).2
    exact iso.injective (by simpa [recover, args, coord, ImplicitFunctionData.toOpenPartialHomeomorph_apply] using he)
  have inParam (pos) (hp : pos ∈ region) (hf : constraint pos = constraint point) : recover pos ∈ param :=
    ⟨pos, hp, (argsRecover pos hf).symm⟩
  have atBase (pos) (hp : pos ∈ region) (hf : constraint pos = constraint point) : chart (recover pos) = pos := by
    change coord.symm (args (recover pos)) = pos
    rw [argsRecover pos hf, coord.left_inv (subSource hp)]
  refine ⟨⟨chart, recover point⟩, atBase point inRegion rfl, param, inParam point inRegion rfl,
    openParam, fun base hb => (chartSmooth base hb).contDiffWithinAt, ?_, ?_, region, openRegion, ?_⟩
  · intro base hb
    have germ : recover ∘ chart =ᶠ[𝓝 base] id := Filter.mem_of_superset (openParam.mem_nhds hb) fun pos hp => recChart pos hp
    have hd := germ.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp _ (recoverSmooth.differentiable (by simp) _) ((chartSmooth base hb).differentiableAt (by simp)),
      fderiv_id] at hd
    intro left right heq
    have := congrArg (fderiv ℝ recover (chart base)) heq
    change ((fderiv ℝ recover (chart base)).comp (fderiv ℝ chart base)) left =
      ((fderiv ℝ recover (chart base)).comp (fderiv ℝ chart base)) right at this
    simpa [hd] using this
  · have hc : ContinuousOn chart param := fun base hb => (chartSmooth base hb).continuousAt.continuousWithinAt
    apply Topology.IsEmbedding.of_comp hc.domRestrict recoverSmooth.continuous
    have heq : recover ∘ param.domRestrict chart = Subtype.val := funext fun base => recChart base base.property
    rw [heq]
    exact Topology.IsEmbedding.subtypeVal
  · ext pos
    constructor
    · rintro ⟨base, hb, rfl⟩
      obtain ⟨hr, heq⟩ := chartData base hb
      exact ⟨(hregion hr).2.1.mpr (congrArg Prod.fst heq), hr⟩
    · rintro ⟨hs, hr⟩
      have hf := (hregion hr).2.1.mp hs
      exact ⟨recover pos, inParam pos hr hf, atBase pos hr hf⟩

end Cartan.Round
