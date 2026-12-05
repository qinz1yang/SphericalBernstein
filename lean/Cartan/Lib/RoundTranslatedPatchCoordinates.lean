import Cartan.Lib.RoundNormalPatchShell

noncomputable section

open Set Filter Metric
open scoped ContDiff InnerProductSpace Topology

namespace Cartan.RoundTranslatedPatchCoordinates

open Cartan.Round

private theorem patchImage_germ {dim amb : ℕ} {surface : Set (Space amb)}
    {patch : Patch dim amb} {point : Space amb} (atPoint : patch.At surface point)
    {predicate : Space amb → Prop} (along : ∀ᶠ coord in 𝓝 patch.base, predicate (patch.chart coord)) :
    ∀ᶠ pos in 𝓝 point, pos ∈ surface → predicate pos := by
  obtain ⟨baseEq, domain, inDomain, _, _, _, embedding, region, openRegion, imageEq⟩ := atPoint
  let base : domain := ⟨patch.base, inDomain⟩
  have good : {coord : domain | predicate (patch.chart coord)} ∈ 𝓝 base :=
    (continuous_subtype_val.tendsto base).eventually along
  rw [embedding.nhds_eq_comap] at good
  obtain ⟨near, hnear, sub⟩ := Filter.mem_comap.mp good
  have inRegion : point ∈ region := by
    have member : point ∈ patch.chart '' domain := ⟨patch.base, inDomain, baseEq⟩
    exact (imageEq ▸ member).2
  change near ∈ 𝓝 (patch.chart patch.base) at hnear
  rw [baseEq] at hnear
  filter_upwards [hnear, openRegion.mem_nhds inRegion] with pos hp hr hs
  obtain ⟨coord, hc, rfl⟩ := imageEq.symm ▸ (show pos ∈ surface ∩ region from ⟨hs, hr⟩)
  exact sub (show (⟨coord, hc⟩ : domain) ∈ _ from hp)

private def translation {amb : ℕ} (point normal : Space amb) : (ℝ × ℝ) →L[ℝ] Space amb :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight point +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight normal

theorem invariantDefiningPair {dim : ℕ} {surface : Set (Cartan.Sphere (dim + 1))}
    {patch : Patch dim (dim + 2)} {point normal : Space (dim + 2)}
    (atPoint : patch.At (inSpace surface) point) (normalAt : NormalAt patch normal)
    (symmetry : Space (dim + 2) →L[ℝ] Space (dim + 2))
    (fixPoint : symmetry point = point) (fixNormal : symmetry normal = normal)
    (stable : MapsTo symmetry (inSpace surface) (inSpace surface)) :
    ∃ field : Space (dim + 2) → ℝ × ℝ,
      (∀ᶠ pos in 𝓝 point, ContDiffAt ℝ ∞ field pos) ∧
      (∀ᶠ pos in 𝓝 point, pos ∈ inSpace surface ↔ field pos = 0) ∧
      Function.Surjective (fderiv ℝ field point) ∧
      (∀ᶠ pos in 𝓝 point, field (symmetry pos) = field pos) := by
  classical
  obtain ⟨baseEq, domain, inDomain, openDomain, smoothChart, injectChart, _, region, _, imageEq⟩ := id atPoint
  have chartNear : ∀ᶠ coord in 𝓝 patch.base, patch.chart coord ∈ inSpace surface := by
    filter_upwards [openDomain.mem_nhds inDomain] with coord hc
    exact (imageEq ▸ (show patch.chart coord ∈ patch.chart '' domain from ⟨coord, hc, rfl⟩)).1
  have unitChart : ∀ᶠ coord in 𝓝 patch.base, ‖patch.chart coord‖ = 1 := by
    filter_upwards [chartNear] with coord hcoord
    obtain ⟨unit, _, hu⟩ := hcoord
    rw [← hu]
    exact mem_sphere_zero_iff_norm.mp unit.property
  have unitPoint : ‖point‖ = 1 := baseEq ▸ unitChart.self_of_nhds
  have chartSmooth (coord) (hc : coord ∈ domain) := (smoothChart coord hc).contDiffAt (openDomain.mem_nhds hc)
  have chartDiff := (chartSmooth _ inDomain).differentiableAt (by simp)
  let offset := translation point normal
  let extend := fun arg : Space dim × ℝ × ℝ => patch.chart arg.1 + offset arg.2
  let center : Space dim × ℝ × ℝ := (patch.base, 0)
  have atCenter : extend center = point := by simp [extend, center, baseEq]
  have smoothNear : ∀ᶠ arg in 𝓝 center, ContDiffAt ℝ ∞ extend arg := by
    filter_upwards [(continuous_fst.tendsto center).eventually (openDomain.mem_nhds inDomain)] with arg ha
    exact ((chartSmooth _ ha).comp arg contDiffAt_fst).add (offset.contDiff.contDiffAt.comp arg contDiffAt_snd)
  have hder := (chartDiff.hasFDerivAt.comp center (ContinuousLinearMap.fst ℝ (Space dim) (ℝ × ℝ)).hasFDerivAt).add
    (offset.hasFDerivAt.comp center (ContinuousLinearMap.snd ℝ (Space dim) (ℝ × ℝ)).hasFDerivAt)
  let deriv := fderiv ℝ extend center
  have derivApply (coord : Space dim) (coeff : ℝ × ℝ) : deriv (coord, coeff) =
      fderiv ℝ patch.chart patch.base coord + (coeff.1 • point + coeff.2 • normal) := by
    exact DFunLike.congr_fun hder.fderiv (coord, coeff)
  have injective : Function.Injective deriv := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨coord, first, second⟩ heq
    rw [derivApply] at heq
    have tangent := tangent_orthogonal_to_normal normalAt coord
    have radial := tangent_orthogonal_to_radius chartDiff unitChart coord
    rw [baseEq] at radial
    have orth := normalAt.2.1
    rw [baseEq] at orth
    have hp := congrArg (fun pos => ⟪pos, point⟫_ℝ) heq
    have hn := congrArg (fun pos => ⟪pos, normal⟫_ℝ) heq
    simp [inner_add_left, real_inner_smul_left, tangent, orth, normalAt.1] at hn
    subst second
    simp [inner_add_left, real_inner_smul_left, radial, unitPoint] at hp
    subst first
    simp at heq
    have hz := injectChart _ inDomain (heq.trans (map_zero _).symm)
    simp [hz]
  have dims : Module.finrank ℝ (Space dim × ℝ × ℝ) = Module.finrank ℝ (Space (dim + 2)) := by
    simp [Module.finrank_prod, finrank_euclideanSpace_fin]
  let equiv := (LinearEquiv.ofBijective deriv.toLinearMap ⟨injective,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims).mp injective⟩).toContinuousLinearEquiv
  have strict : HasStrictFDerivAt extend (equiv : _ →L[ℝ] _) center :=
    smoothNear.self_of_nhds.hasStrictFDerivAt (by simp)
  let atlas := strict.toOpenPartialHomeomorph extend
  let inverse := atlas.symm
  have leftInv : ∀ᶠ arg in 𝓝 center, inverse (extend arg) = arg := strict.eventually_left_inverse
  have rightInv : ∀ᶠ pos in 𝓝 point, extend (inverse pos) = pos := atCenter ▸ strict.eventually_right_inverse
  have tendInv : Tendsto inverse (𝓝 point) (𝓝 center) := atCenter ▸ strict.localInverse_tendsto
  have nearInvertible := (smoothNear.self_of_nhds.continuousAt_fderiv (by simp)).eventually
    (show (fderiv ℝ extend center).IsInvertible from ⟨equiv, rfl⟩).eventually_nhds
  have target : point ∈ atlas.target := atCenter ▸ strict.image_mem_toOpenPartialHomeomorph_target
  have invSmooth : ∀ᶠ pos in 𝓝 point, ContDiffAt ℝ ∞ inverse pos := by
    filter_upwards [atlas.open_target.mem_nhds target, tendInv.eventually smoothNear,
      tendInv.eventually nearInvertible] with pos member hs hi
    obtain ⟨iso, hiso⟩ := hi
    have hd := (hs.differentiableAt (by simp)).hasFDerivAt
    rw [← hiso] at hd
    exact atlas.contDiffAt_symm member hd hs
  let field := fun pos => (inverse pos).2
  have fieldSmooth : ∀ᶠ pos in 𝓝 point, ContDiffAt ℝ ∞ field pos := invSmooth.mono fun _ hs => hs.snd
  have atFoot : ∀ᶠ coord in 𝓝 patch.base, inverse (patch.chart coord) = (coord, 0) := by
    have sectionTend : Tendsto (fun coord : Space dim => (coord, (0 : ℝ × ℝ))) (𝓝 patch.base) (𝓝 center) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    simpa [extend] using sectionTend.eventually leftInv
  have zeroOn : ∀ᶠ pos in 𝓝 point, pos ∈ inSpace surface → field pos = 0 :=
    patchImage_germ atPoint (atFoot.mono (fun coord hcoord => congrArg Prod.snd hcoord))
  have nearFoot := (continuous_fst.continuousAt.tendsto.comp tendInv).eventually chartNear
  have fiber : ∀ᶠ pos in 𝓝 point, pos ∈ inSpace surface ↔ field pos = 0 := by
    filter_upwards [zeroOn, nearFoot, rightInv] with pos hz hm hr
    refine ⟨hz, fun h => ?_⟩
    change (inverse pos).2 = 0 at h
    have heq : patch.chart (inverse pos).1 = pos := by simpa [extend, h] using hr
    exact heq ▸ hm
  have sectionEq : (fun coeff : ℝ × ℝ => field (point + offset coeff)) =ᶠ[𝓝 0] id := by
    have tend : Tendsto (fun coeff : ℝ × ℝ => (patch.base, coeff)) (𝓝 0) (𝓝 center) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [tend.eventually leftInv] with coeff hc
    simpa [field, extend, baseEq] using congrArg Prod.snd hc
  have full : Function.Surjective (fderiv ℝ field point) := by
    have hs : DifferentiableAt ℝ (fun coeff : ℝ × ℝ => point + offset coeff) 0 :=
      (differentiableAt_const _).add offset.differentiableAt
    have hd := sectionEq.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_id] at hd
    change fderiv ℝ (field ∘ (fun coeff : ℝ × ℝ => point + offset coeff)) 0 = _ at hd
    rw [fderiv_comp _ (by simpa using fieldSmooth.self_of_nhds.differentiableAt (by simp)) hs] at hd
    simp only [map_zero, add_zero] at hd
    intro coeff
    exact ⟨_, DFunLike.congr_fun hd coeff⟩
  refine ⟨field, fieldSmooth, fiber, full, ?_⟩
  let foot := fun pos => patch.chart (inverse pos).1
  have footTend : Tendsto foot (𝓝 point) (𝓝 point) := by
    rw [← baseEq]
    exact chartDiff.continuousAt.tendsto.comp (continuous_fst.continuousAt.tendsto.comp (baseEq.symm ▸ tendInv))
  have reflectedTend : Tendsto (symmetry ∘ foot) (𝓝 point) (𝓝 point) := by
    simpa only [fixPoint] using (symmetry.continuous.tendsto point).comp footTend
  have mixedTend : Tendsto (fun pos => ((inverse (symmetry (foot pos))).1, field pos)) (𝓝 point) (𝓝 center) :=
    ((continuous_fst.tendsto center).comp (tendInv.comp reflectedTend)).prodMk_nhds
      ((continuous_snd.tendsto center).comp tendInv)
  filter_upwards [mixedTend.eventually leftInv, rightInv, reflectedTend.eventually rightInv,
    reflectedTend.eventually zeroOn, nearFoot] with pos hmix hr hrr hz hm
  have hzero := hz (stable hm)
  change (inverse (symmetry (foot pos))).2 = 0 at hzero
  have hfoot : patch.chart (inverse (symmetry (foot pos))).1 = symmetry (foot pos) := by
    simpa only [Function.comp_apply, extend, hzero, map_zero, add_zero] using hrr
  have hfix (coeff : ℝ × ℝ) : symmetry (offset coeff) = offset coeff := by
    change symmetry (coeff.1 • point + coeff.2 • normal) = _
    rw [map_add, map_smul, map_smul, fixPoint, fixNormal]
    rfl
  have hmixed : extend ((inverse (symmetry (foot pos))).1, field pos) = symmetry pos := by
    change patch.chart _ + offset _ = _
    rw [hfoot, ← hfix (field pos), ← map_add]
    exact congrArg symmetry hr
  rw [hmixed] at hmix
  have projected := congrArg Prod.snd hmix
  exact projected

end Cartan.RoundTranslatedPatchCoordinates
