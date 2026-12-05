import Cartan.Lib.PhysicalSchauderAtlas

noncomputable section

open Set Filter Topology Manifold
open scoped ContDiff Manifold

namespace Cartan.SchauderPatchRayCoordinates

open PhysicalDistanceSchauder PhysicalSignedTube PhysicalSchauderAtlas

theorem chart_mem {dim amb : ℕ} {carrier : Set (Vec amb)} (patch : Patch dim amb carrier)
    {site : Vec dim} (inside : site ∈ ball dim 3) : patch.chart site ∈ carrier := by
  obtain ⟨region, _, imageEq⟩ := patch.image
  exact (imageEq ▸ mem_image_of_mem patch.chart inside).1

private theorem inverse_germ {dim amb : ℕ} {carrier : Set (Vec amb)} (patch : Patch dim amb carrier)
    {sample : Vec dim → Vec amb} {coord site : Vec dim} (inside : site ∈ ball dim 3)
    (center : sample coord = patch.chart site) (smooth : ContDiffAt ℝ 4 sample coord)
    (member : ∀ point, sample point ∈ carrier) (rank : Function.Injective (fderiv ℝ sample coord)) :
    ∃ inverse : Vec dim → Vec dim, inverse site = coord ∧ ContDiffAt ℝ 4 inverse site ∧
      (sample ∘ inverse) =ᶠ[𝓝 site] patch.chart := by
  let project := fun point : Vec dim => patch.project (sample point - patch.origin)
  have projects : project coord = site := by dsimp [project]; rw [center, patch.leftInverse site inside]
  have projReg : ContDiffAt ℝ 4 project coord := patch.project.contDiff.contDiffAt.comp coord (smooth.sub contDiffAt_const)
  obtain ⟨region, openRegion, imageEq⟩ := patch.image
  have hit := imageEq ▸ mem_image_of_mem patch.chart inside
  have inRegion : sample coord ∈ region := center ▸ hit.2
  have recover : patch.chart ∘ project =ᶠ[𝓝 coord] sample := by
    filter_upwards [smooth.continuousAt (openRegion.mem_nhds inRegion)] with point hp
    obtain ⟨base, hb, he⟩ := imageEq.symm ▸ (show sample point ∈ carrier ∩ region from ⟨member point, hp⟩)
    simp only [Function.comp_apply, project, ← he, patch.leftInverse base hb]
  have chartReg := patch.regular.contDiffAt (Metric.isOpen_ball.mem_nhds inside)
  have derivEq := recover.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp coord (projects.symm ▸ chartReg.differentiableAt (by decide))
    (projReg.differentiableAt (by decide))] at derivEq
  let linear := fderiv ℝ project coord
  have inj : Function.Injective linear := by
    intro left right eq
    apply rank
    rw [← derivEq]
    exact congrArg (fderiv ℝ patch.chart (project coord)) eq
  have onto := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl (f := linear.toLinearMap)).mp inj
  let equiv := (LinearEquiv.ofBijective linear.toLinearMap ⟨inj, onto⟩).toContinuousLinearEquiv
  have deriv : HasFDerivAt project (equiv : Vec dim →L[ℝ] Vec dim) coord :=
    (projReg.differentiableAt (by decide)).hasFDerivAt
  let inverse := projReg.localInverse deriv (by decide)
  have strict := projReg.hasStrictFDerivAt' deriv (by decide)
  have atCenter : inverse site = coord := projects ▸ projReg.localInverse_apply_image deriv (by decide)
  have invReg : ContDiffAt ℝ 4 inverse site := projects ▸ projReg.to_localInverse deriv (by decide)
  have right : ∀ᶠ point in 𝓝 site, project (inverse point) = point := projects ▸ strict.eventually_right_inverse
  refine ⟨inverse, atCenter, invReg, ?_⟩
  have tend : Tendsto inverse (𝓝 site) (𝓝 coord) := atCenter ▸ invReg.continuousAt
  filter_upwards [tend recover, right] with point hp he
  exact hp.symm.trans (congrArg patch.chart he)

variable {dim : ℕ} {center : PhysicalCenter} {normal : Vec (dim+6) → Vec (dim+6)}

local instance sphereRank : Fact (Module.finrank ℝ (Vec (dim+6)) = dim+5+1) := ⟨by simp [Vec]⟩

private theorem foot_germ {param : Sphere (dim+4) → Sphere (dim+5)}
    (embedding : IsSmoothEmbedding (𝓡 (dim+4)) (𝓡 (dim+5)) 4 param)
    (covers : range param = surface dim center) (patch : Patch (dim+4) (dim+6) (centerSet dim center))
    {site : Vec (dim+4)} (inside : site ∈ ball (dim+4) 3) :
    ∃ foot : Vec (dim+4) → Sphere (dim+4), ContMDiffAt 𝓘(ℝ, Vec (dim+4)) (𝓡 (dim+4)) 4 foot site ∧
      (fun point => (param (foot point)).val) =ᶠ[𝓝 site] patch.chart := by
  obtain ⟨surfacePoint, member, centerEq⟩ := chart_mem patch inside
  obtain ⟨origin, rfl⟩ := covers.symm ▸ member
  let localChart := chartAt (Vec (dim+4)) origin
  let coord := localChart origin
  let sample := fun point => (param (localChart.symm point)).val
  have originEq : localChart.symm coord = origin := localChart.left_inv (mem_chart_source _ _)
  have hc : coord ∈ localChart.target := mem_chart_target _ _
  have atChart : ContMDiffAt 𝓘(ℝ, Vec (dim+4)) (𝓡 (dim+4)) 4 localChart.symm coord :=
    contMDiffOn_chart_symm.contMDiffAt (localChart.open_target.mem_nhds hc)
  have baseReg : ContMDiff (𝓡 (dim+4)) 𝓘(ℝ, Vec (dim+6)) 4 (fun point => (param point).val) :=
    (contMDiff_coe_sphere (n := dim+5) (E := Vec (dim+6))).comp embedding.contMDiff
  have reg : ContDiffAt ℝ 4 sample coord := contMDiffAt_iff_contDiffAt.mp (baseReg.contMDiffAt.comp coord atChart)
  let base := fun point => (param point).val
  have baseRank : Function.Injective (mfderiv (𝓡 (dim+4)) 𝓘(ℝ, Vec (dim+6)) base (localChart.symm coord)) := by
    change Function.Injective (mfderiv _ _ (Subtype.val ∘ param) _)
    rw [mfderiv_comp _ ((contMDiff_coe_sphere (n := dim+5) (E := Vec (dim+6)) (m := 4)).mdifferentiableAt (by decide))
      (embedding.contMDiff.mdifferentiableAt (by decide))]
    exact (mfderiv_coe_sphere_injective (n := dim+5) (E := Vec (dim+6)) _).comp (embedding.isImmersion.mfderiv_injective (by decide) _)
  have symmRank : Function.Injective (mfderiv 𝓘(ℝ, Vec (dim+4)) (𝓡 (dim+4)) localChart.symm coord) := by
    have cancel := (mdifferentiable_chart (I := 𝓡 (dim+4)) origin).comp_symm_deriv hc
    intro left right eq
    have obs := congrArg (fun mapping : Vec (dim+4) →L[ℝ] Vec (dim+4) => mapping left = mapping right) cancel
    exact obs.mp (congrArg (mfderiv (𝓡 (dim+4)) 𝓘(ℝ, Vec (dim+4)) localChart (localChart.symm coord)) eq)
  have rank : Function.Injective (fderiv ℝ sample coord) := by
    have raw : Function.Injective (mfderiv 𝓘(ℝ, Vec (dim+4)) 𝓘(ℝ, Vec (dim+6)) (base ∘ localChart.symm) coord) := by
      rw [mfderiv_comp _ (baseReg.mdifferentiableAt (by decide)) (atChart.mdifferentiableAt (by decide))]
      exact baseRank.comp symmRank
    rwa [mfderiv_eq_fderiv] at raw
  have onSurface (point) : sample point ∈ centerSet dim center :=
    ⟨_, covers ▸ mem_range_self _, rfl⟩
  obtain ⟨inverse, inverseSite, inverseReg, germ⟩ := inverse_germ patch inside
    (show sample coord = patch.chart site by simpa [sample, originEq] using centerEq) reg onSurface rank
  exact ⟨localChart.symm ∘ inverse, (inverseSite.symm ▸ atChart).comp site (contMDiffAt_iff_contDiffAt.mpr inverseReg), germ⟩

theorem patch_ray (tube : SignedTube dim center normal) (patch : Patch (dim+4) (dim+6) (centerSet dim center))
    {site : Vec (dim+4)} (inside : site ∈ ball (dim+4) 3) :
    ContDiffAt ℝ 3 (normal ∘ patch.chart) site ∧ ∀ angle : ℝ, |angle| ≤ 1 / 1024 →
      Function.Injective (fderiv ℝ (fun pair : Vec (dim+4) × ℝ =>
        Round.normalPoint (patch.chart pair.1) (normal (patch.chart pair.1)) pair.2) (site, angle)) := by
  obtain ⟨param, emb, covers, _, normalReg, _, fullRank⟩ := tube.parametrization
  obtain ⟨foot, footReg, germ⟩ := foot_germ emb covers patch inside
  have fieldReg := normalReg.contMDiffAt.comp site (footReg.of_le (by decide))
  refine ⟨(contMDiffAt_iff_contDiffAt.mp fieldReg).congr_of_eventuallyEq (germ.symm.fun_comp normal), ?_⟩
  intro angle strip
  let model := (𝓡 (dim+4)).prod 𝓘(ℝ, ℝ)
  let lift := Prod.map foot (id : ℝ → ℝ)
  have baseReg : ContMDiff (𝓡 (dim+4)) 𝓘(ℝ, Vec (dim+6)) 3 (fun point => (param point).val) :=
    (contMDiff_coe_sphere (n := dim+5) (E := Vec (dim+6))).comp (emb.contMDiff.of_le (by decide))
  have rayReg : ContMDiff model 𝓘(ℝ, Vec (dim+6)) 3 (rayMap param normal) :=
    ((Real.contDiff_cos.contMDiff.comp contMDiff_snd).smul (baseReg.comp contMDiff_fst)).add
      ((Real.contDiff_sin.contMDiff.comp contMDiff_snd).smul (normalReg.comp contMDiff_fst))
  let project := fun point => patch.project (point - patch.origin)
  have projectReg : ContDiff ℝ 4 project := patch.project.contDiff.comp (contDiff_id.sub contDiff_const)
  have cancel : project ∘ (fun point => (param (foot point)).val) =ᶠ[𝓝 site] id := by
    filter_upwards [germ, Metric.isOpen_ball.mem_nhds inside] with point hpoint hm
    exact (congrArg project hpoint).trans (patch.leftInverse point hm)
  have footRank : Function.Injective (mfderiv 𝓘(ℝ, Vec (dim+4)) (𝓡 (dim+4)) foot site) := by
    let back := fun point => project (param point).val
    have backReg : ContMDiff (𝓡 (dim+4)) 𝓘(ℝ, Vec (dim+4)) 3 back :=
      (projectReg.of_le (by decide)).contMDiff.comp baseReg
    have cancel' : back ∘ foot =ᶠ[𝓝 site] id := cancel
    have eq := cancel'.mfderiv_eq (I := 𝓘(ℝ, Vec (dim+4))) (I' := 𝓘(ℝ, Vec (dim+4)))
    rw [mfderiv_comp _ (backReg.mdifferentiableAt (by decide)) (footReg.mdifferentiableAt (by decide)), mfderiv_id] at eq
    intro left right he
    exact (congrArg (fun mapping : Vec (dim+4) →L[ℝ] Vec (dim+4) => mapping left = mapping right) eq).mp
      (congrArg (mfderiv (𝓡 (dim+4)) 𝓘(ℝ, Vec (dim+4)) back (foot site)) he)
  have firstReg : ContMDiff 𝓘(ℝ, Vec (dim+4) × ℝ) 𝓘(ℝ, Vec (dim+4)) 4 Prod.fst := contDiff_fst.contMDiff
  have lastReg : ContMDiff 𝓘(ℝ, Vec (dim+4) × ℝ) 𝓘(ℝ, ℝ) 4 Prod.snd := contDiff_snd.contMDiff
  have liftReg : ContMDiffAt 𝓘(ℝ, Vec (dim+4) × ℝ) model 4 lift (site, angle) :=
    (footReg.comp _ firstReg.contMDiffAt).prodMk lastReg.contMDiffAt
  have liftRank : Function.Injective (mfderiv 𝓘(ℝ, Vec (dim+4) × ℝ) model lift (site, angle)) := by
    change Function.Injective (mfderiv _ _ (fun arg => ((foot ∘ Prod.fst) arg, arg.2)) _)
    rw [mfderiv_prodMk ((footReg.comp _ firstReg.contMDiffAt).mdifferentiableAt (by decide))
      (lastReg.mdifferentiableAt (by decide)), mfderiv_comp _ (footReg.mdifferentiableAt (by decide))
      (firstReg.mdifferentiableAt (by decide)), mfderiv_eq_fderiv, mfderiv_eq_fderiv, fderiv_fst, fderiv_snd]
    intro left right eq
    change (mfderiv 𝓘(ℝ, Vec (dim+4)) (𝓡 (dim+4)) foot site left.1, left.2) =
      (mfderiv 𝓘(ℝ, Vec (dim+4)) (𝓡 (dim+4)) foot site right.1, right.2) at eq
    exact Prod.ext (footRank (Prod.mk.inj eq).1) (Prod.mk.inj eq).2
  have rank : Function.Injective (mfderiv 𝓘(ℝ, Vec (dim+4) × ℝ) 𝓘(ℝ, Vec (dim+6)) (rayMap param normal ∘ lift) (site,angle)) := by
    rw [mfderiv_comp _ (rayReg.mdifferentiableAt (by decide)) (liftReg.mdifferentiableAt (by decide))]
    exact (fullRank _ ⟨mem_univ _, abs_le.mp strip⟩).comp liftRank
  have agree : rayMap param normal ∘ lift =ᶠ[𝓝 (site, angle)]
      (fun pair => Round.normalPoint (patch.chart pair.1) (normal (patch.chart pair.1)) pair.2) := by
    filter_upwards [continuous_fst.continuousAt (x := (site,angle)) germ] with pair heq
    exact congrArg (fun point => Round.normalPoint point (normal point) pair.2) heq
  rw [mfderiv_eq_fderiv] at rank
  rw [← agree.fderiv_eq]
  exact rank

end Cartan.SchauderPatchRayCoordinates
