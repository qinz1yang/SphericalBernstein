import Cartan.Lib.RoundPatchCalculus

noncomputable section

open Set Metric Topology Filter
open scoped ContDiff InnerProductSpace

namespace Cartan.Round

def normalArc {amb : ℕ} (point velocity : Space amb) (height : ℝ) : Space amb :=
  Real.cos height • point + Real.sin height • velocity

def normalShell {amb : ℕ} (point velocity : Space amb) (coords : ℝ × ℝ) : Space amb :=
  Real.exp coords.2 • normalArc point velocity coords.1

theorem norm_normalArc {amb : ℕ} {point velocity : Space amb} (hp : ‖point‖ = 1)
    (hn : ‖velocity‖ = 1) (horth : ⟪point, velocity⟫_ℝ = 0) (height : ℝ) :
    ‖normalArc point velocity height‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [normalArc, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, horth]
  simp [norm_smul, hp, hn, Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]

theorem tangent_orthogonal_to_radius {dim amb : ℕ} {chart : Space dim → Space amb}
    {base : Space dim} (hc : DifferentiableAt ℝ chart base)
    (hsphere : ∀ᶠ coord in 𝓝 base, ‖chart coord‖ = 1) (vector : Space dim) :
    ⟪fderiv ℝ chart base vector, chart base⟫_ℝ = 0 := by
  have heq : (fun coord => ⟪chart coord, chart coord⟫_ℝ) =ᶠ[𝓝 base] fun _ => (1 : ℝ) := by
    filter_upwards [hsphere] with coord hcoord
    simp [real_inner_self_eq_norm_sq, hcoord]
  have deriv := (hc.hasFDerivAt.inner ℝ hc.hasFDerivAt).fderiv
  rw [heq.fderiv_eq, fderiv_fun_const] at deriv
  have evaluated := congrArg (fun op : Space dim →L[ℝ] ℝ => op vector) deriv
  change (0 : ℝ) = ⟪chart base, fderiv ℝ chart base vector⟫_ℝ +
    ⟪fderiv ℝ chart base vector, chart base⟫_ℝ at evaluated
  rw [real_inner_comm (fderiv ℝ chart base vector) (chart base)] at evaluated
  linarith

theorem tangent_orthogonal_to_normal {dim amb : ℕ} {patch : Patch dim amb}
    {velocity : Space amb} (hn : NormalAt patch velocity) (vector : Space dim) :
    ⟪fderiv ℝ patch.chart patch.base vector, velocity⟫_ℝ = 0 := by
  have decomp := (EuclideanSpace.basisFun (Fin dim) ℝ).toBasis.sum_repr vector
  rw [← decomp, map_sum, sum_inner]
  apply Finset.sum_eq_zero
  intro index _
  rw [map_smul, real_inner_smul_left]
  have hi := hn.2.2 index
  simpa [first, axis, EuclideanSpace.basisFun_apply] using congrArg
    (fun value : ℝ => ((EuclideanSpace.basisFun (Fin dim) ℝ).toBasis.repr vector index) * value) hi

private theorem shell_deriv_apply {dim amb : ℕ} {chart velocity : Space dim → Space amb}
    {base : Space dim} (hc : DifferentiableAt ℝ chart base) (hn : DifferentiableAt ℝ velocity base)
    (vec : Space dim × ℝ × ℝ) :
    fderiv ℝ (fun z : Space dim × ℝ × ℝ => normalShell (chart z.1) (velocity z.1) z.2)
        (base, 0) vec =
      fderiv ℝ chart base vec.1 + vec.2.1 • velocity base + vec.2.2 • chart base := by
  let foot := ContinuousLinearMap.fst ℝ (Space dim) (ℝ × ℝ)
  let pair := ContinuousLinearMap.snd ℝ (Space dim) (ℝ × ℝ)
  let height := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp pair
  let radius := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp pair
  let center : Space dim × ℝ × ℝ := (base, 0)
  have tangent := hc.hasFDerivAt.comp center foot.hasFDerivAt
  have normalDeriv := hn.hasFDerivAt.comp center foot.hasFDerivAt
  have cosine := (height.hasFDerivAt (x := center)).cos
  have sine := (height.hasFDerivAt (x := center)).sin
  have scale := (radius.hasFDerivAt (x := center)).exp
  have deriv := (scale.smul ((cosine.smul tangent).add (sine.smul normalDeriv))).fderiv
  exact (DFunLike.congr_fun deriv vec).trans (by simp [center, radius, height, pair, foot])

theorem normalShell_chart_local {dim : ℕ} {surface : Set (Cartan.Sphere (dim + 1))}
    {normal : Space (dim + 2) → Space (dim + 2)} (hn : UnitNormal dim (inSpace surface) normal)
    {patch : Patch dim (dim + 2)} {point : Space (dim + 2)} (hp : patch.At (inSpace surface) point) :
    IsLocalHomeomorphOn (fun z : Space dim × ℝ × ℝ =>
      normalShell (patch.chart z.1) (normal (patch.chart z.1)) z.2) {(patch.base, 0)} := by
  let chart := patch.chart
  let base := patch.base
  let velocity := normal ∘ chart
  let extend := fun z : Space dim × ℝ × ℝ => normalShell (chart z.1) (velocity z.1) z.2
  have smoothNormal : ContDiffAt ℝ ∞ velocity base := hn.1 _ _ hp
  have normalAt : NormalAt patch (velocity base) := by
    change NormalAt patch (normal (patch.chart patch.base))
    rw [hp.1]
    exact hn.2 _ _ hp
  obtain ⟨_, domain, hb, hopen, hsmooth, hinj, _, neighborhood, _, himage⟩ := hp
  have smoothChart : ContDiffAt ℝ ∞ chart base := (hsmooth _ hb).contDiffAt (hopen.mem_nhds hb)
  have unitChart (coord) (hcoord : coord ∈ domain) : ‖chart coord‖ = 1 := by
    have hm : patch.chart coord ∈ patch.chart '' domain := ⟨coord, hcoord, rfl⟩
    rw [himage] at hm
    obtain ⟨sp, _, hsp⟩ := hm.1
    change ‖patch.chart coord‖ = 1
    rw [← hsp]
    exact mem_sphere_zero_iff_norm.mp sp.property
  have unitFoot : ‖chart base‖ = 1 := unitChart _ hb
  have hradial := tangent_orthogonal_to_radius (smoothChart.differentiableAt (by simp))
    (Filter.mem_of_superset (hopen.mem_nhds hb) unitChart)
  have extendSmooth : ContDiffAt ℝ ∞ extend (base, 0) := by
    have hc : ContDiffAt ℝ ∞ (fun z : Space dim × ℝ × ℝ => chart z.1) (base, 0) :=
      smoothChart.comp _ contDiffAt_fst
    have hv : ContDiffAt ℝ ∞ (fun z : Space dim × ℝ × ℝ => velocity z.1) (base, 0) :=
      ContDiffAt.comp (f := (Prod.fst : Space dim × ℝ × ℝ → Space dim)) (g := velocity)
        (base, 0) smoothNormal contDiffAt_fst
    unfold extend normalShell normalArc
    fun_prop
  let deriv := fderiv ℝ extend (base, 0)
  have applyDeriv (vec) : deriv vec = fderiv ℝ chart base vec.1 + vec.2.1 • velocity base +
      vec.2.2 • chart base :=
    shell_deriv_apply (smoothChart.differentiableAt (by simp))
      (smoothNormal.differentiableAt (by simp)) vec
  have injection : Function.Injective deriv := by
    apply (injective_iff_map_eq_zero _).2
    rintro ⟨vec, angle, radius⟩ heq
    rw [applyDeriv] at heq
    have normalProjection := congrArg (fun val => ⟪val, velocity base⟫_ℝ) heq
    have radialProjection := congrArg (fun val => ⟪val, chart base⟫_ℝ) heq
    have orth : ⟪chart base, velocity base⟫_ℝ = 0 := normalAt.2.1
    have unitNormal := normalAt.1
    have tangentNormal : ⟪fderiv ℝ chart base vec, velocity base⟫_ℝ = 0 :=
      tangent_orthogonal_to_normal normalAt vec
    simp [inner_add_left, real_inner_smul_left, orth, tangentNormal, real_inner_self_eq_norm_sq,
      unitNormal] at normalProjection
    simp [inner_add_left, real_inner_smul_left, real_inner_comm (velocity base) (chart base),
      orth, hradial, real_inner_self_eq_norm_sq, unitFoot] at radialProjection
    subst angle
    simp [unitFoot] at radialProjection
    subst radius
    simp at heq
    have hvec : vec = 0 := hinj _ hb (heq.trans (map_zero _).symm)
    simp [hvec]
  have dims : Module.finrank ℝ (Space dim × ℝ × ℝ) = Module.finrank ℝ (Space (dim + 2)) := by
    simp [Module.finrank_prod, finrank_euclideanSpace_fin]
  have bij := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims).mp
    (show Function.Injective deriv.toLinearMap from injection)
  let equiv := (LinearEquiv.ofBijective deriv.toLinearMap ⟨injection, bij⟩).toContinuousLinearEquiv
  have strict : HasStrictFDerivAt extend (equiv : _ →L[ℝ] _) (base, 0) :=
    extendSmooth.hasStrictFDerivAt (by simp)
  rintro _ rfl
  exact ⟨strict.toOpenPartialHomeomorph extend, strict.mem_toOpenPartialHomeomorph_source, rfl⟩

end Cartan.Round
