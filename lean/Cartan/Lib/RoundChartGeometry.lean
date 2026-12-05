import Cartan.Lib.RoundChartAlgebra

/-!
Pointwise geometry of a round hypersurface in a chart: derivatives of the identities
satisfied by a chart and a unit normal, the tangential divergence in chart form, the
decomposition of normal parts and the Euclidean mean curvature vector.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff InnerProductSpace Matrix
open Cartan.EuclidVar.Analysis.GeometricMeasure.Submanifold

namespace Cartan.RoundVar

open Cartan.Round

local notation "ee" i => EuclideanSpace.single i (1 : ℝ)

section Calculus

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem inner_fderiv_of_eventually_const {F G : Space n → E} {b : Space n} {c : ℝ}
    (hF : DifferentiableAt ℝ F b) (hG : DifferentiableAt ℝ G b)
    (h : ∀ᶠ b' in 𝓝 b, ⟪F b', G b'⟫_ℝ = c) (w : Space n) :
    ⟪fderiv ℝ F b w, G b⟫_ℝ + ⟪F b, fderiv ℝ G b w⟫_ℝ = 0 := by
  have h1 := hF.hasFDerivAt.inner ℝ hG.hasFDerivAt
  have h2 : HasFDerivAt (fun b' => ⟪F b', G b'⟫_ℝ) (0 : Space n →L[ℝ] ℝ) b :=
    (hasFDerivAt_const c b).congr_of_eventuallyEq h
  have h3 := congrArg (fun L : Space n →L[ℝ] ℝ => L w) (h1.unique h2)
  simpa [fderivInnerCLM_apply, add_comm] using h3

theorem fderiv_apply_const {F : Space n → (Space n →L[ℝ] E)} {b : Space n}
    (hF : DifferentiableAt ℝ F b) (v w : Space n) :
    fderiv ℝ (fun b' => F b' v) b w = fderiv ℝ F b w v := by
  rw [fderiv_clm_apply hF (differentiableAt_const _)]
  simp

end Calculus

section Chart

variable {n : ℕ} {S : Set (Space (n + 2))} {X : Space n → Space (n + 2)} {D : Set (Space n)}
  {b : Space n}

theorem chart_mem (hpar : ParametrizesOn S X D) {b' : Space n} (hb' : b' ∈ D) : X b' ∈ S := by
  obtain ⟨_, _, _, _, W, _, himage⟩ := hpar
  have : X b' ∈ X '' D := mem_image_of_mem _ hb'
  rw [himage] at this
  exact this.1

theorem chart_patchAt (hpar : ParametrizesOn S X D) {b' : Space n} (hb' : b' ∈ D) :
    (⟨X, b'⟩ : Patch n (n + 2)).At S (X b') :=
  ⟨rfl, D, hb', hpar⟩

theorem chart_contDiffAt (hpar : ParametrizesOn S X D) {b' : Space n} (hb' : b' ∈ D) :
    ContDiffAt ℝ ∞ X b' :=
  hpar.2.1.contDiffAt (hpar.1.mem_nhds hb')

theorem chart_differentiableAt (hpar : ParametrizesOn S X D) {b' : Space n} (hb' : b' ∈ D) :
    DifferentiableAt ℝ X b' :=
  (chart_contDiffAt hpar hb').differentiableAt (by simp)

theorem chart_fderiv_differentiableAt (hpar : ParametrizesOn S X D) (hb : b ∈ D) :
    DifferentiableAt ℝ (fderiv ℝ X) b :=
  ((chart_contDiffAt hpar hb).fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)

theorem chart_inj (hpar : ParametrizesOn S X D) (hb : b ∈ D) :
    Function.Injective (fderiv ℝ X b) :=
  hpar.2.2.1 b hb

theorem inner_fderiv_chart_eq_zero_of {ν : Space (n + 2)} (hν : ∀ i, ⟪first X b i, ν⟫_ℝ = 0)
    (v : Space n) : ⟪fderiv ℝ X b v, ν⟫_ℝ = 0 := by
  rw [eucl_expand v, map_sum, sum_inner]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_smul, inner_smul_left, ← first_eq, hν i]
  simp

variable (hsph : ∀ y ∈ S, ‖y‖ = 1)
include hsph

theorem chart_norm (hpar : ParametrizesOn S X D) {b' : Space n} (hb' : b' ∈ D) :
    ⟪X b', X b'⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, hsph _ (chart_mem hpar hb')]
  norm_num

theorem chart_perp (hpar : ParametrizesOn S X D) (hb : b ∈ D) (v : Space n) :
    ⟪X b, fderiv ℝ X b v⟫_ℝ = 0 := by
  have h := inner_fderiv_of_eventually_const (chart_differentiableAt hpar hb)
    (chart_differentiableAt hpar hb) (c := 1)
    (Filter.eventually_of_mem (hpar.1.mem_nhds hb) fun b' hb' => chart_norm hsph hpar hb') v
  rw [real_inner_comm] at h
  linarith

theorem chart_second_perp (hpar : ParametrizesOn S X D) (hb : b ∈ D) (v w : Space n) :
    ⟪fderiv ℝ (fderiv ℝ X) b w v, X b⟫_ℝ = -⟪fderiv ℝ X b v, fderiv ℝ X b w⟫_ℝ := by
  have hev : ∀ᶠ b' in 𝓝 b, ⟪fderiv ℝ X b' v, X b'⟫_ℝ = 0 :=
    Filter.eventually_of_mem (hpar.1.mem_nhds hb) fun b' hb' => by
      rw [real_inner_comm]; exact chart_perp hsph hpar hb' v
  have hd : DifferentiableAt ℝ (fun b' => fderiv ℝ X b' v) b :=
    (chart_fderiv_differentiableAt hpar hb).clm_apply (differentiableAt_const _)
  have h := inner_fderiv_of_eventually_const hd (chart_differentiableAt hpar hb) hev w
  rw [fderiv_apply_const (chart_fderiv_differentiableAt hpar hb)] at h
  linarith

section Normal

variable {ν : Space (n + 2) → Space (n + 2)} (hν : UnitNormal n S ν)
include hν

theorem normal_at_chart (hpar : ParametrizesOn S X D) {b' : Space n} (hb' : b' ∈ D) :
    NormalAt (⟨X, b'⟩ : Patch n (n + 2)) (ν (X b')) :=
  hν.2 _ _ (chart_patchAt hpar hb')

theorem normal_chart_contDiffAt (hpar : ParametrizesOn S X D) (hb : b ∈ D) :
    ContDiffAt ℝ ∞ (ν ∘ X) b :=
  hν.1 _ _ (chart_patchAt hpar hb)

theorem normal_chart_differentiableAt (hpar : ParametrizesOn S X D) (hb : b ∈ D) :
    DifferentiableAt ℝ (ν ∘ X) b :=
  (normal_chart_contDiffAt hsph hν hpar hb).differentiableAt (by simp)

theorem normal_fderiv_perp_normal (hpar : ParametrizesOn S X D) (hb : b ∈ D) (w : Space n) :
    ⟪fderiv ℝ (ν ∘ X) b w, ν (X b)⟫_ℝ = 0 := by
  have hev : ∀ᶠ b' in 𝓝 b, ⟪(ν ∘ X) b', (ν ∘ X) b'⟫_ℝ = 1 :=
    Filter.eventually_of_mem (hpar.1.mem_nhds hb) fun b' hb' => by
      have := (normal_at_chart hsph hν hpar hb').1
      simp only [Function.comp_apply]
      rw [real_inner_self_eq_norm_sq, this]; norm_num
  have h := inner_fderiv_of_eventually_const (normal_chart_differentiableAt hsph hν hpar hb)
    (normal_chart_differentiableAt hsph hν hpar hb) hev w
  simp only [Function.comp_apply] at h
  have := real_inner_comm (ν (X b)) (fderiv ℝ (ν ∘ X) b w)
  linarith

theorem normal_fderiv_perp_point (hpar : ParametrizesOn S X D) (hb : b ∈ D) (w : Space n) :
    ⟪X b, fderiv ℝ (ν ∘ X) b w⟫_ℝ = 0 := by
  have hev : ∀ᶠ b' in 𝓝 b, ⟪X b', (ν ∘ X) b'⟫_ℝ = 0 :=
    Filter.eventually_of_mem (hpar.1.mem_nhds hb) fun b' hb' =>
      (normal_at_chart hsph hν hpar hb').2.1
  have h := inner_fderiv_of_eventually_const (chart_differentiableAt hpar hb)
    (normal_chart_differentiableAt hsph hν hpar hb) hev w
  have h2 : ⟪fderiv ℝ X b w, (ν ∘ X) b⟫_ℝ = 0 :=
    inner_fderiv_chart_eq_zero_of (normal_at_chart hsph hν hpar hb).2.2 w
  linarith

theorem normal_fderiv_tangent (hpar : ParametrizesOn S X D) (hb : b ∈ D) (v w : Space n) :
    ⟪fderiv ℝ X b v, fderiv ℝ (ν ∘ X) b w⟫_ℝ = -⟪fderiv ℝ (fderiv ℝ X) b w v, ν (X b)⟫_ℝ := by
  have hev : ∀ᶠ b' in 𝓝 b, ⟪fderiv ℝ X b' v, (ν ∘ X) b'⟫_ℝ = 0 :=
    Filter.eventually_of_mem (hpar.1.mem_nhds hb) fun b' hb' =>
      inner_fderiv_chart_eq_zero_of (normal_at_chart hsph hν hpar hb').2.2 v
  have hd : DifferentiableAt ℝ (fun b' => fderiv ℝ X b' v) b :=
    (chart_fderiv_differentiableAt hpar hb).clm_apply (differentiableAt_const _)
  have h := inner_fderiv_of_eventually_const hd (normal_chart_differentiableAt hsph hν hpar hb) hev w
  rw [fderiv_apply_const (chart_fderiv_differentiableAt hpar hb)] at h
  simp only [Function.comp_apply] at h ⊢
  linarith

end Normal

end Chart

section DG

variable {n : ℕ} {S : Set (Space (n + 2))} {X : Space n → Space (n + 2)} {D : Set (Space n)}
  {b : Space n}

theorem tangentSpace_chart (hS : IsCompact S) (hpar : ParametrizesOn S X D) (hb : b ∈ D)
    (hy : X b ∈ S) :
    tangentSpace S (X b) hy = LinearMap.range (fderiv ℝ X b).toLinearMap := by
  obtain ⟨W, _, _, hloc⟩ := parametrizesOn_isLocalParametrization hS hpar
  exact hloc.tangentSpace_eq_range_fderiv le_top hb hy

theorem tangentialDivergence_chart (hS : IsCompact S) (hpar : ParametrizesOn S X D) (hb : b ∈ D)
    (hy : X b ∈ S) (Y : Space (n + 2) → Space (n + 2)) :
    tangentialDivergence S Y (X b) hy =
      ∑ i, ∑ j, (metric X b)⁻¹ i j * ⟪first X b i, fderiv ℝ Y (X b) (first X b j)⟫_ℝ := by
  have hA := chart_inj hpar hb
  have hT : tangentSpaceT S (X b) = LinearMap.range (fderiv ℝ X b).toLinearMap := by
    rw [tangentSpace_of_mem hy]; exact tangentSpace_chart hS hpar hb hy
  rw [tangentialDivergence_eq_tangentialDivergenceT hy,
    chart_tangentialDivergence_eq_gram_trace n (n + 2) S (X b) _ Y hA hT]
  exact trace_gram_eq_sum hA _

/-- Chain rule form. -/
theorem fderiv_ambient_chart (hpar : ParametrizesOn S X D) (hb : b ∈ D)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Y : Space (n + 2) → E}
    (hY : DifferentiableAt ℝ Y (X b)) {Z : Space n → E} (hZ : ∀ᶠ b' in 𝓝 b, Y (X b') = Z b')
    (v : Space n) : fderiv ℝ Y (X b) (fderiv ℝ X b v) = fderiv ℝ Z b v := by
  have h1 : fderiv ℝ (Y ∘ X) b = (fderiv ℝ Y (X b)).comp (fderiv ℝ X b) :=
    fderiv_comp b hY (chart_differentiableAt hpar hb)
  have h2 : fderiv ℝ (Y ∘ X) b = fderiv ℝ Z b := Filter.EventuallyEq.fderiv_eq hZ
  rw [← h2, h1]
  rfl

theorem normalPart_mem_orthogonal {y : Space (n + 2)} (hy : y ∈ S) (w : Space (n + 2)) :
    normalPart S y hy w ∈ (tangentSpace S y hy)ᗮ :=
  Submodule.sub_starProjection_mem_orthogonal w

variable (hsph : ∀ y ∈ S, ‖y‖ = 1)
include hsph

theorem normalPart_chart (hS : IsCompact S) (hpar : ParametrizesOn S X D) (hb : b ∈ D)
    (hy : X b ∈ S) {ν : Space (n + 2)} (hν : NormalAt (⟨X, b⟩ : Patch n (n + 2)) ν)
    (w : Space (n + 2)) :
    normalPart S (X b) hy w = ⟪w, ν⟫_ℝ • ν + ⟪w, X b⟫_ℝ • X b := by
  set T := tangentSpace S (X b) hy
  have hT : T = LinearMap.range (fderiv ℝ X b).toLinearMap := tangentSpace_chart hS hpar hb hy
  have hA := chart_inj hpar hb
  have hνT : ν ∈ Tᗮ := by
    rw [Submodule.mem_orthogonal]
    intro t ht
    rw [hT] at ht
    obtain ⟨v, rfl⟩ := ht
    exact inner_fderiv_chart_eq_zero_of hν.2.2 v
  have hyT : X b ∈ Tᗮ := by
    rw [Submodule.mem_orthogonal]
    intro t ht
    rw [hT] at ht
    obtain ⟨v, rfl⟩ := ht
    rw [real_inner_comm]
    exact chart_perp hsph hpar hb v
  have hνn : ⟪ν, ν⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hν.1]; norm_num
  have hyn : ⟪X b, X b⟫_ℝ = 1 := chart_norm hsph hpar hb
  have hνy : ⟪X b, ν⟫_ℝ = 0 := hν.2.1
  have hli : LinearIndependent ℝ ![ν, X b] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h1 := congrArg (fun z => ⟪z, ν⟫_ℝ) hst
    have h2 := congrArg (fun z => ⟪z, X b⟫_ℝ) hst
    simp only [inner_add_left, inner_smul_left, inner_zero_left, RCLike.conj_to_real] at h1 h2
    rw [hνn, hνy] at h1
    rw [hyn, real_inner_comm, hνy] at h2
    constructor <;> linarith
  have hfinT : Module.finrank ℝ T = n := by
    rw [hT, LinearMap.finrank_range_of_inj hA]
    simp
  have hfinTo : Module.finrank ℝ Tᗮ = 2 := by
    have := Submodule.finrank_add_finrank_orthogonal T
    rw [hfinT, finrank_euclideanSpace_fin] at this
    omega
  have hspan_le : Submodule.span ℝ (range ![ν, X b]) ≤ Tᗮ := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact hνT
    · exact hyT
  have hspan_fin : Module.finrank ℝ (Submodule.span ℝ (range ![ν, X b])) = 2 := by
    rw [finrank_span_eq_card hli]
    simp
  have hspan : Submodule.span ℝ (range ![ν, X b]) = Tᗮ :=
    Submodule.eq_of_le_of_finrank_eq hspan_le (by rw [hspan_fin, hfinTo])
  have hw' := normalPart_mem_orthogonal hy w
  rw [← hspan, Submodule.mem_span_range_iff_exists_fun] at hw'
  obtain ⟨c, hc⟩ := hw'
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
  have hPν : ⟪tangentProjection S (X b) hy w, ν⟫_ℝ = 0 := by
    have : tangentProjection S (X b) hy w ∈ T := Submodule.starProjection_apply_mem _ _
    exact (Submodule.mem_orthogonal' _ _).1 hνT _ this |> fun h => by rw [real_inner_comm]; exact h
  have hPy : ⟪tangentProjection S (X b) hy w, X b⟫_ℝ = 0 := by
    have : tangentProjection S (X b) hy w ∈ T := Submodule.starProjection_apply_mem _ _
    exact (Submodule.mem_orthogonal' _ _).1 hyT _ this |> fun h => by rw [real_inner_comm]; exact h
  have hc0 : c 0 = ⟪w, ν⟫_ℝ := by
    have h1 := congrArg (fun z => ⟪z, ν⟫_ℝ) hc
    simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, normalPart, inner_sub_left] at h1
    rw [hνn, hνy, hPν] at h1
    linarith
  have hc1 : c 1 = ⟪w, X b⟫_ℝ := by
    have h1 := congrArg (fun z => ⟪z, X b⟫_ℝ) hc
    simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, normalPart, inner_sub_left] at h1
    have hνy' : ⟪ν, X b⟫_ℝ = 0 := by rw [real_inner_comm]; exact hνy
    rw [hyn, hνy', hPy] at h1
    linarith
  rw [← hc, hc0, hc1]

end DG

end Cartan.RoundVar
