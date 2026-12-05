import Cartan.Lib.RoundSecondChart2

/-!
The chart Laplacian of a round hypersurface and the divergence of the ambient field `ũ ∇ũ`.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff InnerProductSpace Matrix
open Cartan.EuclidVar.Analysis.GeometricMeasure.Submanifold

namespace Cartan.RoundVar

open Cartan.Round

local notation "ee" i => EuclideanSpace.single i (1 : ℝ)

variable {n : ℕ} {S : Set (Space (n + 2))} {X : Space n → Space (n + 2)} {D : Set (Space n)}
  {b : Space n}

theorem tangentPart_eq_projection (hS : IsCompact S) (hpar : ParametrizesOn S X D) (hb : b ∈ D)
    (hy : X b ∈ S) (v : Space (n + 2)) :
    tangentPart X b v = tangentProjection S (X b) hy v := by
  have hA := chart_inj hpar hb
  have hP : tangentProjection S (X b) hy = fderiv ℝ X b ∘L Ring.inverse (gramOp (fderiv ℝ X b)) ∘L
      ContinuousLinearMap.adjoint (fderiv ℝ X b) :=
    (gram_inverse_range_starProjection n (n + 2) _ _ hA (tangentSpace_chart hS hpar hb hy)).2.2
  rw [hP, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, gramOp_inverse_adjoint hA,
    map_sum]
  unfold tangentPart tangentCoeffs
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_smul, first_eq]
  congr 1

theorem div_grad_identity (hsph : ∀ y ∈ S, ‖y‖ = 1) (hS : IsCompact S)
    (hpar : ParametrizesOn S X D) (hb : b ∈ D) (hy : X b ∈ S)
    {ν : Space (n + 2) → Space (n + 2)} (hν : UnitNormal n S ν)
    {u : Space (n + 2) → ℝ} (hu : SmoothAlong n S u)
    {ũ : Space (n + 2) → ℝ} (hũ : ContDiff ℝ (3 : ℕ) ũ) (hũS : ∀ z ∈ S, ũ z = u z) :
    tangentialDivergence S (fun z => ũ z • gradE ũ z) (X b) hy +
        ⟪ũ (X b) • gradE ũ (X b), meanCurvature S (X b) hy⟫_ℝ =
      ∑ i, ∑ j, (metric X b)⁻¹ i j * (fderiv ℝ (u ∘ X) b (ee i) * fderiv ℝ (u ∘ X) b (ee j)) +
        u (X b) * laplace X b (u ∘ X) := by
  have hA := chart_inj hpar hb
  have hXd := chart_differentiableAt hpar hb
  have hX2 := chart_fderiv_differentiableAt hpar hb
  have hũd : Differentiable ℝ ũ := hũ.differentiable (by norm_num)
  have hgr : ContDiff ℝ (2 : ℕ) (gradE ũ) := gradE_contDiff (m := 2) (by simpa using hũ)
  have hgrd : Differentiable ℝ (gradE ũ) := hgr.differentiable (by norm_num)
  have hN := normal_at_chart hsph hν hpar hb
  -- agreement of `ũ` and `u` along the chart
  have heqD : ∀ b' ∈ D, ũ (X b') = u (X b') := fun b' hb' => hũS _ (chart_mem hpar hb')
  have hloc : ∀ b' ∈ D, ũ ∘ X =ᶠ[𝓝 b'] u ∘ X := fun b' hb' =>
    Filter.eventually_of_mem (hpar.1.mem_nhds hb') fun b'' hb'' => heqD b'' hb''
  have hfX : ∀ b' ∈ D, ∀ v, fderiv ℝ ũ (X b') (fderiv ℝ X b' v) = fderiv ℝ (u ∘ X) b' v := by
    intro b' hb' v
    have h1 : fderiv ℝ (ũ ∘ X) b' = (fderiv ℝ ũ (X b')).comp (fderiv ℝ X b') :=
      fderiv_comp b' (hũd _) (chart_differentiableAt hpar hb')
    rw [← (hloc b' hb').fderiv_eq, h1]
    rfl
  set ui : Fin n → ℝ := fun i => fderiv ℝ (u ∘ X) b (ee i)
  set M := (metric X b)⁻¹
  -- the divergence term
  have hdivterm : ∀ i j, ⟪first X b i, fderiv ℝ (fun z => ũ z • gradE ũ z) (X b) (first X b j)⟫_ℝ =
      ũ (X b) * (second (u ∘ X) b j i - fderiv ℝ ũ (X b) (fderiv ℝ (fderiv ℝ X) b (ee j) (ee i))) +
        ui j * ui i := by
    intro i j
    have hũX : DifferentiableAt ℝ (ũ ∘ X) b := (hũd _).comp b hXd
    have hgX : DifferentiableAt ℝ (gradE ũ ∘ X) b := (hgrd _).comp b hXd
    rw [first_eq, first_eq, fderiv_ambient_chart (Y := fun z => ũ z • gradE ũ z) hpar hb
      ((hũd _).smul (hgrd _)) (Z := (ũ ∘ X) • (gradE ũ ∘ X)) (Eventually.of_forall fun _ => rfl),
      fderiv_smul hũX hgX]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply, Function.comp_apply, inner_add_right, inner_smul_right]
    have h1 : fderiv ℝ (ũ ∘ X) b (ee j) = ui j := by
      rw [(hloc b hb).fderiv_eq]
    have h2 : ⟪fderiv ℝ X b (ee i), gradE ũ (X b)⟫_ℝ = ui i := by
      rw [real_inner_comm, inner_gradE, hfX b hb]
    -- derivative of the tangential component of the gradient
    set g : Space n → ℝ := fun b' => ⟪fderiv ℝ X b' (ee i), gradE ũ (X b')⟫_ℝ
    have hg : (fun b' => fderiv ℝ (u ∘ X) b' (ee i)) =ᶠ[𝓝 b] g := by
      filter_upwards [hpar.1.mem_nhds hb] with b' hb'
      simp only [g]
      rw [real_inner_comm, inner_gradE, hfX b' hb']
    have hF : DifferentiableAt ℝ (fun b' => fderiv ℝ X b' (ee i)) b :=
      hX2.clm_apply (differentiableAt_const _)
    have hgd : HasFDerivAt g _ b := hF.hasFDerivAt.inner ℝ hgX.hasFDerivAt
    have h3 : fderiv ℝ g b (ee j) = ⟪fderiv ℝ X b (ee i), fderiv ℝ (gradE ũ ∘ X) b (ee j)⟫_ℝ +
        ⟪fderiv ℝ (fderiv ℝ X) b (ee j) (ee i), gradE ũ (X b)⟫_ℝ := by
      rw [hgd.fderiv]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        fderivInnerCLM_apply, Function.comp_apply]
      rw [fderiv_apply_const hX2]
    have h4 : fderiv ℝ g b (ee j) = second (u ∘ X) b j i := by
      rw [← hg.fderiv_eq]
      rfl
    have h5 : ⟪fderiv ℝ (fderiv ℝ X) b (ee j) (ee i), gradE ũ (X b)⟫_ℝ =
        fderiv ℝ ũ (X b) (fderiv ℝ (fderiv ℝ X) b (ee j) (ee i)) := by
      rw [real_inner_comm, inner_gradE]
    rw [h1, h2]
    have : ⟪fderiv ℝ X b (ee i), fderiv ℝ (gradE ũ ∘ X) b (ee j)⟫_ℝ =
        second (u ∘ X) b j i - fderiv ℝ ũ (X b) (fderiv ℝ (fderiv ℝ X) b (ee j) (ee i)) := by
      rw [← h4, h3, h5]; ring
    rw [this, heqD b hb]
  have hdiv : tangentialDivergence S (fun z => ũ z • gradE ũ z) (X b) hy =
      ∑ i, ∑ j, M i j * (ui i * ui j) + u (X b) * ∑ i, ∑ j, M i j *
        (second (u ∘ X) b j i - fderiv ℝ ũ (X b) (fderiv ℝ (fderiv ℝ X) b (ee j) (ee i))) := by
    rw [tangentialDivergence_chart hS hpar hb hy, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hdivterm, heqD b hb]
    ring
  -- the mean curvature term
  have hH : ⟪ũ (X b) • gradE ũ (X b), meanCurvature S (X b) hy⟫_ℝ =
      u (X b) * (mean X b (ν (X b)) * fderiv ℝ ũ (X b) (ν (X b)) -
        (n : ℝ) * fderiv ℝ ũ (X b) (X b)) := by
    rw [meanCurvature_chart hsph hS hpar hb hy hN, inner_smul_left, inner_gradE, heqD b hb]
    simp only [map_sub, map_smul, smul_eq_mul, RCLike.conj_to_real]
  -- the Laplacian
  have hlapterm : ∀ i j, second (u ∘ X) b i j -
      ∑ k, tangentCoeffs X b (second X b i j) k * first (u ∘ X) b k =
      (second (u ∘ X) b i j - fderiv ℝ ũ (X b) (fderiv ℝ (fderiv ℝ X) b (ee i) (ee j))) +
        ⟪fderiv ℝ (fderiv ℝ X) b (ee i) (ee j), ν (X b)⟫_ℝ * fderiv ℝ ũ (X b) (ν (X b)) -
        gramM (fderiv ℝ X b) j i * fderiv ℝ ũ (X b) (X b) := by
    intro i j
    have hsum : ∑ k, tangentCoeffs X b (second X b i j) k * first (u ∘ X) b k =
        fderiv ℝ ũ (X b) (tangentPart X b (second X b i j)) := by
      unfold tangentPart
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, smul_eq_mul, first_eq, hfX b hb]
      rfl
    rw [hsum, tangentPart_eq_projection hS hpar hb hy]
    have hproj : tangentProjection S (X b) hy (second X b i j) =
        second X b i j - normalPart S (X b) hy (second X b i j) := by
      unfold normalPart; abel
    rw [hproj, normalPart_chart hsph hS hpar hb hy hN, second_eq hX2,
      chart_second_perp hsph hpar hb]
    simp only [map_sub, map_add, map_smul, smul_eq_mul, gramM, Matrix.of_apply]
    ring
  have hsymM : ∀ i j, M i j = M j i := fun i j => by
    simp only [M, metric_eq_gramM]; exact gramM_inv_symm hA i j
  have hB : ∑ i, ∑ j, M i j * ⟪fderiv ℝ (fderiv ℝ X) b (ee i) (ee j), ν (X b)⟫_ℝ =
      mean X b (ν (X b)) := by
    rw [mean_eq_sum hpar hb, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [hsymM]
  have hG : ∑ i, ∑ j, M i j * gramM (fderiv ℝ X b) j i = n := by
    rw [← sum_gramM_inv_gramM hA]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hsymM]
    rfl
  have hlap : laplace X b (u ∘ X) =
      ∑ i, ∑ j, M i j * (second (u ∘ X) b i j -
          fderiv ℝ ũ (X b) (fderiv ℝ (fderiv ℝ X) b (ee i) (ee j))) +
        mean X b (ν (X b)) * fderiv ℝ ũ (X b) (ν (X b)) - (n : ℝ) * fderiv ℝ ũ (X b) (X b) := by
    unfold laplace
    simp_rw [hlapterm]
    rw [← hB, ← hG, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hT : ∑ i, ∑ j, M i j * (second (u ∘ X) b j i -
        fderiv ℝ ũ (X b) (fderiv ℝ (fderiv ℝ X) b (ee j) (ee i))) =
      ∑ i, ∑ j, M i j * (second (u ∘ X) b i j -
        fderiv ℝ ũ (X b) (fderiv ℝ (fderiv ℝ X) b (ee i) (ee j))) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [hsymM]
  rw [hdiv, hH, hlap, hT]
  ring

end Cartan.RoundVar
