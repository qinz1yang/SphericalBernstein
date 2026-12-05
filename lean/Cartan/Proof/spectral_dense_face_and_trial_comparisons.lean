import Mathlib
import Cartan.Defs
import Cartan.Lib.SpectralFormIndex
import Cartan.Spec.spectral_dense_face_and_trial_comparisons

namespace Cartan.Proof

open Cartan.Spectral Filter Topology

namespace DenseFaceTrial

/-- A linear map from coefficients on which the form is strictly negative off zero gives a
negative plane of the full dimension. -/
theorem plane_of_map {V : Type*} [AddCommGroup V] [Module ℝ V] (value : V → ℝ)
    (h0 : value 0 = 0) {n : ℕ} (f : (Fin n → ℝ) →ₗ[ℝ] V)
    (hf : ∀ x, x ≠ 0 → value (f x) < 0) : HasNegativePlane value n := by
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    by_contra hne
    have := hf x hne
    rw [LinearMap.mem_ker.mp hx, h0] at this
    exact lt_irrefl _ this
  refine ⟨LinearMap.range f, inferInstance, ?_, ?_⟩
  · rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
  · rintro v ⟨x, rfl⟩ hv
    apply hf
    rintro rfl
    exact hv (map_zero f)

/-- A negative plane is parametrized by an injective linear map from coefficients. -/
theorem map_of_plane {V : Type*} [AddCommGroup V] [Module ℝ V] (value : V → ℝ) {n : ℕ}
    (h : HasNegativePlane value n) :
    ∃ f : (Fin n → ℝ) →ₗ[ℝ] V, ∀ x, x ≠ 0 → value (f x) < 0 := by
  obtain ⟨P, hfin, hrank, hneg⟩ := h
  let b : Module.Basis (Fin n) ℝ P := Module.finBasisOfFinrankEq ℝ P hrank
  refine ⟨P.subtype ∘ₗ b.equivFun.symm.toLinearMap, fun x hx => ?_⟩
  apply hneg
  · exact (b.equivFun.symm x).2
  · intro h0
    apply hx
    have : b.equivFun.symm x = 0 := Subtype.ext h0
    exact b.equivFun.symm.injective (this.trans (map_zero _).symm)

variable {Energy : Type*} [NormedAddCommGroup Energy] [InnerProductSpace ℝ Energy]

theorem shiftedValue_zero (operator : Energy →L[ℝ] Energy) (cut : ℝ) :
    shiftedValue operator cut 0 = 0 := by
  simp [shiftedValue]

theorem shiftedValue_smul (operator : Energy →L[ℝ] Energy) (cut s : ℝ) (v : Energy) :
    shiftedValue operator cut (s • v) = s ^ 2 * shiftedValue operator cut v := by
  simp only [shiftedValue, map_smul, inner_smul_left, inner_smul_right, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, RCLike.conj_to_real]
  ring

theorem continuous_shiftedValue (operator : Energy →L[ℝ] Energy) (cut : ℝ) :
    Continuous (shiftedValue operator cut) := by
  unfold shiftedValue
  fun_prop

theorem matrixValue_zero {size : ℕ} (matrix : Matrix (Fin size) (Fin size) ℝ) :
    matrixValue matrix 0 = 0 := by
  simp [matrixValue]

end DenseFaceTrial

open DenseFaceTrial in
theorem spectral_dense_face_and_trial_comparisons :
    Cartan.Spec.spectral_dense_face_and_trial_comparisons := by
  intro Energy _ _ operator
  refine ⟨?_, ?_⟩
  · intro core size count cut face matrix hdense hcomp hindex hplane
    apply hindex
    set n := count + 1
    set q := shiftedValue operator cut with hq_def
    obtain ⟨f, hf⟩ := map_of_plane q hplane
    -- generators of the plane
    let b : Fin n → Energy := fun i => f (fun j => if i = j then 1 else 0)
    have hfb : ∀ x, f x = ∑ i, x i • b i := fun x => LinearMap.pi_apply_eq_sum_univ f x
    let Φ : (Fin n → Energy) → (Fin n → ℝ) → ℝ := fun c x => q (∑ i, x i • c i)
    have hΦcont : Continuous (fun p : (Fin n → Energy) × (Fin n → ℝ) => Φ p.1 p.2) := by
      have hqc := continuous_shiftedValue operator cut
      have : Continuous (fun p : (Fin n → Energy) × (Fin n → ℝ) => ∑ i, p.2 i • p.1 i) := by
        fun_prop
      exact hqc.comp this
    let K : Set (Fin n → ℝ) := Metric.sphere 0 1
    have hK : IsCompact K := isCompact_sphere 0 1
    have hev : ∀ᶠ c in 𝓝 b, ∀ y ∈ K, Φ c y < 0 := by
      apply hK.eventually_forall_of_forall_eventually
      intro y hy
      have hy0 : y ≠ 0 := by
        rintro rfl
        simp [K] at hy
      have hneg : Φ b y < 0 := by
        have := hf y hy0
        rw [hfb] at this
        exact this
      exact (isOpen_lt hΦcont continuous_const).mem_nhds hneg
    have hDdense : Dense (Set.univ.pi fun _ : Fin n => (core : Set Energy)) :=
      dense_pi Set.univ fun _ _ => hdense
    obtain ⟨c, hcD, hcU⟩ := hDdense.inter_nhds_nonempty hev
    have hc : ∀ i, c i ∈ core := fun i => hcD i (Set.mem_univ i)
    have hneg : ∀ x : Fin n → ℝ, x ≠ 0 → q (∑ i, x i • c i) < 0 := by
      intro x hx
      have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hy : ‖x‖⁻¹ • x ∈ K := by
        simp [K, norm_smul, hr.ne']
      have := hcU _ hy
      simp only [Φ, Pi.smul_apply, smul_eq_mul, mul_smul] at this
      rw [← Finset.smul_sum] at this
      have h2 := shiftedValue_smul operator cut ‖x‖⁻¹ (∑ i, x i • c i)
      rw [← hq_def] at h2
      rw [h2] at this
      have hpos : 0 < (‖x‖⁻¹) ^ 2 := by positivity
      exact neg_of_mul_neg_right this hpos.le
    let c' : Fin n → core := fun i => ⟨c i, hc i⟩
    let L : (Fin n → ℝ) →ₗ[ℝ] core := Fintype.linearCombination ℝ c'
    have hL : ∀ x, ((L x : core) : Energy) = ∑ i, x i • c i := by
      intro x
      simp [L, Fintype.linearCombination_apply, c']
    refine plane_of_map (matrixValue matrix) (matrixValue_zero matrix) (face ∘ₗ L) ?_
    intro x hx
    calc matrixValue matrix ((face ∘ₗ L) x) = matrixValue matrix (face (L x)) := rfl
      _ ≤ q ((L x : core) : Energy) := hcomp (L x)
      _ < 0 := by rw [hL]; exact hneg x hx
  · intro size count cut trial matrix hcomp hplane
    obtain ⟨g, hg⟩ := map_of_plane _ hplane
    refine plane_of_map _ (shiftedValue_zero operator cut) (trial ∘ₗ g) ?_
    intro x hx
    exact lt_of_le_of_lt (hcomp (g x)) (hg x hx)

end Cartan.Proof
