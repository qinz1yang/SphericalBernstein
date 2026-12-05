import Cartan.Lib.CylinderLiftDefining
import Cartan.Lib.CurveSecondDerivatives

/-!
First and second derivatives of the defining function `equation ∘ liftInverse` of the lifted
level at a point `location t θ dir`, computed along straight lines.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff InnerProductSpace

namespace Cartan.Cylinder

open Cartan.Round Cartan.Calculus

section Lines

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable {F' : Type*} [NormedAddCommGroup F'] [InnerProductSpace ℝ F']

lemma eventually_line_ne (x u : F) (hx : x ≠ 0) : ∀ᶠ s in 𝓝 (0:ℝ), x + s • u ≠ 0 := by
  have hc : Continuous (fun s : ℝ => x + s • u) :=
    continuous_const.add (continuous_id.smul continuous_const)
  exact hc.continuousAt.eventually_ne (by simpa using hx)

lemma hasDerivAt_line (x u : F) (s : ℝ) : HasDerivAt (fun s : ℝ => x + s • u) u s := by
  simpa using ((hasDerivAt_id s).smul_const u).const_add x

lemma normalize_line' (x u : F) (hx : x ≠ 0) :
    ∃ N1 : ℝ → F,
      (∀ᶠ s in 𝓝 (0:ℝ), HasDerivAt (fun s : ℝ => ‖x + s • u‖⁻¹ • (x + s • u)) (N1 s) s) ∧
      N1 0 = ‖x‖⁻¹ • u - (⟪x, u⟫_ℝ / ‖x‖ ^ 3) • x ∧
      HasDerivAt N1 ((3 * ⟪x, u⟫_ℝ ^ 2 / ‖x‖ ^ 5 - ‖u‖ ^ 2 / ‖x‖ ^ 3) • x -
        (2 * ⟪x, u⟫_ℝ / ‖x‖ ^ 3) • u) 0 := by
  have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx
  refine ⟨fun s => ‖x + s • u‖⁻¹ • u +
    (-(⟪x + s • u, u⟫_ℝ / ‖x + s • u‖) / ‖x + s • u‖ ^ 2) • (x + s • u), ?_, ?_, ?_⟩
  · filter_upwards [eventually_line_ne x u hx] with s hs
    have hr := hasDerivAt_norm_line' x u s hs
    have hinv := hr.inv (norm_ne_zero_iff.2 hs)
    exact hinv.smul (hasDerivAt_line x u s)
  · simp only [zero_smul, add_zero]
    match_scalars <;> field_simp <;> ring
  · have hnz : ‖x + (0:ℝ) • u‖ ≠ 0 := by simpa using hx
    have hr0 := hasDerivAt_norm_line' x u 0 (by simpa using hx)
    have hr1 := hasDerivAt_norm_line_deriv' x u hx
    have h1 := (hr0.inv hnz).smul_const u
    have h2 := ((hr1.neg).div (hr0.fun_pow 2) (pow_ne_zero 2 hnz)).smul (hasDerivAt_line x u 0)
    have h3 := h1.add h2
    convert h3 using 1
    simp only [zero_smul, add_zero, Pi.div_apply, Pi.neg_apply, Pi.inv_apply, Pi.pow_apply,
      Pi.smul_apply']
    match_scalars <;> field_simp <;> ring

lemma arsinh_ratio_line' (a w : F) (x u : F') (t α β : ℝ) (ht : 0 < t)
    (ha : ‖a‖ = Real.tanh t) (hx : ‖x‖ = (Real.cosh t)⁻¹) (haw : ⟪a, w⟫_ℝ = Real.tanh t * α)
    (hxu : ⟪x, u⟫_ℝ = (Real.cosh t)⁻¹ * β) :
    ∃ T1 : ℝ → ℝ,
      (∀ᶠ s in 𝓝 (0:ℝ), HasDerivAt (fun s : ℝ => Real.arsinh (‖a + s • w‖ / ‖x + s • u‖)) (T1 s) s) ∧
      T1 0 = α - Real.sinh t * β ∧
      HasDerivAt T1 (Real.cosh t / Real.sinh t * (‖w‖ ^ 2 - α ^ 2) - 2 * Real.cosh t * α * β
        + Real.sinh t * Real.cosh t * (3 * β ^ 2 - ‖u‖ ^ 2)
        - Real.sinh t / Real.cosh t * (α - Real.sinh t * β) ^ 2) 0 := by
  have hc := Real.cosh_pos t
  have hs := Real.sinh_pos_iff.2 ht
  have htanh : Real.tanh t = Real.sinh t / Real.cosh t := Real.tanh_eq_sinh_div_cosh t
  have hth : 0 < Real.tanh t := by rw [htanh]; positivity
  have ha0 : a ≠ 0 := by rw [← norm_pos_iff, ha]; exact hth
  have hx0 : x ≠ 0 := by rw [← norm_pos_iff, hx]; positivity
  set T1 : ℝ → ℝ := fun s => (Real.sqrt (1 + (‖a + s • w‖ / ‖x + s • u‖) ^ 2))⁻¹ •
    (((⟪a + s • w, w⟫_ℝ / ‖a + s • w‖) * ‖x + s • u‖ - ‖a + s • w‖ * (⟪x + s • u, u⟫_ℝ / ‖x + s • u‖))
      / ‖x + s • u‖ ^ 2) with hT1
  have hsq : Real.sqrt (1 + (Real.tanh t / (Real.cosh t)⁻¹) ^ 2) = Real.cosh t := by
    rw [htanh, show Real.sinh t / Real.cosh t / (Real.cosh t)⁻¹ = Real.sinh t by field_simp,
      add_comm, ← Real.cosh_sq]
    exact Real.sqrt_sq hc.le
  refine ⟨T1, ?_, ?_, ?_⟩
  · filter_upwards [eventually_line_ne a w ha0, eventually_line_ne x u hx0] with s hsa hsx
    have hq := hasDerivAt_norm_line' a w s hsa
    have hr := hasDerivAt_norm_line' x u s hsx
    exact (hq.div hr (norm_ne_zero_iff.2 hsx)).arsinh
  · simp only [hT1, zero_smul, add_zero, smul_eq_mul]
    rw [ha, hx, haw, hxu, hsq, htanh]
    field_simp
  · have hq0 := hasDerivAt_norm_line' a w 0 (by simpa using ha0)
    have hr0 := hasDerivAt_norm_line' x u 0 (by simpa using hx0)
    have hq1 := hasDerivAt_norm_line_deriv' a w ha0
    have hr1 := hasDerivAt_norm_line_deriv' x u hx0
    have hnz : ‖x + (0:ℝ) • u‖ ≠ 0 := by simpa using hx0
    have hρ := hq0.div hr0 hnz
    have hρ1 := ((hq1.mul hr0).sub (hq0.mul hr1)).div (hr0.fun_pow 2) (pow_ne_zero 2 hnz)
    have hsq0 : (1 + (‖a + (0:ℝ) • w‖ / ‖x + (0:ℝ) • u‖) ^ 2) ≠ 0 := by positivity
    have hS := ((hρ.fun_pow 2).const_add 1).sqrt hsq0
    have hSnz : Real.sqrt (1 + (‖a + (0:ℝ) • w‖ / ‖x + (0:ℝ) • u‖) ^ 2) ≠ 0 := by positivity
    have hSi := hS.inv hSnz
    have h := hSi.smul hρ1
    convert h using 1
    simp only [zero_smul, add_zero, smul_eq_mul, Pi.div_apply, Pi.mul_apply, Pi.sub_apply,
      Pi.inv_apply, Pi.pow_apply]
    rw [ha, hx, haw, hxu, hsq, htanh]
    have hcc : Real.cosh t ^ 2 = Real.cosh t ^ 3 * (Real.cosh t)⁻¹ := by field_simp
    field_simp
    linear_combination (4 * Real.sinh t ^ 2 * β ^ 2 - 4 * α * Real.sinh t * β) * hcc

end Lines

/-! ### The tangent map and the curvature term -/

/-- The derivative of `liftInverse` at `location t θ dir`. -/
def liftTangent (dim : ℕ) (t : ℝ) (θ : Space 6) (dir : Space dim) (v : Space (dim + 6)) : Space 7 :=
  appendReal (Real.cosh t • (nonaxial dim v - ⟪θ, nonaxial dim v⟫_ℝ • θ))
    (⟪dir, axialPart dim v⟫_ℝ - Real.sinh t * ⟪θ, nonaxial dim v⟫_ℝ)

/-- The second derivative of `liftInverse` at `location t θ dir` along `v`. -/
def liftCurvature (dim : ℕ) (t : ℝ) (θ : Space 6) (dir : Space dim) (v : Space (dim + 6)) :
    Space 7 :=
  appendReal (Real.cosh t ^ 2 • ((3 * ⟪θ, nonaxial dim v⟫_ℝ ^ 2 - ‖nonaxial dim v‖ ^ 2) • θ -
      (2 * ⟪θ, nonaxial dim v⟫_ℝ) • nonaxial dim v))
    (Real.cosh t / Real.sinh t * (‖axialPart dim v‖ ^ 2 - ⟪dir, axialPart dim v⟫_ℝ ^ 2)
      - 2 * Real.cosh t * ⟪dir, axialPart dim v⟫_ℝ * ⟪θ, nonaxial dim v⟫_ℝ
      + Real.sinh t * Real.cosh t * (3 * ⟪θ, nonaxial dim v⟫_ℝ ^ 2 - ‖nonaxial dim v‖ ^ 2)
      - Real.sinh t / Real.cosh t *
        (⟪dir, axialPart dim v⟫_ℝ - Real.sinh t * ⟪θ, nonaxial dim v⟫_ℝ) ^ 2)

lemma liftInverse_line {dim : ℕ} {t : ℝ} {θ : Space 6} {dir : Space dim} (ht : 0 < t)
    (hθ : ‖θ‖ = 1) (hdir : ‖dir‖ = 1) (v : Space (dim + 6)) :
    ∃ c1 : ℝ → Space 7,
      (∀ᶠ s in 𝓝 (0:ℝ), HasDerivAt (fun s : ℝ => liftInverse dim (location t θ dir + s • v)) (c1 s) s) ∧
      c1 0 = liftTangent dim t θ dir v ∧ HasDerivAt c1 (liftCurvature dim t θ dir v) 0 := by
  have hc := Real.cosh_pos t
  have hth := tanh_pos_of_pos'' ht
  set x : Space 6 := (Real.cosh t)⁻¹ • θ with hxdef
  set a : Space dim := Real.tanh t • dir with hadef
  set u := nonaxial dim v with hudef
  set w := axialPart dim v with hwdef
  have hx : ‖x‖ = (Real.cosh t)⁻¹ := by
    rw [hxdef, norm_smul, hθ, mul_one, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hc)]
  have ha : ‖a‖ = Real.tanh t := by
    rw [hadef, norm_smul, hdir, mul_one, Real.norm_eq_abs, abs_of_pos hth]
  have hx0 : x ≠ 0 := by rw [← norm_pos_iff, hx]; positivity
  have hxu : ⟪x, u⟫_ℝ = (Real.cosh t)⁻¹ * ⟪θ, u⟫_ℝ := by rw [hxdef, real_inner_smul_left]
  have haw : ⟪a, w⟫_ℝ = Real.tanh t * ⟪dir, w⟫_ℝ := by rw [hadef, real_inner_smul_left]
  obtain ⟨N1, hN, hN0, hN2⟩ := normalize_line' x u hx0
  obtain ⟨T1, hT, hT0, hT2⟩ := arsinh_ratio_line' a w x u t ⟪dir, w⟫_ℝ ⟪θ, u⟫_ℝ ht ha hx haw hxu
  have hfun : (fun s : ℝ => liftInverse dim (location t θ dir + s • v)) =
      appendRealL ∘ (fun s : ℝ => (‖x + s • u‖⁻¹ • (x + s • u),
        Real.arsinh (‖a + s • w‖ / ‖x + s • u‖))) := by
    funext s
    simp only [Function.comp_apply, appendRealL_apply, liftInverse, nonaxial_add', axialPart_add']
    unfold location
    rw [nonaxial_join', axialPart_join']
  refine ⟨fun s => appendReal (N1 s) (T1 s), ?_, ?_, ?_⟩
  · filter_upwards [hN, hT] with s hNs hTs
    rw [hfun]
    have := appendRealL.hasFDerivAt.comp_hasDerivAt s (hNs.prodMk hTs)
    simpa using this
  · simp only [liftTangent, hN0, hT0, ← hudef, ← hwdef]
    congr 1
    rw [hx, hxu, hxdef]
    match_scalars <;> field_simp <;> ring
  · have := appendRealL.hasFDerivAt.comp_hasDerivAt (0:ℝ) (hN2.prodMk hT2)
    have h2 : HasDerivAt (fun s => appendReal (N1 s) (T1 s)) (appendRealL
        ((3 * ⟪x, u⟫_ℝ ^ 2 / ‖x‖ ^ 5 - ‖u‖ ^ 2 / ‖x‖ ^ 3) • x - (2 * ⟪x, u⟫_ℝ / ‖x‖ ^ 3) • u,
        Real.cosh t / Real.sinh t * (‖w‖ ^ 2 - ⟪dir, w⟫_ℝ ^ 2) - 2 * Real.cosh t * ⟪dir, w⟫_ℝ * ⟪θ, u⟫_ℝ
        + Real.sinh t * Real.cosh t * (3 * ⟪θ, u⟫_ℝ ^ 2 - ‖u‖ ^ 2)
        - Real.sinh t / Real.cosh t * (⟪dir, w⟫_ℝ - Real.sinh t * ⟪θ, u⟫_ℝ) ^ 2)) 0 := by
      have hf2 : (fun s => appendReal (N1 s) (T1 s)) = appendRealL ∘ (fun s => (N1 s, T1 s)) := by
        funext s; simp
      rw [hf2]
      exact this
    convert h2 using 1
    simp only [liftCurvature, appendRealL_apply, ← hudef, ← hwdef]
    congr 1
    rw [hx, hxu, hxdef]
    match_scalars <;> field_simp <;> ring

/-- Gradient and Hessian of the defining function at a lifted point. -/
theorem liftDefining_derivs {dim : ℕ} {domain : Set (Space 7)} {equation : Space 7 → ℝ}
    (hdom : IsOpen domain) (hsm : ContDiffOn ℝ smoothOrder equation domain)
    {t : ℝ} {θ : Space 6} {dir : Space dim} (ht : 0 < t) (hθ : ‖θ‖ = 1) (hdir : ‖dir‖ = 1)
    (hp : appendReal θ t ∈ domain) (v : Space (dim + 6)) :
    fderiv ℝ (liftDefining dim equation) (location t θ dir) v =
        fderiv ℝ equation (appendReal θ t) (liftTangent dim t θ dir v) ∧
    fderiv ℝ (fderiv ℝ (liftDefining dim equation)) (location t θ dir) v v =
      fderiv ℝ (fderiv ℝ equation) (appendReal θ t) (liftTangent dim t θ dir v)
          (liftTangent dim t θ dir v) +
        fderiv ℝ equation (appendReal θ t) (liftCurvature dim t θ dir v) := by
  set y := location t θ dir with hy
  have hlev : y ∈ liftedLevel dim {appendReal θ t} (fun _ => (0:ℝ)) := by
    have h1 : appendReal θ t ∈ levels {appendReal θ t} (fun _ => (0:ℝ)) := by
      refine ⟨rfl, ?_, ?_, rfl⟩
      · simpa using ht
      · simpa using hθ
    have := location_mem_level h1 hdir
    simpa using this
  obtain ⟨_, hax, hnx, _, _⟩ := (mem_liftedLevel_iff y).1 hlev
  have hinv : liftInverse dim y = appendReal θ t := liftInverse_location ht hθ hdir
  have hyD : y ∈ liftDomain dim domain := ⟨hax, hnx, by rw [hinv]; exact hp⟩
  have hG : ContDiffAt ℝ 2 (liftDefining dim equation) y :=
    (contDiffAt_liftDefining hdom hsm hyD).of_le (by simp)
  have heq : ContDiffAt ℝ 2 equation (appendReal θ t) :=
    (hsm.contDiffAt (hdom.mem_nhds hp)).of_le (by simp)
  obtain ⟨c1, hc, hc0, hc2⟩ := liftInverse_line ht hθ hdir v
  obtain ⟨E1, E2⟩ := line_second' (liftDefining dim equation) y v hG
  have heq' : ContDiffAt ℝ 2 equation (liftInverse dim (y + (0:ℝ) • v)) := by
    simpa [hinv] using heq
  obtain ⟨F1, F2⟩ := curve_second' equation (fun s => liftInverse dim (y + s • v)) c1
    (liftCurvature dim t θ dir v) heq' hc hc2
  simp only [zero_smul, add_zero, hinv, hc0] at F2
  refine ⟨?_, ?_⟩
  · have e1 : HasDerivAt (fun s : ℝ => liftDefining dim equation (y + s • v))
        (fderiv ℝ (liftDefining dim equation) y v) 0 := by
      simpa using E1.self_of_nhds
    have e2 : HasDerivAt (fun s : ℝ => liftDefining dim equation (y + s • v))
        (fderiv ℝ equation (appendReal θ t) (liftTangent dim t θ dir v)) 0 := by
      have := F1.self_of_nhds
      simp only [zero_smul, add_zero, hinv, hc0] at this
      exact this
    exact e1.unique e2
  · exact second_deriv_unique' E1 F1 E2 F2

end Cartan.Cylinder
