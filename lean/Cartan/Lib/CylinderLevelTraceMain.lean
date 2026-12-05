import Cartan.Lib.CylinderLevelTraceClosing

/-!
The main trace identity for the lifted level.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff InnerProductSpace

namespace Cartan.Cylinder

open Cartan.Round

lemma productGradient_appendReal (equation : Space 7 → ℝ) (θ : Space 6) (t : ℝ) :
    productGradient equation (appendReal θ t) =
      gradVec equation (appendReal θ t) -
        ⟪gradVec equation (appendReal θ t), appendReal θ 0⟫_ℝ • appendReal θ 0 := by
  simp only [productGradient, horizontal_appendReal]
  rfl

lemma norm_appendReal_zero {θ : Space 6} (hθ : ‖θ‖ = 1) : ‖appendReal θ 0‖ = 1 := by
  have h : ‖appendReal θ 0‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_appendReal, real_inner_self_eq_norm_sq, hθ]; norm_num
  have h0 := norm_nonneg (appendReal θ 0)
  nlinarith

lemma sum_norm_horizontal_axis : ∑ c : Fin 7, ‖horizontal (axis c)‖ ^ 2 = 6 := by
  have h1 : ∀ j : Fin 6, horizontal (axis (Fin.castSucc j) : Space 7) = axis j := by
    intro j; ext i; simp [horizontal, axis]
  have h2 : horizontal (axis (Fin.last 6) : Space 7) = 0 := by
    ext i
    simp only [horizontal, axis, PiLp.toLp_apply, PiLp.single_apply, PiLp.zero_apply]
    rw [if_neg (Fin.castSucc_ne_last i)]
  rw [Fin.sum_univ_castSucc, h2]
  simp only [h1, norm_axis', norm_zero]
  norm_num

lemma alg_sum_const (S C d : ℝ) (hS : 0 < S) (hC : 0 < C) (hSC : C ^ 2 = S ^ 2 + 1) :
    C / S * d + (-(C / S) - S / C) * 1 + (-2 * C + 2 * S ^ 2 / C) * 0 + (3 * S * C - S ^ 3 / C) * 1
      + (-(S * C)) * 6 = C / S * (d - 1) - 4 * S * C := by
  field_simp
  linear_combination (S ^ 2) * hSC

lemma alg_drift (S C d : ℝ) (hS : 0 < S) (hC : 0 < C) (hSC : C ^ 2 = S ^ 2 + 1) :
    C ^ 2 * ((d - 1) / (S / C) - (d + 4) * (S / C)) = C / S * (d - 1) - 5 * S * C := by
  field_simp
  linear_combination (d - 1) * S ^ 0 * hSC

lemma alg_normal (S C P gt a h2 c : ℝ) (hS : 0 < S) (hC : 0 < C) (hP : 0 < P)
    (hSC : C ^ 2 = S ^ 2 + 1) (hc : c = (C * P)⁻¹) :
    C ^ 2 * ((3 * (-(c * S * gt)) ^ 2 - c ^ 2 * (C ^ 2 * h2 + S ^ 2 * gt ^ 2)) * a
        - 2 * (-(c * S * gt)) * (c * (C * h2 - S * gt * a))) +
      gt * (C / S * (c ^ 2 * gt ^ 2)
        + (-(C / S) - S / C) * (c * gt) ^ 2
        + (-2 * C + 2 * S ^ 2 / C) * ((c * gt) * (-(c * S * gt)))
        + (3 * S * C - S ^ 3 / C) * (-(c * S * gt)) ^ 2
        + (-(S * C)) * (c ^ 2 * (C ^ 2 * h2 + S ^ 2 * gt ^ 2))) =
      C ^ 2 * (h2 / P ^ 2) * (2 * (S / C) * gt - a) + gt * S * C * (gt ^ 2 - h2) / P ^ 2 := by
  subst hc
  field_simp
  linear_combination (-(S ^ 2 * gt ^ 3 * (C ^ 2 - S ^ 2 - 1))) * hSC

lemma sum_fderiv_liftCurvature {dim : ℕ} (equation : Space 7 → ℝ) (point : Space 7) (t : ℝ)
    {θ : Space 6} (hθ : ‖θ‖ = 1) {dir : Space dim} (hdir : ‖dir‖ = 1) :
    ∑ b, fderiv ℝ equation point (liftCurvature dim t θ dir (axis b)) =
      Real.cosh t ^ 2 * ((3 * 1 - 6) * ⟪horizontal (gradVec equation point), θ⟫_ℝ -
          2 * ⟪horizontal (gradVec equation point), θ⟫_ℝ) +
      first equation point (Fin.last 6) *
        (Real.cosh t / Real.sinh t * dim + (-(Real.cosh t / Real.sinh t) - Real.sinh t / Real.cosh t) * 1
          + (-2 * Real.cosh t + 2 * Real.sinh t ^ 2 / Real.cosh t) * 0
          + (3 * Real.sinh t * Real.cosh t - Real.sinh t ^ 3 / Real.cosh t) * 1
          + (-(Real.sinh t * Real.cosh t)) * 6) := by
  simp only [fderiv_liftCurvature]
  have key : ∀ b : Fin (dim + 6),
      Real.cosh t ^ 2 * ((3 * ⟪θ, nonaxial dim (axis b)⟫_ℝ ^ 2 - ‖nonaxial dim (axis b)‖ ^ 2) *
          ⟪horizontal (gradVec equation point), θ⟫_ℝ -
        2 * ⟪θ, nonaxial dim (axis b)⟫_ℝ *
          ⟪horizontal (gradVec equation point), nonaxial dim (axis b)⟫_ℝ) +
      first equation point (Fin.last 6) *
        (Real.cosh t / Real.sinh t * ‖axialPart dim (axis b)‖ ^ 2
          + (-(Real.cosh t / Real.sinh t) - Real.sinh t / Real.cosh t) *
            ⟪dir, axialPart dim (axis b)⟫_ℝ ^ 2
          + (-2 * Real.cosh t + 2 * Real.sinh t ^ 2 / Real.cosh t) *
            (⟪dir, axialPart dim (axis b)⟫_ℝ * ⟪θ, nonaxial dim (axis b)⟫_ℝ)
          + (3 * Real.sinh t * Real.cosh t - Real.sinh t ^ 3 / Real.cosh t) *
            ⟪θ, nonaxial dim (axis b)⟫_ℝ ^ 2
          + (-(Real.sinh t * Real.cosh t)) * ‖nonaxial dim (axis b)‖ ^ 2) =
      (3 * ⟪horizontal (gradVec equation point), θ⟫_ℝ * Real.cosh t ^ 2 +
          first equation point (Fin.last 6) *
            (3 * Real.sinh t * Real.cosh t - Real.sinh t ^ 3 / Real.cosh t)) *
          ⟪θ, nonaxial dim (axis b)⟫_ℝ ^ 2 +
        (-(⟪horizontal (gradVec equation point), θ⟫_ℝ * Real.cosh t ^ 2) +
          first equation point (Fin.last 6) * (-(Real.sinh t * Real.cosh t))) *
          ‖nonaxial dim (axis b)‖ ^ 2 +
        (-2 * Real.cosh t ^ 2) * (⟪θ, nonaxial dim (axis b)⟫_ℝ *
          ⟪horizontal (gradVec equation point), nonaxial dim (axis b)⟫_ℝ) +
        (first equation point (Fin.last 6) * (Real.cosh t / Real.sinh t)) *
          ‖axialPart dim (axis b)‖ ^ 2 +
        (first equation point (Fin.last 6) * (-(Real.cosh t / Real.sinh t) - Real.sinh t / Real.cosh t)) *
          ⟪dir, axialPart dim (axis b)⟫_ℝ ^ 2 +
        (first equation point (Fin.last 6) * (-2 * Real.cosh t + 2 * Real.sinh t ^ 2 / Real.cosh t)) *
          (⟪dir, axialPart dim (axis b)⟫_ℝ * ⟪θ, nonaxial dim (axis b)⟫_ℝ) := by
    intro b; ring
  rw [Finset.sum_congr rfl (fun b _ => key b)]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_beta_sq θ hθ, sum_norm_nonaxial_sq', sum_beta_inner θ, sum_norm_axialPart_sq',
    sum_alpha_sq dir hdir, sum_alpha_beta θ dir, real_inner_comm θ]
  ring

lemma fderiv_liftCurvature_normal {dim : ℕ} (equation : Space 7 → ℝ) (point : Space 7) (t : ℝ)
    {θ : Space 6} (hθ : ‖θ‖ = 1) {dir : Space dim} (hdir : ‖dir‖ = 1) (c : ℝ) :
    fderiv ℝ equation point (liftCurvature dim t θ dir
        (c • liftAdjoint dim t θ dir (gradVec equation point))) =
      Real.cosh t ^ 2 *
        ((3 * (-(c * Real.sinh t * first equation point (Fin.last 6))) ^ 2 -
          c ^ 2 * (Real.cosh t ^ 2 * (‖horizontal (gradVec equation point)‖ ^ 2 -
              ⟪horizontal (gradVec equation point), θ⟫_ℝ ^ 2) +
            Real.sinh t ^ 2 * first equation point (Fin.last 6) ^ 2)) *
          ⟪horizontal (gradVec equation point), θ⟫_ℝ
        - 2 * (-(c * Real.sinh t * first equation point (Fin.last 6))) *
          (c * (Real.cosh t * (‖horizontal (gradVec equation point)‖ ^ 2 -
              ⟪horizontal (gradVec equation point), θ⟫_ℝ ^ 2) -
            Real.sinh t * first equation point (Fin.last 6) *
              ⟪horizontal (gradVec equation point), θ⟫_ℝ))) +
      first equation point (Fin.last 6) *
        (Real.cosh t / Real.sinh t * (c ^ 2 * first equation point (Fin.last 6) ^ 2)
          + (-(Real.cosh t / Real.sinh t) - Real.sinh t / Real.cosh t) *
            (c * first equation point (Fin.last 6)) ^ 2
          + (-2 * Real.cosh t + 2 * Real.sinh t ^ 2 / Real.cosh t) *
            ((c * first equation point (Fin.last 6)) *
              (-(c * Real.sinh t * first equation point (Fin.last 6))))
          + (3 * Real.sinh t * Real.cosh t - Real.sinh t ^ 3 / Real.cosh t) *
            (-(c * Real.sinh t * first equation point (Fin.last 6))) ^ 2
          + (-(Real.sinh t * Real.cosh t)) *
            (c ^ 2 * (Real.cosh t ^ 2 * (‖horizontal (gradVec equation point)‖ ^ 2 -
              ⟪horizontal (gradVec equation point), θ⟫_ℝ ^ 2) +
              Real.sinh t ^ 2 * first equation point (Fin.last 6) ^ 2))) := by
  set g := horizontal (gradVec equation point) with hg
  set gt := first equation point (Fin.last 6) with hgt
  have hgt' : axial (gradVec equation point) = gt := axial_gradVec equation point
  have hθθ : ⟪θ, θ⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hθ]; norm_num
  have hdd : ⟪dir, dir⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hdir]; norm_num
  set W := g - ⟪θ, g⟫_ℝ • θ with hW
  have hWθ : ⟪W, θ⟫_ℝ = 0 := by
    rw [hW, inner_sub_left, real_inner_smul_left, hθθ, real_inner_comm]; ring
  have hθW : ⟪θ, W⟫_ℝ = 0 := by rw [real_inner_comm]; exact hWθ
  have hgW : ⟪g, W⟫_ℝ = ‖g‖ ^ 2 - ⟪g, θ⟫_ℝ ^ 2 := by
    rw [hW, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_comm θ g]; ring
  have hWW : ‖W‖ ^ 2 = ‖g‖ ^ 2 - ⟪g, θ⟫_ℝ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => arg 2; rw [hW]
    rw [inner_sub_left, real_inner_smul_left, hgW, hθW]
    rw [real_inner_comm]; ring
  have hna : nonaxial dim (c • liftAdjoint dim t θ dir (gradVec equation point)) =
      c • (Real.cosh t • W - (Real.sinh t * gt) • θ) := by
    rw [nonaxial_smul'', liftAdjoint, nonaxial_join', hgt', ← hg]
  have hax : axialPart dim (c • liftAdjoint dim t θ dir (gradVec equation point)) =
      c • (gt • dir) := by
    rw [axialPart_smul'', liftAdjoint, axialPart_join', hgt']
  rw [fderiv_liftCurvature, hna, hax, ← hg, ← hgt]
  have e1 : ⟪θ, c • (Real.cosh t • W - (Real.sinh t * gt) • θ)⟫_ℝ = -(c * Real.sinh t * gt) := by
    rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right, hθW,
      hθθ]; ring
  have e2 : ‖c • (Real.cosh t • W - (Real.sinh t * gt) • θ)‖ ^ 2 =
      c ^ 2 * (Real.cosh t ^ 2 * (‖g‖ ^ 2 - ⟪g, θ⟫_ℝ ^ 2) + Real.sinh t ^ 2 * gt ^ 2) := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_sub_sq_real, norm_smul, norm_smul,
      real_inner_smul_left, real_inner_smul_right, hWθ, hθ, ← hWW, Real.norm_eq_abs,
      Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
    ring
  have e3 : ⟪g, c • (Real.cosh t • W - (Real.sinh t * gt) • θ)⟫_ℝ =
      c * (Real.cosh t * (‖g‖ ^ 2 - ⟪g, θ⟫_ℝ ^ 2) - Real.sinh t * gt * ⟪g, θ⟫_ℝ) := by
    rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right, hgW]
  have e4 : ⟪dir, c • (gt • dir)⟫_ℝ = c * gt := by
    rw [real_inner_smul_right, real_inner_smul_right, hdd]; ring
  have e5 : ‖c • (gt • dir)‖ ^ 2 = c ^ 2 * gt ^ 2 := by
    rw [norm_smul, norm_smul, hdir, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_pow, sq_abs,
      sq_abs]
  rw [e1, e2, e3, e4, e5]

/-- The trace identity at a lifted point. -/
theorem lift_trace_identity {dim : ℕ} {domain : Set (Space 7)} {equation : Space 7 → ℝ}
    (hdom : IsOpen domain) (hsm : ContDiffOn ℝ smoothOrder equation domain)
    {t : ℝ} {θ : Space 6} {dir : Space dim} (ht : 0 < t) (hθ : ‖θ‖ = 1) (hdir : ‖dir‖ = 1)
    (hp : appendReal θ t ∈ domain) (hpg : productGradient equation (appendReal θ t) ≠ 0) :
    (∀ v, fderiv ℝ (liftDefining dim equation) (location t θ dir) v =
      ⟪liftAdjoint dim t θ dir (gradVec equation (appendReal θ t)), v⟫_ℝ) ∧
    liftAdjoint dim t θ dir (gradVec equation (appendReal θ t)) ≠ 0 ∧
    ⟪liftAdjoint dim t θ dir (gradVec equation (appendReal θ t)), location t θ dir⟫_ℝ = 0 ∧
    ∑ b, fderiv ℝ (fderiv ℝ (liftDefining dim equation)) (location t θ dir) (axis b) (axis b)
      - fderiv ℝ (fderiv ℝ (liftDefining dim equation)) (location t θ dir)
          (location t θ dir) (location t θ dir)
      - fderiv ℝ (fderiv ℝ (liftDefining dim equation)) (location t θ dir)
          (‖liftAdjoint dim t θ dir (gradVec equation (appendReal θ t))‖⁻¹ •
            liftAdjoint dim t θ dir (gradVec equation (appendReal θ t)))
          (‖liftAdjoint dim t θ dir (gradVec equation (appendReal θ t))‖⁻¹ •
            liftAdjoint dim t θ dir (gradVec equation (appendReal θ t))) =
      Real.cosh t ^ 2 * (levelTrace equation (appendReal θ t) +
        drift dim t * first equation (appendReal θ t) (Fin.last 6)) := by
  have hder := liftDefining_derivs (dim := dim) hdom hsm ht hθ hdir hp
  have hc := Real.cosh_pos t
  have hs := Real.sinh_pos_iff.2 ht
  have hSC : Real.cosh t ^ 2 = Real.sinh t ^ 2 + 1 := Real.cosh_sq t
  have hθθ : ⟪θ, θ⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hθ]; norm_num
  have hradn : ‖appendReal θ 0‖ = 1 := norm_appendReal_zero hθ
  have hrr : ⟪appendReal θ 0, appendReal θ 0⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hradn]; norm_num
  have hpg_eq := productGradient_appendReal equation θ t
  generalize hP : productGradient equation (appendReal θ t) = pg at hpg hpg_eq
  generalize hGV : gradVec equation (appendReal θ t) = gv at hpg_eq ⊢
  have hpgr : ⟪pg, appendReal θ 0⟫_ℝ = 0 := by
    rw [hpg_eq, inner_sub_left, real_inner_smul_left, hrr]; ring
  have hpggv : ⟪pg, gv⟫_ℝ = ‖pg‖ ^ 2 := by
    have e : ⟪pg, gv - ⟪gv, appendReal θ 0⟫_ℝ • appendReal θ 0⟫_ℝ = ⟪pg, gv⟫_ℝ := by
      rw [inner_sub_right, real_inner_smul_right, hpgr]; ring
    rw [← e, ← hpg_eq, real_inner_self_eq_norm_sq]
  have hPpos : 0 < ‖pg‖ := norm_pos_iff.2 hpg
  have hfd : ∀ v, fderiv ℝ equation (appendReal θ t) v = ⟪gv, v⟫_ℝ := by
    intro v; rw [fderiv_eq_inner_gradVec, hGV]
  -- gradient
  have hgrad_fd : ∀ v, fderiv ℝ (liftDefining dim equation) (location t θ dir) v =
      ⟪liftAdjoint dim t θ dir gv, v⟫_ℝ := by
    intro v
    rw [(hder v).1, hfd, real_inner_comm, inner_liftTangent_adjoint, real_inner_comm]
  have hLgrad : liftTangent dim t θ dir (liftAdjoint dim t θ dir gv) = Real.cosh t ^ 2 • pg := by
    rw [liftTangent_adjoint t hθ hdir, hpg_eq]
  have hgrad_sq : ‖liftAdjoint dim t θ dir gv‖ ^ 2 = Real.cosh t ^ 2 * ‖pg‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← inner_liftTangent_adjoint, hLgrad, real_inner_smul_left,
      hpggv]
  have hgrad_norm : ‖liftAdjoint dim t θ dir gv‖ = Real.cosh t * ‖pg‖ := by
    have h0 := norm_nonneg (liftAdjoint dim t θ dir gv)
    have h1 : 0 ≤ Real.cosh t * ‖pg‖ := by positivity
    nlinarith [hgrad_sq]
  have hgrad0 : liftAdjoint dim t θ dir gv ≠ 0 := by
    rw [← norm_pos_iff, hgrad_norm]; positivity
  have hgy : ⟪liftAdjoint dim t θ dir gv, location t θ dir⟫_ℝ = 0 := by
    rw [real_inner_comm, ← inner_liftTangent_adjoint, liftTangent_location hθ hdir, inner_zero_left]
  refine ⟨hgrad_fd, hgrad0, hgy, ?_⟩
  -- Hessian values
  have hQ := fun v => (hder v).2
  have hQy : fderiv ℝ (fderiv ℝ (liftDefining dim equation)) (location t θ dir)
      (location t θ dir) (location t θ dir) = 0 := by
    rw [hQ, liftTangent_location hθ hdir, liftCurvature_location hθ hdir ht]
    simp
  set H := fderiv ℝ (fderiv ℝ equation) (appendReal θ t) with hH
  set a := ⟪horizontal gv, θ⟫_ℝ with ha
  set gt := first equation (appendReal θ t) (Fin.last 6) with hgt
  have hgt' : axial gv = gt := by rw [← hGV]; exact axial_gradVec equation _
  have hgvr : ⟪gv, appendReal θ 0⟫_ℝ = a := by rw [inner_space7]; simp [ha]
  have hhor_pg : horizontal pg = horizontal gv - a • θ := by
    rw [hpg_eq, horizontal_sub', horizontal_smul', hgvr, horizontal_appendReal]
  have hh2 : ‖horizontal pg‖ ^ 2 = ‖horizontal gv‖ ^ 2 - a ^ 2 := by
    rw [hhor_pg, norm_sub_sq_real, norm_smul, hθ, mul_one, Real.norm_eq_abs, sq_abs,
      real_inner_smul_right, ← ha]
    ring
  have hP2 : ‖pg‖ ^ 2 = (‖horizontal gv‖ ^ 2 - a ^ 2) + gt ^ 2 := by
    rw [← hh2, ← real_inner_self_eq_norm_sq, inner_space7, real_inner_self_eq_norm_sq]
    rw [hpg_eq, axial_sub', axial_smul', axial_appendReal, hgt']
    ring
  -- basis sum
  have hsumQ : ∑ b, fderiv ℝ (fderiv ℝ (liftDefining dim equation)) (location t θ dir)
      (axis b) (axis b) = Real.cosh t ^ 2 * (∑ c, H (axis c) (axis c) - H (appendReal θ 0)
        (appendReal θ 0)) + (Real.cosh t ^ 2 * ((3 * 1 - 6) * a - 2 * a) + gt *
          (Real.cosh t / Real.sinh t * dim + (-(Real.cosh t / Real.sinh t) -
            Real.sinh t / Real.cosh t) * 1 + (-2 * Real.cosh t + 2 * Real.sinh t ^ 2 /
              Real.cosh t) * 0 + (3 * Real.sinh t * Real.cosh t - Real.sinh t ^ 3 /
                Real.cosh t) * 1 + (-(Real.sinh t * Real.cosh t)) * 6)) := by
    simp only [hQ, Finset.sum_add_distrib]
    rw [sum_hessian_liftTangent t hθ hdir H, sum_fderiv_liftCurvature equation _ t hθ hdir, hGV]
  -- the normal
  have hQn : fderiv ℝ (fderiv ℝ (liftDefining dim equation)) (location t θ dir)
      (‖liftAdjoint dim t θ dir gv‖⁻¹ • liftAdjoint dim t θ dir gv)
      (‖liftAdjoint dim t θ dir gv‖⁻¹ • liftAdjoint dim t θ dir gv) =
      ((Real.cosh t * ‖pg‖)⁻¹ * Real.cosh t ^ 2) ^ 2 * H pg pg +
      (Real.cosh t ^ 2 * ((‖horizontal gv‖ ^ 2 - a ^ 2) / ‖pg‖ ^ 2) *
        (2 * (Real.sinh t / Real.cosh t) * gt - a) +
        gt * Real.sinh t * Real.cosh t * (gt ^ 2 - (‖horizontal gv‖ ^ 2 - a ^ 2)) / ‖pg‖ ^ 2) := by
    rw [hQ, liftTangent_smul', hLgrad, hgrad_norm, smul_smul]
    simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
    congr 1
    · ring
    · have := fderiv_liftCurvature_normal equation (appendReal θ t) t hθ hdir
        (Real.cosh t * ‖pg‖)⁻¹
      rw [hGV] at this
      rw [this]
      exact alg_normal _ _ _ _ _ _ _ hs hc hPpos hSC rfl
  -- level trace expansion
  have hdiff : DifferentiableAt ℝ (fderiv ℝ equation) (appendReal θ t) :=
    ((hsm.contDiffAt (hdom.mem_nhds hp)).fderiv_right (m := 1) (by simp)).differentiableAt
      (by norm_num)
  have hn : ‖‖pg‖⁻¹ • pg‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hPpos.ne']
  have hrn : ⟪appendReal θ 0, ‖pg‖⁻¹ • pg⟫_ℝ = 0 := by
    rw [real_inner_smul_right, real_inner_comm, hpgr, mul_zero]
  have hLT : levelTrace equation (appendReal θ t) =
      (∑ c, H (axis c) (axis c) - H (appendReal θ 0) (appendReal θ 0) -
        H (‖pg‖⁻¹ • pg) (‖pg‖⁻¹ • pg)) -
      a * (6 - 1 - ‖horizontal (‖pg‖⁻¹ • pg)‖ ^ 2) := by
    have e1 : ∀ vec : Space 7, fderiv ℝ (fun base => fderiv ℝ equation base vec)
        (appendReal θ t) vec = H vec vec := by
      intro vec
      rw [fderiv_clm_apply hdiff (differentiableAt_const vec)]
      simp [hH]
    set B' : Space 7 →L[ℝ] Space 7 →L[ℝ] ℝ := (innerSL ℝ).bilinearComp horizontalL horizontalL
      with hB'
    have e2 : ∀ vec : Space 7, ‖horizontal vec‖ ^ 2 = B' vec vec := by
      intro vec
      simp [hB', real_inner_self_eq_norm_sq]
    have hB1 : ∑ c : Fin 7, B' (axis c) (axis c) = 6 := by
      rw [← sum_norm_horizontal_axis]
      exact Finset.sum_congr rfl (fun c _ => (e2 _).symm)
    have hB2 : B' (appendReal θ 0) (appendReal θ 0) = 1 := by
      rw [← e2, horizontal_appendReal, hθ]; norm_num
    unfold levelTrace
    simp only [horizontal_appendReal, hP]
    simp only [e1, e2]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_bilinear_proj' H _ _ hradn hn hrn,
      sum_bilinear_proj' B' _ _ hradn hn hrn, hB1, hB2, ← e2, hfd, hgvr]
  rw [hsumQ, hQy, hQn, hLT]
  have hnH : H (‖pg‖⁻¹ • pg) (‖pg‖⁻¹ • pg) = (‖pg‖⁻¹) ^ 2 * H pg pg := by
    simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]; ring
  have hnh : ‖horizontal (‖pg‖⁻¹ • pg)‖ ^ 2 = (‖pg‖⁻¹) ^ 2 * (‖horizontal gv‖ ^ 2 - a ^ 2) := by
    rw [horizontal_smul', norm_smul, mul_pow, norm_inv, norm_norm, hh2]
  rw [hnH, hnh, alg_sum_const _ _ _ hs hc hSC]
  have hdr : Real.cosh t ^ 2 * (drift dim t * gt) =
      gt * (Real.cosh t / Real.sinh t * (dim - 1) - 5 * Real.sinh t * Real.cosh t) := by
    rw [← alg_drift (Real.sinh t) (Real.cosh t) dim hs hc hSC, drift, Real.tanh_eq_sinh_div_cosh]
    ring
  rw [mul_add, hdr]
  field_simp
  linear_combination (Real.cosh t * Real.sinh t ^ 2 * gt) * hP2

end Cartan.Cylinder
