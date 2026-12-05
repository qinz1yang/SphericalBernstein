import Cartan.Spec.cartan_equator_jacobi_rotation_trace
import Cartan.Lib.EquatorStereographicPatches
import Cartan.Lib.RoundFrameTangentProjection
import Cartan.Lib.RoundConstraintJets
import Cartan.Lib.RoundPatchLocalRetraction
import Cartan.Lib.RoundMeanOrthonormalTrace

noncomputable section

open Set Filter Topology
open scoped ContDiff InnerProductSpace Matrix

namespace Cartan.Proof.EquatorJacobiRotationTrace

open Cartan.Round

theorem sum_Ioi_eq_half {m : ℕ} (F : Fin m → Fin m → ℝ) (hsym : ∀ r c, F r c = F c r)
    (hdiag : ∀ r, F r r = 0) :
    ∑ r : Fin m, ∑ c ∈ Finset.Ioi r, F r c = (1 / 2) * ∑ r : Fin m, ∑ c : Fin m, F r c := by
  have h1 (r : Fin m) : ∑ c ∈ Finset.Ioi r, F r c = ∑ c, if r < c then F r c else 0 := by
    rw [← Finset.sum_filter, Finset.filter_lt_eq_Ioi]
  have h2 : ∑ r : Fin m, ∑ c : Fin m, (if c < r then F r c else 0) =
      ∑ r : Fin m, ∑ c : Fin m, (if r < c then F r c else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
    rw [hsym]
  have h3 (r c : Fin m) : F r c = (if r < c then F r c else 0) + (if c < r then F r c else 0) := by
    rcases lt_trichotomy r c with h | h | h
    · simp [h, not_lt_of_gt h]
    · subst h; simp [hdiag]
    · simp [h, not_lt_of_gt h]
  have h4 : ∑ r : Fin m, ∑ c : Fin m, F r c =
      ∑ r : Fin m, ∑ c : Fin m, (if r < c then F r c else 0) +
        ∑ r : Fin m, ∑ c : Fin m, (if c < r then F r c else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ => h3 r c
  simp_rw [h1]
  rw [h4, h2]
  ring

variable {k : ℕ}

def rot (r c : Fin (k + 5)) (x : Space (k + 6)) : Space (k + 6) :=
  x r.castSucc • axis c.castSucc - x c.castSucc • axis r.castSucc

def rotL (r c : Fin (k + 5)) : Space (k + 6) →L[ℝ] Space (k + 6) :=
  (EuclideanSpace.proj r.castSucc).smulRight (axis c.castSucc) -
    (EuclideanSpace.proj c.castSucc).smulRight (axis r.castSucc)

theorem rotL_apply (r c : Fin (k + 5)) (x : Space (k + 6)) : rotL r c x = rot r c x := by
  simp [rotL, rot]

theorem inner_rot (r c : Fin (k + 5)) (x w : Space (k + 6)) :
    ⟪rot r c x, w⟫_ℝ = x r.castSucc * w c.castSucc - x c.castSucc * w r.castSucc := by
  simp [rot, axis, inner_sub_left, real_inner_smul_left, EuclideanSpace.inner_single_left]

theorem rot_apply (r c : Fin (k + 5)) (x : Space (k + 6)) (j : Fin (k + 6)) :
    rot r c x j = x r.castSucc * (if j = c.castSucc then 1 else 0) -
      x c.castSucc * (if j = r.castSucc then 1 else 0) := by
  simp [rot, axis]

theorem horizontal_sum (x y : Space (k + 6)) :
    ∑ r : Fin (k + 5), x r.castSucc * y r.castSucc =
      ⟪x, y⟫_ℝ - x (Fin.last (k + 5)) * y (Fin.last (k + 5)) := by
  have h : ⟪x, y⟫_ℝ = ∑ r : Fin (k + 5), x r.castSucc * y r.castSucc +
      x (Fin.last (k + 5)) * y (Fin.last (k + 5)) := by
    conv_lhs => rw [PiLp.inner_apply, Fin.sum_univ_castSucc]
    simp [mul_comm]
  rw [h]; ring

theorem inner_axis_last (v : Space (k + 6)) :
    ⟪v, axis (Fin.last (k + 5))⟫_ℝ = v (Fin.last (k + 5)) := by
  simp [axis, EuclideanSpace.inner_single_right]

theorem inner_last_axis (v : Space (k + 6)) :
    ⟪axis (Fin.last (k + 5)), v⟫_ℝ = v (Fin.last (k + 5)) := by
  simp [axis, EuclideanSpace.inner_single_left]

theorem rot_frame (p v : Space (k + 6)) (hp : ⟪p, p⟫_ℝ = 1) (hl : p (Fin.last (k + 5)) = 0) :
    ∑ r : Fin (k + 5), ∑ c ∈ Finset.Ioi r, ⟪rot r c p, v⟫_ℝ • rot r c p =
      FrameTangentProjection.project p (axis (Fin.last (k + 5))) v := by
  apply ext_inner_right ℝ
  intro w
  simp only [sum_inner, real_inner_smul_left]
  rw [sum_Ioi_eq_half (fun r c => ⟪rot r c p, v⟫_ℝ * ⟪rot r c p, w⟫_ℝ)
    (fun r c => by simp only [inner_rot]; ring) (fun r => by simp only [inner_rot]; ring)]
  simp only [inner_rot, FrameTangentProjection.project, inner_sub_left, real_inner_smul_left]
  have key (r c : Fin (k + 5)) :
      (p r.castSucc * v c.castSucc - p c.castSucc * v r.castSucc) *
        (p r.castSucc * w c.castSucc - p c.castSucc * w r.castSucc) =
      p r.castSucc * p r.castSucc * (v c.castSucc * w c.castSucc) -
        p r.castSucc * w r.castSucc * (p c.castSucc * v c.castSucc) -
        p r.castSucc * v r.castSucc * (p c.castSucc * w c.castSucc) +
        v r.castSucc * w r.castSucc * (p c.castSucc * p c.castSucc) := by ring
  simp_rw [key, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    horizontal_sum]
  rw [inner_axis_last, inner_last_axis, hp, hl, real_inner_comm v p]
  ring

theorem rot_rot_sum (p : Space (k + 6)) (hl : p (Fin.last (k + 5)) = 0) :
    ∑ r : Fin (k + 5), ∑ c ∈ Finset.Ioi r, rot r c (rot r c p) = (-((k : ℝ) + 4)) • p := by
  apply ext_inner_right ℝ
  intro w
  simp only [sum_inner]
  let a : Fin (k + 5) → ℝ := fun j => p j.castSucc * w j.castSucc
  have hne (r c : Fin (k + 5)) (h : r ≠ c) :
      ⟪rot r c (rot r c p), w⟫_ℝ = -(a r + a c) := by
    have h' : r.castSucc ≠ c.castSucc := fun e => h (Fin.castSucc_injective _ e)
    rw [inner_rot, rot_apply, rot_apply]
    simp only [a, h', h'.symm, ite_true, ite_false]
    ring
  have hIoi (r : Fin (k + 5)) : ∑ c ∈ Finset.Ioi r, ⟪rot r c (rot r c p), w⟫_ℝ =
      ∑ c ∈ Finset.Ioi r, (-(if r = c then 0 else a r + a c)) := by
    refine Finset.sum_congr rfl fun c hc => ?_
    have h : r ≠ c := ne_of_lt (Finset.mem_Ioi.mp hc)
    rw [hne r c h, if_neg h]
  simp_rw [hIoi, Finset.sum_neg_distrib]
  rw [sum_Ioi_eq_half (fun r c => if r = c then 0 else a r + a c)
    (fun r c => by by_cases h : r = c <;> simp [h, eq_comm, add_comm])
    (fun r => by simp)]
  have hfull (r : Fin (k + 5)) : ∑ c : Fin (k + 5), (if r = c then 0 else a r + a c) =
      ∑ c : Fin (k + 5), (a r + a c) - (a r + a r) := by
    have : ∀ c, (if r = c then 0 else a r + a c) = (a r + a c) - (if r = c then a r + a c else 0) := by
      intro c; by_cases h : r = c <;> simp [h]
    simp_rw [this, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp_rw [hfull]
  have hfull2 : ∑ r : Fin (k + 5), (∑ c : Fin (k + 5), (a r + a c) - (a r + a r)) =
      2 * ((k : ℝ) + 4) * ∑ j, a j := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.mul_sum]
    push_cast; ring
  rw [hfull2]
  have hsum : ∑ j : Fin (k + 5), a j = ⟪p, w⟫_ℝ := by
    simp only [a]; rw [horizontal_sum, hl, zero_mul, sub_zero]
  rw [real_inner_smul_left, hsum]
  push_cast
  ring

theorem frame_trace_rot (B : Space (k + 6) →L[ℝ] Space (k + 6) →L[ℝ] ℝ) (p : Space (k + 6))
    (hp : ⟪p, p⟫_ℝ = 1) (hl : p (Fin.last (k + 5)) = 0) :
    ∑ idx : Fin (k + 6), B (FrameTangentProjection.project p (axis (Fin.last (k + 5))) (axis idx))
        (FrameTangentProjection.project p (axis (Fin.last (k + 5))) (axis idx)) =
      ∑ r : Fin (k + 5), ∑ c ∈ Finset.Ioi r, B (rot r c p) (rot r c p) := by
  set e : Space (k + 6) := axis (Fin.last (k + 5)) with he
  let P : Space (k + 6) →L[ℝ] Space (k + 6) :=
    ContinuousLinearMap.id ℝ _ - (innerSL ℝ p).smulRight p - (innerSL ℝ e).smulRight e
  have hP (v : Space (k + 6)) : FrameTangentProjection.project p e v = P v := by
    simp [P, FrameTangentProjection.project, real_inner_comm]
  have hProt (r c : Fin (k + 5)) : P (rot r c p) = rot r c p := by
    rw [← hP]
    simp only [FrameTangentProjection.project, he, inner_axis_last, inner_rot, rot_apply]
    simp [hl, (Fin.castSucc_ne_last r).symm, (Fin.castSucc_ne_last c).symm]
    left; ring
  have expand (idx : Fin (k + 6)) (y : Space (k + 6)) :
      B (FrameTangentProjection.project p e (axis idx)) y =
        ∑ r : Fin (k + 5), ∑ c ∈ Finset.Ioi r, ⟪rot r c p, axis idx⟫_ℝ * B (rot r c p) y := by
    rw [← rot_frame p (axis idx) hp hl]
    simp [map_sum, map_smul, ContinuousLinearMap.sum_apply]
  calc
    _ = ∑ idx : Fin (k + 6), ∑ r : Fin (k + 5), ∑ c ∈ Finset.Ioi r,
          ⟪rot r c p, axis idx⟫_ℝ * B (rot r c p) (P (axis idx)) := by
        refine Finset.sum_congr rfl fun idx _ => ?_
        rw [expand idx, hP]
    _ = ∑ r : Fin (k + 5), ∑ c ∈ Finset.Ioi r, ∑ idx : Fin (k + 6),
          ⟪rot r c p, axis idx⟫_ℝ * B (rot r c p) (P (axis idx)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_comm]
    _ = _ := by
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
        have h := sum_coord_axis (rot r c p)
        calc
          _ = ∑ idx : Fin (k + 6), (rot r c p) idx * B (rot r c p) (P (axis idx)) := by
            refine Finset.sum_congr rfl fun idx _ => ?_
            simp [axis, EuclideanSpace.inner_single_right]
          _ = B (rot r c p) (P (∑ idx : Fin (k + 6), (rot r c p) idx • axis idx)) := by
            simp [map_sum, map_smul]
          _ = _ := by rw [h, hProt]

theorem second_comp {n m : ℕ} {f : Space m → ℝ} {Y : Space n → Space m} {b : Space n}
    (hf : ContDiffAt ℝ 2 f (Y b)) (hY : ContDiffAt ℝ ∞ Y b) (r c : Fin n) :
    second (f ∘ Y) b r c = fderiv ℝ (fderiv ℝ f) (Y b) (first Y b r) (first Y b c) +
      fderiv ℝ f (Y b) (second Y b r c) := by
  have hfn : ∀ᶠ y in 𝓝 (Y b), DifferentiableAt ℝ f y := by
    filter_upwards [hf.eventually (by simp)] with y hy
    exact hy.differentiableAt (by norm_num)
  have hY1 : ContDiffAt ℝ 1 Y b := hY.of_le (by simp)
  have hYn : ∀ᶠ x in 𝓝 b, DifferentiableAt ℝ Y x := by
    filter_upwards [hY1.eventually (by simp)] with x hx
    exact hx.differentiableAt (by norm_num)
  have hfY : ∀ᶠ x in 𝓝 b, DifferentiableAt ℝ f (Y x) := hY.continuousAt.eventually hfn
  have heq : (fun x => first (f ∘ Y) x c) =ᶠ[𝓝 b] fun x => fderiv ℝ f (Y x) (first Y x c) := by
    filter_upwards [hYn, hfY] with x h1 h2
    simp [first, fderiv_comp x h2 h1]
  have hD : DifferentiableAt ℝ (fderiv ℝ f) (Y b) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hc : HasFDerivAt (fun x => fderiv ℝ f (Y x))
      ((fderiv ℝ (fderiv ℝ f) (Y b)).comp (fderiv ℝ Y b)) b :=
    hD.hasFDerivAt.comp b (hY.differentiableAt (by simp)).hasFDerivAt
  have hu := (first_differentiableAt hY c).hasFDerivAt
  have hall := hc.clm_apply hu
  rw [second, first, heq.fderiv_eq, hall.fderiv]
  simp [first, second, add_comm]

theorem first_comp {n m : ℕ} {f : Space m → ℝ} {Y : Space n → Space m} {b : Space n}
    (hf : ContDiffAt ℝ 2 f (Y b)) (hY : ContDiffAt ℝ ∞ Y b) (c : Fin n) :
    first (f ∘ Y) b c = fderiv ℝ f (Y b) (first Y b c) := by
  simp [first, fderiv_comp b (hf.differentiableAt (by norm_num)) (hY.differentiableAt (by simp))]

theorem chart_jacobi {Y : Space (k + 4) → Space (k + 6)} {b : Space (k + 4)}
    {D : Set (Space (k + 4))} (hD : IsOpen D) (hb : b ∈ D) (hYs : ContDiffOn ℝ ∞ Y D)
    (hinj : Function.Injective (fderiv ℝ Y b))
    (hmem : ∀ x ∈ D, Y x ∈ inSpace (Polar.equator k))
    {f : Space (k + 6) → ℝ} (hf : ContDiffAt ℝ 2 f (Y b)) :
    jacobi Y b (axis (Fin.last (k + 5))) (f ∘ Y) =
      ∑ idx : Fin (k + 6), fderiv ℝ (fderiv ℝ f) (Y b)
          (FrameTangentProjection.project (Y b) (axis (Fin.last (k + 5))) (axis idx))
          (FrameTangentProjection.project (Y b) (axis (Fin.last (k + 5))) (axis idx))
        - ((k : ℝ) + 4) * fderiv ℝ f (Y b) (Y b) + ((k : ℝ) + 4) * f (Y b) := by
  set e : Space (k + 6) := axis (Fin.last (k + 5)) with he
  have hYb : ContDiffAt ℝ ∞ Y b := hYs.contDiffAt (hD.mem_nhds hb)
  -- unit constraint
  have hunit : ∀ x ∈ D, ‖ContinuousLinearMap.id ℝ (Space (k + 6)) (Y x)‖ = 1 := fun x hx =>
    (Polar.Latitude.mem_base.mp (hmem x hx)).1
  obtain ⟨tp, sp⟩ := chart_unit_jets (ContinuousLinearMap.id ℝ (Space (k + 6))) hD hb hYs hunit
  simp only [ContinuousLinearMap.id_apply] at tp sp
  -- level constraint
  have hlevel : ∀ x ∈ D, (innerSL ℝ e) (Y x) = 0 := by
    intro x hx
    rw [innerSL_apply_apply, he, inner_last_axis]
    exact (Polar.Latitude.mem_base.mp (hmem x hx)).2
  obtain ⟨te, se⟩ := chart_level_jets hD hb hYs (fun x _ => (innerSL ℝ e).contDiff.contDiffAt) hlevel
  have hdd : fderiv ℝ (fderiv ℝ (innerSL ℝ e)) (Y b) = 0 := by
    have : fderiv ℝ (innerSL ℝ e) = fun _ => innerSL ℝ e := funext fun _ => (innerSL ℝ e).fderiv
    rw [this]; simp
  simp only [ContinuousLinearMap.fderiv, hdd, ContinuousLinearMap.zero_apply, add_zero,
    innerSL_apply_apply] at te se
  have te' (idx : Fin (k + 4)) : ⟪first Y b idx, e⟫_ℝ = 0 := by rw [real_inner_comm]; exact te idx
  have se' (row col : Fin (k + 4)) : ⟪second Y b row col, e⟫_ℝ = 0 := by
    rw [real_inner_comm]; exact se row col
  -- point facts
  have hpb := Polar.Latitude.mem_base.mp (hmem b hb)
  have rr : ⟪Y b, Y b⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hpb.1, one_pow]
  have nn : ⟪e, e⟫_ℝ = 1 := by rw [he, inner_axis_last]; simp [axis]
  have rn : ⟪Y b, e⟫_ℝ = 0 := by rw [he, inner_axis_last]; exact hpb.2
  -- independence
  have indep : LinearIndependent ℝ (first Y b) := by
    have := (EuclideanSpace.basisFun (Fin (k + 4)) ℝ).toBasis.linearIndependent.map'
      (fderiv ℝ Y b).toLinearMap (LinearMap.ker_eq_bot.mpr hinj)
    convert this using 1
    funext i
    simp [first, axis]
  have hgram : metric Y b = Matrix.gram ℝ (first Y b) := rfl
  have hunitdet : IsUnit (metric Y b).det := by
    rw [hgram]
    exact isUnit_iff_ne_zero.mpr (Matrix.det_gram_ne_zero_iff_linearIndependent.mpr indep)
  -- shape vanishes
  have hsf : secondForm Y b e = 0 := by
    ext r c
    simp [secondForm, se']
  -- bracket
  set D2 := fderiv ℝ (fderiv ℝ f) (Y b) with hD2
  set Df := fderiv ℝ f (Y b) with hDf
  have bracket (row col : Fin (k + 4)) :
      second (f ∘ Y) b row col - ∑ index, tangentCoeffs Y b (second Y b row col) index *
        first (f ∘ Y) b index = D2 (first Y b row) (first Y b col) - metric Y b col row * Df (Y b) := by
    rw [second_comp hf hYb]
    simp_rw [first_comp hf hYb]
    have htp : ∑ index, tangentCoeffs Y b (second Y b row col) index * Df (first Y b index) =
        Df (tangentPart Y b (second Y b row col)) := by
      simp [tangentPart, map_sum, map_smul]
    rw [htp, FrameTangentProjection.tangentPart_eq (Y b) e _ indep rr nn rn tp te']
    simp only [FrameTangentProjection.project, map_sub, map_smul, smul_eq_mul, se', zero_mul, sub_zero]
    have hsp := sp row col
    simp only [metric]
    rw [← hD2, ← hDf]
    rw [show ⟪second Y b row col, Y b⟫_ℝ = -⟪first Y b col, first Y b row⟫_ℝ by linarith [hsp]]
    ring
  -- trace of metric
  have htrace : ∑ row : Fin (k + 4), ∑ col : Fin (k + 4), (metric Y b)⁻¹ row col * metric Y b col row =
      (k : ℝ) + 4 := by
    have h := congrArg Matrix.trace (Matrix.nonsing_inv_mul (metric Y b) hunitdet)
    rw [Matrix.trace_one, Fintype.card_fin] at h
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply] at h
    rw [h]; push_cast; ring
  -- hessian trace
  let form : LinearMap.BilinForm ℝ (Space (k + 6)) :=
    LinearMap.mk₂ ℝ (fun u v => D2 v u) (by intros; simp) (by intros; simp)
      (by intros; simp) (by intros; simp)
  have hframe := codimensionTwo_frame_trace (first Y b) (Y b) e form indep rr nn rn tp te'
  have hhess : ∑ row : Fin (k + 4), ∑ col : Fin (k + 4), (metric Y b)⁻¹ row col * D2 (first Y b row) (first Y b col) =
      ∑ idx : Fin (k + 6), D2 (FrameTangentProjection.project (Y b) e (axis idx))
          (FrameTangentProjection.project (Y b) e (axis idx)) := by
    rw [hgram]
    exact hframe.symm
  -- assemble
  simp only [jacobi, shape, hsf, Matrix.mul_zero, Matrix.zero_mul, Matrix.trace_zero, zero_add, laplace,
    bracket, Function.comp]
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [hhess]
  have : ∑ row : Fin (k + 4), ∑ col : Fin (k + 4), (metric Y b)⁻¹ row col * (metric Y b col row * Df (Y b)) =
      ((k : ℝ) + 4) * Df (Y b) := by
    rw [← htrace, Finset.sum_mul]
    refine Finset.sum_congr rfl fun row _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun col _ => ?_
    ring
  rw [this]
  push_cast
  ring

theorem rot_second {f : Space (k + 6) → ℝ} {p : Space (k + 6)} (hf : ContDiffAt ℝ 2 f p)
    (r c : Fin (k + 5)) :
    Polar.equatorRotationDeriv r c (Polar.equatorRotationDeriv r c f) p =
      fderiv ℝ (fderiv ℝ f) p (rot r c p) (rot r c p) + fderiv ℝ f p (rot r c (rot r c p)) := by
  have hfun : Polar.equatorRotationDeriv r c f = fun x => fderiv ℝ f x (rotL r c x) := by
    funext x; simp only [Polar.equatorRotationDeriv, rotL_apply, rot]
  have hD : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hall := hD.hasFDerivAt.clm_apply (rotL r c).hasFDerivAt
  rw [show Polar.equatorRotationDeriv r c (Polar.equatorRotationDeriv r c f) p =
    fderiv ℝ (Polar.equatorRotationDeriv r c f) p (rot r c p) from rfl, hfun, hall.fderiv]
  simp [rotL_apply, add_comm]

end Cartan.Proof.EquatorJacobiRotationTrace

namespace Cartan.Proof

open Cartan.Round Cartan.Proof.EquatorJacobiRotationTrace

theorem cartan_equator_jacobi_rotation_trace : Cartan.Spec.cartan_equator_jacobi_rotation_trace := by
  intro k f p hp hf
  have hpb := Polar.Latitude.mem_base.mp hp
  have hex : ∃ patch : Patch (k + 4) (k + 6), patch.At (inSpace (Polar.equator k)) p := by
    obtain ⟨patch, -, hpatch, -⟩ := Polar.Latitude.stereographic_patch (dim := k)
      ⟨Polar.Latitude.front p, mem_sphere_zero_iff_norm.mpr (Polar.Latitude.norm_front hp)⟩
    exact ⟨patch, by simpa [Polar.Latitude.lift_front hp] using hpatch⟩
  have hat : (patchAt (k + 4) (inSpace (Polar.equator k)) p).At (inSpace (Polar.equator k)) p := by
    simpa only [patchAt, dif_pos hex] using hex.choose_spec
  obtain ⟨hYb, D, hbD, hDo, hYs, hinj, -, N, -, himg⟩ := hat
  have hmem : ∀ x ∈ D, (patchAt (k + 4) (inSpace (Polar.equator k)) p).chart x ∈
      inSpace (Polar.equator k) := fun x hx =>
    ((himg ▸ mem_image_of_mem _ hx) : _ ∈ inSpace (Polar.equator k) ∩ N).1
  have hf' : ContDiffAt ℝ 2 f ((patchAt (k + 4) (inSpace (Polar.equator k)) p).chart
      (patchAt (k + 4) (inSpace (Polar.equator k)) p).base) := by rw [hYb]; exact hf
  have hchart := chart_jacobi hDo hbD hYs (hinj _ hbD) hmem hf'
  rw [hYb] at hchart
  have hpp : ⟪p, p⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hpb.1, one_pow]
  have hl : p (Fin.last (k + 5)) = 0 := hpb.2
  change jacobi _ _ (axis (Fin.last (k + 5))) _ = _
  rw [hchart, frame_trace_rot _ p hpp hl]
  simp only [Polar.equatorRotationLaplacian, rot_second hf, Finset.sum_add_distrib]
  have hlin : ∑ r : Fin (k + 5), ∑ c ∈ Finset.Ioi r, fderiv ℝ f p (rot r c (rot r c p)) =
      fderiv ℝ f p (∑ r : Fin (k + 5), ∑ c ∈ Finset.Ioi r, rot r c (rot r c p)) := by
    simp [map_sum]
  rw [hlin, rot_rot_sum p hl, map_smul, smul_eq_mul]
  ring

end Cartan.Proof
