import Cartan.Lib.NormalTubePatch

/-!
First and second derivatives of the normal graph chart `b ↦ cos (u b) X b + sin (u b) N b`, the
orthogonal projection property of `tangentPart`, and the two-jet structure of the graph mean
curvature.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff InnerProductSpace Matrix

namespace Cartan.NormalTube

open Cartan.Round

variable {n m : ℕ}

theorem first_eq_of_hasFDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Space n → E} {f' : Space n →L[ℝ] E} {y : Space n} (hf : HasFDerivAt f f' y) (i : Fin n) :
    first f y i = f' (axis i) := by
  unfold first; rw [hf.fderiv]

theorem eventually_differentiableAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Space n → E} {y : Space n} (hf : ContDiffAt ℝ 2 f y) :
    ∀ᶠ b in 𝓝 y, DifferentiableAt ℝ f b :=
  (hf.eventually (by simp)).mono fun _ hb => hb.differentiableAt (by simp)

/-- The first derivative of a normal graph chart. -/
theorem first_graphChart {X Nc : Space n → Space m} {u : Space n → ℝ} {b : Space n}
    (hX : DifferentiableAt ℝ X b) (hN : DifferentiableAt ℝ Nc b) (hu : DifferentiableAt ℝ u b)
    (j : Fin n) :
    first (graphChart X Nc u) b j = Real.cos (u b) • first X b j + Real.sin (u b) • first Nc b j +
      first u b j • normalDirection (X b) (Nc b) (u b) := by
  have hd := (hu.hasFDerivAt.cos.smul hX.hasFDerivAt).add (hu.hasFDerivAt.sin.smul hN.hasFDerivAt)
  have e : graphChart X Nc u = (fun x => Real.cos (u x)) • X + (fun x => Real.sin (u x)) • Nc := by
    funext x; simp [graphChart, normalPoint]
  rw [e, first_eq_of_hasFDerivAt hd]
  simp only [first, normalDirection, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  match_scalars <;> ring

/-- The second derivative of a normal graph chart. -/
theorem second_graphChart {X Nc : Space n → Space m} {u : Space n → ℝ} {y : Space n}
    (hX : ContDiffAt ℝ 2 X y) (hN : ContDiffAt ℝ 2 Nc y) (hu : ContDiffAt ℝ 2 u y) (i j : Fin n) :
    second (graphChart X Nc u) y i j =
      Real.cos (u y) • second X y i j + Real.sin (u y) • second Nc y i j +
      first u y i • (-Real.sin (u y) • first X y j + Real.cos (u y) • first Nc y j) +
      first u y j • (-Real.sin (u y) • first X y i + Real.cos (u y) • first Nc y i) -
      (first u y i * first u y j) • (Real.cos (u y) • X y + Real.sin (u y) • Nc y) +
      second u y i j • normalDirection (X y) (Nc y) (u y) := by
  have hev : (fun b => first (graphChart X Nc u) b j) =ᶠ[𝓝 y]
      fun b => Real.cos (u b) • first X b j + Real.sin (u b) • first Nc b j +
        first u b j • (-(Real.sin (u b)) • X b + Real.cos (u b) • Nc b) := by
    filter_upwards [eventually_differentiableAt hX, eventually_differentiableAt hN,
      eventually_differentiableAt hu] with b hXb hNb hub
    rw [first_graphChart hXb hNb hub j]
    rfl
  have hX1 := (hX.differentiableAt (by simp)).hasFDerivAt
  have hN1 := (hN.differentiableAt (by simp)).hasFDerivAt
  have hu1 := (hu.differentiableAt (by simp)).hasFDerivAt
  have hXj := (differentiableAt_first hX j).hasFDerivAt
  have hNj := (differentiableAt_first hN j).hasFDerivAt
  have huj := (differentiableAt_first hu j).hasFDerivAt
  have hd := ((hu1.cos.smul hXj).add (hu1.sin.smul hNj)).add
    (huj.smul ((hu1.sin.neg.smul hX1).add (hu1.cos.smul hN1)))
  unfold second
  rw [first, Filter.EventuallyEq.fderiv_eq hev]
  have e : (fun b => Real.cos (u b) • first X b j + Real.sin (u b) • first Nc b j +
        first u b j • (-(Real.sin (u b)) • X b + Real.cos (u b) • Nc b)) =
      ((fun x => Real.cos (u x)) • (fun b => first X b j) +
        (fun x => Real.sin (u x)) • (fun b => first Nc b j)) +
      (fun b => first u b j) • ((-fun x => Real.sin (u x)) • X + (fun x => Real.cos (u x)) • Nc) := by
    funext b; simp
  rw [e, hd.fderiv]
  simp only [second, first, normalDirection, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.neg_apply, smul_eq_mul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply',
    Pi.neg_apply]
  match_scalars <;> ring

/-! ### The tangential projection -/

theorem metric_transpose (chart : Space n → Space m) (base : Space n) :
    (metric chart base)ᵀ = metric chart base := by
  ext i j; simp [metric, real_inner_comm]

theorem metric_inv_symm (chart : Space n → Space m) (base : Space n) (i j : Fin n) :
    (metric chart base)⁻¹ i j = (metric chart base)⁻¹ j i := by
  have := congrArg (fun A => A j i) (Matrix.transpose_nonsing_inv (metric chart base))
  simp only [Matrix.transpose_apply, metric_transpose] at this
  exact this

theorem inner_tangentPart_first (chart : Space n → Space m) (base : Space n)
    (hdet : IsUnit (metric chart base).det) (w : Space m) (k : Fin n) :
    ⟪tangentPart chart base w, first chart base k⟫_ℝ = ⟪first chart base k, w⟫_ℝ := by
  set g := metric chart base
  set bv : Fin n → ℝ := fun col => ⟪first chart base col, w⟫_ℝ
  have hc : tangentCoeffs chart base w = g⁻¹ *ᵥ bv := rfl
  unfold tangentPart
  rw [sum_inner]
  simp_rw [inner_smul_left, RCLike.conj_to_real, hc]
  have : ∑ i, (g⁻¹ *ᵥ bv) i * ⟪first chart base i, first chart base k⟫_ℝ =
      (g *ᵥ (g⁻¹ *ᵥ bv)) k := by
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm]
    congr 1
    simp [g, metric, real_inner_comm]
  rw [this, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-! ### The elliptic structure -/

section elliptic

variable {X Nc : Space n → Space m} {u v : Space n → ℝ} {y : Space n}

theorem graphChart_congr (huv : u y = v y) : graphChart X Nc u y = graphChart X Nc v y := by
  simp [graphChart, huv]

theorem first_graphChart_congr (hX : ContDiffAt ℝ 2 X y) (hN : ContDiffAt ℝ 2 Nc y)
    (hu : ContDiffAt ℝ 2 u y) (hv : ContDiffAt ℝ 2 v y) (huv : u y = v y)
    (hduv : fderiv ℝ u y = fderiv ℝ v y) :
    first (graphChart X Nc u) y = first (graphChart X Nc v) y := by
  funext j
  rw [first_graphChart (hX.differentiableAt (by simp)) (hN.differentiableAt (by simp))
    (hu.differentiableAt (by simp)), first_graphChart (hX.differentiableAt (by simp))
    (hN.differentiableAt (by simp)) (hv.differentiableAt (by simp))]
  simp [first, huv, hduv]

theorem metric_congr {c₁ c₂ : Space n → Space m} (h : first c₁ y = first c₂ y) :
    metric c₁ y = metric c₂ y := by
  ext i j; simp [metric, h]

theorem tangentPart_congr {c₁ c₂ : Space n → Space m} (h : first c₁ y = first c₂ y) (w : Space m) :
    tangentPart c₁ y w = tangentPart c₂ y w := by
  simp [tangentPart, tangentCoeffs, metric_congr h, h]

theorem graphNormal_congr (hX : ContDiffAt ℝ 2 X y) (hN : ContDiffAt ℝ 2 Nc y)
    (hu : ContDiffAt ℝ 2 u y) (hv : ContDiffAt ℝ 2 v y) (huv : u y = v y)
    (hduv : fderiv ℝ u y = fderiv ℝ v y) :
    graphNormal X Nc u y = graphNormal X Nc v y := by
  have h := first_graphChart_congr hX hN hu hv huv hduv
  simp only [graphNormal, tangentPart_congr h, huv]

theorem graphSymbol_congr (hX : ContDiffAt ℝ 2 X y) (hN : ContDiffAt ℝ 2 Nc y)
    (hu : ContDiffAt ℝ 2 u y) (hv : ContDiffAt ℝ 2 v y) (huv : u y = v y)
    (hduv : fderiv ℝ u y = fderiv ℝ v y) :
    graphSymbol X Nc u y = graphSymbol X Nc v y := by
  have h := first_graphChart_congr hX hN hu hv huv hduv
  simp only [graphSymbol, graphNormal_congr hX hN hu hv huv hduv, metric_congr h, huv]

theorem second_graphChart_sub (hX : ContDiffAt ℝ 2 X y) (hN : ContDiffAt ℝ 2 Nc y)
    (hu : ContDiffAt ℝ 2 u y) (hv : ContDiffAt ℝ 2 v y) (huv : u y = v y)
    (hduv : fderiv ℝ u y = fderiv ℝ v y) (i j : Fin n) :
    second (graphChart X Nc u) y i j - second (graphChart X Nc v) y i j =
      (second u y i j - second v y i j) • normalDirection (X y) (Nc y) (u y) := by
  rw [second_graphChart hX hN hu, second_graphChart hX hN hv]
  have h1 : first u y = first v y := by funext k; simp [first, hduv]
  rw [h1, huv]
  match_scalars <;> ring

theorem graphTrace_sub (hX : ContDiffAt ℝ 2 X y) (hN : ContDiffAt ℝ 2 Nc y)
    (hu : ContDiffAt ℝ 2 u y) (hv : ContDiffAt ℝ 2 v y) (huv : u y = v y)
    (hduv : fderiv ℝ u y = fderiv ℝ v y) :
    graphTrace X Nc u y - graphTrace X Nc v y =
      ∑ row, ∑ col, graphSymbol X Nc u y row col * (second u y row col - second v y row col) := by
  have h := first_graphChart_congr hX hN hu hv huv hduv
  have hν := graphNormal_congr hX hN hu hv huv hduv
  have hg : metric (graphChart X Nc v) y = metric (graphChart X Nc u) y := (metric_congr h).symm
  have h1 : graphTrace X Nc v y = ((metric (graphChart X Nc u) y)⁻¹ *
      secondForm (graphChart X Nc v) y (graphNormal X Nc u y)).trace := by
    unfold graphTrace mean shape; rw [hg, ← hν]
  have h2 : graphTrace X Nc u y = ((metric (graphChart X Nc u) y)⁻¹ *
      secondForm (graphChart X Nc u) y (graphNormal X Nc u y)).trace := rfl
  have h3 : secondForm (graphChart X Nc u) y (graphNormal X Nc u y) -
      secondForm (graphChart X Nc v) y (graphNormal X Nc u y) = Matrix.of fun i j =>
        (second u y i j - second v y i j) *
          ⟪normalDirection (X y) (Nc y) (u y), graphNormal X Nc u y⟫_ℝ := by
    ext i j
    simp only [Matrix.sub_apply, secondForm, Matrix.of_apply]
    rw [← inner_sub_left, second_graphChart_sub hX hN hu hv huv hduv, inner_smul_left]
    rfl
  rw [h1, h2, ← Matrix.trace_sub, ← Matrix.mul_sub, h3]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply, graphSymbol,
    Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [metric_inv_symm (graphChart X Nc u) y j i, real_inner_comm]
  ring

end elliptic

end Cartan.NormalTube
