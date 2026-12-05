import Cartan.Lib.GaussianSectionVariation
import Cartan.Lib.NormalTubePatch

/-!
The pointwise divergence identity behind the Gaussian first variation: the time derivative of the
Gaussian density is a coordinate divergence minus the density times `mean V⊥ + ⟪Y, V⊥⟫`.
-/

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff InnerProductSpace Matrix

namespace Cartan.GaussianSection

open Cartan.Round

variable {d a : ℕ}

theorem hasDerivAt_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : Space d → E}
    {u : Space d} (hg : DifferentiableAt ℝ g u) (k : Fin d) :
    HasDerivAt (fun s : ℝ => g (u + s • axis k)) (first g u k) 0 := by
  have hl : HasDerivAt (fun s : ℝ => u + s • axis k) (axis k) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (axis k)).const_add u
  exact hg.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)

theorem first_eq_of_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : Space d → E}
    {u : Space d} (hg : DifferentiableAt ℝ g u) {k : Fin d} {L : E}
    (h : HasDerivAt (fun s : ℝ => g (u + s • axis k)) L 0) : first g u k = L :=
  (hasDerivAt_line hg k).unique h

theorem contDiffAt_first {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : Space d → E}
    {u : Space d} {m : ℕ} (hg : ContDiffAt ℝ (m + 1) g u) (i : Fin d) :
    ContDiffAt ℝ m (fun b => first g b i) u := by
  have h1 : ContDiffAt ℝ m (fderiv ℝ g) u := hg.fderiv_right (by simp)
  exact h1.clm_apply contDiffAt_const

theorem contDiffAt_metric_entry {chart : Space d → Space a} {u : Space d} {m : ℕ}
    (hc : ContDiffAt ℝ (m + 1) chart u) (i j : Fin d) :
    ContDiffAt ℝ m (fun b => metric chart b i j) u := by
  simp only [metric]
  exact (contDiffAt_first hc i).inner ℝ (contDiffAt_first hc j)

theorem contDiffAt_metric_inv_entry {chart : Space d → Space a} {u : Space d} {m : ℕ}
    (hc : ContDiffAt ℝ (m + 1) chart u) (hdet : 0 < (metric chart u).det) (i j : Fin d) :
    ContDiffAt ℝ m (fun b => (metric chart b)⁻¹ i j) u :=
  Cartan.Angular.contDiffAt_coordinateInv (fun r c => contDiffAt_metric_entry hc r c) hdet.ne' i j

theorem contDiffAt_gaussDensity {chart : Space d → Space a} {u : Space d} {m : ℕ}
    (hc : ContDiffAt ℝ (m + 1) chart u) (hdet : 0 < (metric chart u).det) :
    ContDiffAt ℝ m (gaussDensity chart) u := by
  have hD : ContDiffAt ℝ m (fun b => (metric chart b).det) u :=
    Cartan.Angular.contDiffAt_coordinateDet fun i j => contDiffAt_metric_entry hc i j
  have hY : ContDiffAt ℝ m chart u := hc.of_le (by simp)
  unfold gaussDensity Cartan.Axial.areaElement
  exact ((hY.norm_sq ℝ).neg.div_const 2).exp.mul (hD.sqrt hdet.ne')

theorem contDiffAt_tangentCoeffs {chart velocity : Space d → Space a} {u : Space d} {m : ℕ}
    (hc : ContDiffAt ℝ (m + 1) chart u) (hv : ContDiffAt ℝ m velocity u)
    (hdet : 0 < (metric chart u).det) (k : Fin d) :
    ContDiffAt ℝ m (fun b => tangentCoeffs chart b (velocity b) k) u := by
  simp only [tangentCoeffs, Matrix.mulVec, dotProduct]
  exact ContDiffAt.sum fun l _ =>
    (contDiffAt_metric_inv_entry hc hdet k l).mul ((contDiffAt_first hc l).inner ℝ hv)

/-- The coordinate derivative of the Gaussian density. -/
theorem first_gaussDensity {chart : Space d → Space a} {u : Space d} (hc : ContDiffAt ℝ 2 chart u)
    (hdet : 0 < (metric chart u).det) (k : Fin d) :
    first (gaussDensity chart) u k = gaussDensity chart u *
      (∑ i, ∑ j, (metric chart u)⁻¹ i j * ⟪first chart u i, second chart u k j⟫_ℝ -
        ⟪chart u, first chart u k⟫_ℝ) := by
  have hdiff : DifferentiableAt ℝ (gaussDensity chart) u :=
    (contDiffAt_gaussDensity (m := 1) (hc.of_le (by norm_num)) hdet).differentiableAt (by simp)
  have hY : DifferentiableAt ℝ chart u := hc.differentiableAt (by simp)
  have hYi : ∀ i, DifferentiableAt ℝ (fun b => first chart b i) u := fun i =>
    (contDiffAt_first (m := 1) (hc.of_le (by norm_num)) i).differentiableAt (by simp)
  apply first_eq_of_line hdiff
  have hent : ∀ i j, HasDerivAt (fun s : ℝ => metric chart (u + s • axis k) i j)
      (⟪second chart u k i, first chart u j⟫_ℝ + ⟪first chart u i, second chart u k j⟫_ℝ) 0 := by
    intro i j
    have := (hasDerivAt_line (hYi i) k).inner ℝ (hasDerivAt_line (hYi j) k)
    simp only [zero_smul, add_zero] at this
    simp only [metric]
    convert this using 1
    rw [add_comm]; rfl
  have hdetu : IsUnit (metric chart (u + (0 : ℝ) • axis k)).det := by
    simpa using isUnit_iff_ne_zero.mpr hdet.ne'
  have hD := hasDerivAt_det_real hent hdetu
  simp only [zero_smul, add_zero] at hD
  have hS := hD.sqrt (by simpa using hdet.ne')
  have hE := (((hasDerivAt_line hY k).norm_sq).neg.div_const 2).exp
  have hP := hE.mul hS
  simp only [zero_smul, add_zero] at hP
  have key : ∀ (E D S c r : ℝ), r ≠ 0 → D = r * r →
      E * r * (S - c) = E * (-(2 * c) / 2) * r + E * (D * (2 * S) / (2 * r)) := by
    intro E D S c r hr hD
    subst hD
    field_simp
    ring
  unfold gaussDensity Cartan.Axial.areaElement
  convert hP using 1
  rw [sum_inv_symm_inner' chart u (fun j => second chart u k j)]
  simp only [Pi.neg_apply, zero_smul, add_zero]
  exact key _ _ _ _ _ (Real.sqrt_pos.mpr hdet).ne' (Real.mul_self_sqrt hdet.le).symm


theorem mean_eq_sum (chart : Space d → Space a) (u : Space d) (w : Space a) :
    mean chart u w = ∑ i, ∑ j, (metric chart u)⁻¹ i j * ⟪second chart u j i, w⟫_ℝ := by
  simp [mean, shape, secondForm, Matrix.trace, Matrix.mul_apply]

theorem tangentPart_eq_sum (chart : Space d → Space a) (u : Space d) (w : Space a) :
    tangentPart chart u w = ∑ l, tangentCoeffs chart u w l • first chart u l := rfl

theorem inner_first_normalPart (chart : Space d → Space a) (u : Space d)
    (hdet : 0 < (metric chart u).det) (w : Space a) (i : Fin d) :
    ⟪first chart u i, normalPart chart u w⟫_ℝ = 0 := by
  rw [normalPart, inner_sub_right, ← real_inner_comm (first chart u i) (tangentPart chart u w),
    Cartan.NormalTube.inner_tangentPart_first chart u (isUnit_iff_ne_zero.mpr hdet.ne')]
  ring

/-- The pointwise divergence identity. -/
theorem divergence_identity {chart velocity : Space d → Space a} {u : Space d}
    (hc : ContDiffAt ℝ 2 chart u) (hdet : ∀ᶠ b in 𝓝 u, 0 < (metric chart b).det)
    (hv : ContDiffAt ℝ 1 velocity u) :
    gaussDensity chart u * (∑ i, ∑ j, (metric chart u)⁻¹ i j *
        ⟪first chart u i, first velocity u j⟫_ℝ - ⟪chart u, velocity u⟫_ℝ) =
      ∑ k, first (fun b => gaussDensity chart b * tangentCoeffs chart b (velocity b) k) u k -
        gaussDensity chart u * (mean chart u (normalPart chart u (velocity u)) +
          ⟪chart u, normalPart chart u (velocity u)⟫_ℝ) := by
  have hdet0 : 0 < (metric chart u).det := hdet.self_of_nhds
  have hc1 : ContDiffAt ℝ ((1 : ℕ) + 1) chart u := hc.of_le (by norm_num)
  set G := (metric chart u)⁻¹ with hG
  set ρJ := gaussDensity chart u
  set T : Space d → Fin d → ℝ := fun b l => tangentCoeffs chart b (velocity b) l with hT
  set NP : Space d → Space a := fun b => normalPart chart b (velocity b) with hNP
  have hTd : ∀ l, DifferentiableAt ℝ (fun b => T b l) u := fun l =>
    (contDiffAt_tangentCoeffs (m := 1) hc1 hv hdet0 l).differentiableAt (by simp)
  have hYd : DifferentiableAt ℝ chart u := hc.differentiableAt (by simp)
  have hYid : ∀ l, DifferentiableAt ℝ (fun b => first chart b l) u := fun l =>
    (contDiffAt_first (m := 1) hc1 l).differentiableAt (by simp)
  have hvd : DifferentiableAt ℝ velocity u := hv.differentiableAt (by simp)
  have hρd : DifferentiableAt ℝ (gaussDensity chart) u :=
    (contDiffAt_gaussDensity (m := 1) hc1 hdet0).differentiableAt (by simp)
  -- the decomposition of the velocity
  have hdecomp : ∀ b, velocity b = ∑ l, T b l • first chart b l + NP b := by
    intro b; simp [hT, hNP, normalPart, tangentPart_eq_sum]
  have hNPd : DifferentiableAt ℝ NP u := by
    have : NP = fun b => velocity b - ∑ l, T b l • first chart b l := by
      funext b; rw [hdecomp b]; abel
    rw [this]
    exact hvd.sub (DifferentiableAt.fun_sum fun l _ => (hTd l).smul (hYid l))
  -- Step B: the derivative of the velocity
  have hVj : ∀ j, first velocity u j = ∑ l, (first (fun b => T b l) u j • first chart u l +
      T u l • second chart u j l) + first NP u j := by
    intro j
    have hfun : velocity = fun b => ∑ l, T b l • first chart b l + NP b := funext hdecomp
    have hsum := (HasDerivAt.fun_sum (u := Finset.univ) fun l _ =>
      (hasDerivAt_line (hTd l) j).smul (hasDerivAt_line (hYid l) j)).add (hasDerivAt_line hNPd j)
    simp only [zero_smul, add_zero] at hsum
    conv_lhs => rw [hfun]
    apply first_eq_of_line (by rw [← hfun]; exact hvd)
    convert hsum using 1
    refine congrArg (· + first NP u j) (Finset.sum_congr rfl fun l _ => ?_)
    rw [add_comm]; rfl
  -- Step C: orthogonality of the normal part
  have hC : ∀ i j, ⟪first chart u i, first NP u j⟫_ℝ = -⟪second chart u j i, NP u⟫_ℝ := by
    intro i j
    have := Cartan.NormalTube.inner_fderiv_eq_neg (hYid i) hNPd
      (hdet.mono fun b hb => inner_first_normalPart chart b hb (velocity b) i) (axis j)
    change ⟪second chart u j i, NP u⟫_ℝ = -⟪first chart u i, first NP u j⟫_ℝ at this
    linarith
  -- Step D: the inverse metric
  have hD : ∀ j l, ∑ i, G i j * metric chart u i l = if j = l then 1 else 0 := by
    intro j l
    have := congrArg (fun A => A j l) (Matrix.nonsing_inv_mul (metric chart u)
      (isUnit_iff_ne_zero.mpr hdet0.ne'))
    simp only [Matrix.mul_apply, Matrix.one_apply] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hG, Cartan.NormalTube.metric_inv_symm]
  -- Step A: the derivative of the flux
  have hA : ∀ k, first (fun b => gaussDensity chart b * T b k) u k =
      first (gaussDensity chart) u k * T u k + ρJ * first (fun b => T b k) u k := by
    intro k
    apply first_eq_of_line (hρd.mul (hTd k))
    have := (hasDerivAt_line hρd k).mul (hasDerivAt_line (hTd k) k)
    simp only [zero_smul, add_zero] at this
    convert this using 1
  -- assemble
  have hInner : ∀ i j, ⟪first chart u i, first velocity u j⟫_ℝ =
      ∑ l, (first (fun b => T b l) u j * metric chart u i l + T u l * ⟪first chart u i, second chart u j l⟫_ℝ)
        - ⟪second chart u j i, NP u⟫_ℝ := by
    intro i j
    rw [hVj j, inner_add_right, inner_sum, hC i j]
    simp only [inner_add_right, inner_smul_right, metric]
    ring
  have hYV : ⟪chart u, velocity u⟫_ℝ = ∑ l, T u l * ⟪chart u, first chart u l⟫_ℝ + ⟪chart u, NP u⟫_ℝ := by
    rw [hdecomp u, inner_add_right, inner_sum]
    simp only [inner_smul_right]
  have hsym : ∀ i j l, ⟪first chart u i, second chart u j l⟫_ℝ = ⟪first chart u i, second chart u l j⟫_ℝ :=
    fun i j l => by rw [Cartan.NormalTube.second_symm hc j l]
  have hA1 : ∑ i, ∑ j, G i j * ∑ l, first (fun b => T b l) u j * metric chart u i l =
      ∑ j, first (fun b => T b j) u j := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    have : ∀ l, ∑ i, G i j * (first (fun b => T b l) u j * metric chart u i l) =
        first (fun b => T b l) u j * (if j = l then 1 else 0) := by
      intro l; rw [← hD j l, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_; ring
    simp_rw [this]
    simp
  have hA2 : ∑ i, ∑ j, G i j * ∑ l, T u l * ⟪first chart u i, second chart u j l⟫_ℝ =
      ∑ l, T u l * ∑ i, ∑ j, G i j * ⟪first chart u i, second chart u l j⟫_ℝ := by
    have e1 : ∀ i j, G i j * ∑ l, T u l * ⟪first chart u i, second chart u j l⟫_ℝ =
        ∑ l, T u l * (G i j * ⟪first chart u i, second chart u l j⟫_ℝ) := by
      intro i j
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hsym]; ring
    simp_rw [e1, Finset.mul_sum]
    calc _ = ∑ i, ∑ l, ∑ j, T u l * (G i j * ⟪first chart u i, second chart u l j⟫_ℝ) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  have hmean : mean chart u (NP u) = ∑ i, ∑ j, G i j * ⟪second chart u j i, NP u⟫_ℝ :=
    mean_eq_sum _ _ _
  have hsum : ∑ i, ∑ j, G i j * ⟪first chart u i, first velocity u j⟫_ℝ =
      ∑ j, first (fun b => T b j) u j +
        ∑ l, T u l * ∑ i, ∑ j, G i j * ⟪first chart u i, second chart u l j⟫_ℝ -
          mean chart u (NP u) := by
    rw [← hA1, ← hA2, hmean, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hInner, Finset.sum_add_distrib]
    ring
  have hk : ∑ k, first (fun b => gaussDensity chart b * T b k) u k =
      ρJ * (∑ l, T u l * ∑ i, ∑ j, G i j * ⟪first chart u i, second chart u l j⟫_ℝ) -
        ρJ * (∑ l, T u l * ⟪chart u, first chart u l⟫_ℝ) + ρJ * ∑ k, first (fun b => T b k) u k := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hA k, first_gaussDensity hc hdet0 k]
    ring
  change ρJ * (∑ i, ∑ j, G i j * ⟪first chart u i, first velocity u j⟫_ℝ -
      ⟪chart u, velocity u⟫_ℝ) =
      ∑ k, first (fun b => gaussDensity chart b * T b k) u k -
        ρJ * (mean chart u (NP u) + ⟪chart u, NP u⟫_ℝ)
  rw [hk, hsum, hYV]
  ring

end Cartan.GaussianSection
