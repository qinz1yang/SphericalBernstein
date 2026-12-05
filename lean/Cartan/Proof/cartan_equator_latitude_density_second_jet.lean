import Cartan.Defs
import Cartan.Spec.cartan_equator_latitude_density_second_jet
import Cartan.Lib.EquatorRotationDensity
import Cartan.Lib.EquatorLatitudeCoordinates

noncomputable section

open Set Filter Topology
open scoped ContDiff InnerProductSpace

namespace Cartan.EquatorLatitudeDensityJet

/-- A second-order jet at time zero: value, first derivative and second derivative. -/
def Jet2 (F : ℝ → ℝ) (x0 x1 x2 : ℝ) : Prop :=
  ∃ F' : ℝ → ℝ, (∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt F (F' t) t) ∧ HasDerivAt F' x2 0 ∧ F 0 = x0 ∧ F' 0 = x1

theorem Jet2.of_eq {F : ℝ → ℝ} {x0 x1 x2 y0 y1 y2 : ℝ} (h : Jet2 F x0 x1 x2)
    (h0 : x0 = y0) (h1 : x1 = y1) (h2 : x2 = y2) : Jet2 F y0 y1 y2 := by
  subst h0 h1 h2; exact h

theorem Jet2.congr {F G : ℝ → ℝ} {x0 x1 x2 : ℝ} (h : Jet2 F x0 x1 x2) (hFG : ∀ t, F t = G t) :
    Jet2 G x0 x1 x2 := by
  have : F = G := funext hFG
  subst this; exact h

theorem Jet2.hasDerivAt_deriv {F : ℝ → ℝ} {x0 x1 x2 : ℝ} (h : Jet2 F x0 x1 x2) :
    HasDerivAt (deriv F) x2 0 := by
  obtain ⟨F', hev, h2, -, -⟩ := h
  exact h2.congr_of_eventuallyEq (hev.mono fun t ht => ht.deriv)

theorem Jet2.hasDerivAt {F : ℝ → ℝ} {x0 x1 x2 : ℝ} (h : Jet2 F x0 x1 x2) : HasDerivAt F x1 0 := by
  obtain ⟨F', hev, -, -, h1⟩ := h
  rw [← h1]; exact hev.self_of_nhds

theorem Jet2.const (c : ℝ) : Jet2 (fun _ => c) c 0 0 :=
  ⟨fun _ => 0, Eventually.of_forall fun t => hasDerivAt_const t c, hasDerivAt_const 0 0, rfl, rfl⟩

theorem Jet2.add {F G : ℝ → ℝ} {a0 a1 a2 b0 b1 b2 : ℝ} (hF : Jet2 F a0 a1 a2) (hG : Jet2 G b0 b1 b2) :
    Jet2 (fun t => F t + G t) (a0 + b0) (a1 + b1) (a2 + b2) := by
  obtain ⟨F', hFe, hF2, hF0, hF1⟩ := hF
  obtain ⟨G', hGe, hG2, hG0, hG1⟩ := hG
  refine ⟨fun t => F' t + G' t, ?_, hF2.add hG2, by simp [hF0, hG0], by simp [hF1, hG1]⟩
  filter_upwards [hFe, hGe] with t hf hg
  exact hf.add hg

theorem Jet2.mul {F G : ℝ → ℝ} {a0 a1 a2 b0 b1 b2 : ℝ} (hF : Jet2 F a0 a1 a2) (hG : Jet2 G b0 b1 b2) :
    Jet2 (fun t => F t * G t) (a0 * b0) (a1 * b0 + a0 * b1)
      (a2 * b0 + a1 * b1 + (a1 * b1 + a0 * b2)) := by
  have hFd := hF.hasDerivAt
  have hGd := hG.hasDerivAt
  obtain ⟨F', hFe, hF2, hF0, hF1⟩ := hF
  obtain ⟨G', hGe, hG2, hG0, hG1⟩ := hG
  refine ⟨fun t => F' t * G t + F t * G' t, ?_, ?_, by simp [hF0, hG0], by simp [hF0, hG0, hF1, hG1]⟩
  · filter_upwards [hFe, hGe] with t hf hg
    exact hf.mul hg
  · have h3 : HasDerivAt (fun t => F' t * G t + F t * G' t)
        (a2 * G 0 + F' 0 * b1 + (a1 * G' 0 + F 0 * b2)) 0 := (hF2.mul hGd).add (hFd.mul hG2)
    rwa [hF0, hG0, hF1, hG1] at h3

theorem Jet2.sum {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℝ} {x0 x1 x2 : ι → ℝ}
    (h : ∀ i ∈ s, Jet2 (F i) (x0 i) (x1 i) (x2 i)) :
    Jet2 (fun t => ∑ i ∈ s, F i t) (∑ i ∈ s, x0 i) (∑ i ∈ s, x1 i) (∑ i ∈ s, x2 i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Jet2.const 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem Jet2.comp {F : ℝ → ℝ} {x0 x1 x2 : ℝ} (hF : Jet2 F x0 x1 x2) {g g' : ℝ → ℝ} {c2 : ℝ}
    (hg : ∀ᶠ y in 𝓝 x0, HasDerivAt g (g' y) y) (hg' : HasDerivAt g' c2 x0) :
    Jet2 (fun t => g (F t)) (g x0) (g' x0 * x1) (c2 * x1 * x1 + g' x0 * x2) := by
  have hFd := hF.hasDerivAt
  obtain ⟨F', hFe, hF2, hF0, hF1⟩ := hF
  have hlim : Tendsto F (𝓝 0) (𝓝 x0) := by
    rw [← hF0]; exact hFd.continuousAt.tendsto
  refine ⟨fun t => g' (F t) * F' t, ?_, ?_, by simp only [hF0], by simp only [hF0, hF1]⟩
  · filter_upwards [hFe, hlim.eventually hg] with t hf hgt
    exact hgt.comp t hf
  · rw [← hF0] at hg'
    have h3 : HasDerivAt (fun t => g' (F t) * F' t) (c2 * x1 * F' 0 + g' (F 0) * x2) 0 :=
      (hg'.comp 0 hFd).mul hF2
    rwa [hF0, hF1] at h3

theorem Jet2.of_contDiffAt {F : ℝ → ℝ} (hF : ContDiffAt ℝ 2 F 0) :
    Jet2 F (F 0) (deriv F 0) (deriv (deriv F) 0) := by
  refine ⟨deriv F, ?_, ?_, rfl, rfl⟩
  · filter_upwards [hF.eventually (by simp)] with t ht
    exact (ht.differentiableAt (by norm_num)).hasDerivAt
  · have h1 : ContDiffAt ℝ 1 (fun x => fderiv ℝ F x 1) 0 :=
      (hF.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
    exact (h1.differentiableAt (by norm_num)).hasDerivAt

theorem two_le_infty : (2 : ℕ∞ω) ≤ ∞ := by
  exact WithTop.coe_le_coe.mpr le_top

/-- Mixed partial derivatives commute for a jointly smooth function of time and space. -/
theorem mixed_partials {n : ℕ} {H : ℝ × Cartan.Vec n → ℝ} {p : Cartan.Vec n}
    (hH : ContDiffAt ℝ ∞ H (0, p)) (v : Cartan.Vec n) :
    HasDerivAt (fun t => fderiv ℝ (fun s => H (t, s)) p v)
      (fderiv ℝ (fun x => deriv (fun t => H (t, x)) 0) p v) 0 := by
  have hH2 : ContDiffAt ℝ 2 H (0, p) := hH.of_le two_le_infty
  have hev : ∀ᶠ q in 𝓝 ((0 : ℝ), p), DifferentiableAt ℝ H q :=
    (hH2.eventually (by simp)).mono fun q hq => hq.differentiableAt (by norm_num)
  have hD : HasFDerivAt (fderiv ℝ H) (fderiv ℝ (fderiv ℝ H) (0, p)) (0, p) :=
    ((hH2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hsymm := (hH.isSymmSndFDerivAt (by simp)).eq ((1 : ℝ), (0 : Cartan.Vec n)) (0, v)
  -- the time derivative of the spatial derivative
  have hcurve : HasDerivAt (fun t : ℝ => (t, p)) ((1 : ℝ), (0 : Cartan.Vec n)) 0 :=
    (hasDerivAt_id' 0).prodMk (hasDerivAt_const 0 p)
  have hb : HasDerivAt (fun t => fderiv ℝ H (t, p) (0, v))
      (fderiv ℝ (fderiv ℝ H) (0, p) (1, 0) (0, v)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => fderiv ℝ H (t, p)) (fderiv ℝ (fderiv ℝ H) (0, p) (1, 0)) 0 :=
      hD.comp_hasDerivAt (0 : ℝ) hcurve
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), v)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
  have hbe : (fun t => fderiv ℝ (fun s => H (t, s)) p v) =ᶠ[𝓝 0] fun t => fderiv ℝ H (t, p) (0, v) := by
    have hlim : Tendsto (fun t : ℝ => (t, p)) (𝓝 0) (𝓝 (0, p)) :=
      hcurve.continuousAt.tendsto
    filter_upwards [hlim.eventually hev] with t ht
    have hc : HasFDerivAt (fun s => H (t, s))
        ((fderiv ℝ H (t, p)).comp (ContinuousLinearMap.inr ℝ ℝ (Cartan.Vec n))) p :=
      ht.hasFDerivAt.comp p (hasFDerivAt_prodMk_right t p)
    rw [hc.fderiv]; simp
  -- the spatial derivative of the time derivative
  have hfe : (fun x => deriv (fun t => H (t, x)) 0) =ᶠ[𝓝 p] fun x => fderiv ℝ H (0, x) (1, 0) := by
    have hlim : Tendsto (fun x : Cartan.Vec n => ((0 : ℝ), x)) (𝓝 p) (𝓝 (0, p)) :=
      (continuous_const.prodMk continuous_id).continuousAt.tendsto
    filter_upwards [hlim.eventually hev] with x hx
    have hc : HasDerivAt (fun t => H (t, x)) (fderiv ℝ H (0, x) (1, 0)) 0 :=
      hx.hasFDerivAt.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_id' 0).prodMk (hasDerivAt_const 0 x))
    exact hc.deriv
  have hf : HasFDerivAt (fun x => fderiv ℝ H (0, x) (1, 0))
      ((fderiv ℝ H (0, p)).comp 0 +
        ((fderiv ℝ (fderiv ℝ H) (0, p)).comp (ContinuousLinearMap.inr ℝ ℝ (Cartan.Vec n))).flip (1, 0)) p :=
    (hD.comp p (hasFDerivAt_prodMk_right 0 p)).clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : Cartan.Vec n)) p)
  have hfd := (hf.congr_of_eventuallyEq hfe).fderiv
  rw [hfd]
  have hb' := hb.congr_of_eventuallyEq hbe
  convert hb' using 1
  simp [hsymm]

open Cartan.Polar Cartan.Round Cartan.Polar.Latitude in
/-- A function vanishing on the equator has zero derivative along the horizontal rotation fields. -/
theorem rotation_deriv_zero {k : ℕ} {g : Cartan.Vec (k + 6) → ℝ}
    (hg0 : ∀ x ∈ inSpace (equator k), g x = 0) {p : Cartan.Vec (k + 6)}
    (hp : p ∈ inSpace (equator k)) (hd : DifferentiableAt ℝ g p) (row col : Fin (k + 5)) :
    fderiv ℝ g p (p row.castSucc • axis col.castSucc - p col.castSucc • axis row.castSucc) = 0 := by
  obtain ⟨hpn, hps⟩ := mem_base.mp hp
  set v : Cartan.Vec (k + 6) := p row.castSucc • axis col.castSucc - p col.castSucc • axis row.castSucc
    with hv_def
  have hinner : ⟪p, v⟫_ℝ = 0 := by
    simp only [hv_def, inner_sub_right, inner_smul_right, axis, EuclideanSpace.inner_single_right]
    simp; ring
  have hlast : scalar v = 0 := by
    simp [hv_def, scalar, axis, Fin.castSucc_ne_last]
  by_cases hv : v = 0
  · rw [hv, map_zero]
  set r := ‖v‖ with hr
  have hr0 : r ≠ 0 := norm_ne_zero_iff.mpr hv
  set w : Cartan.Vec (k + 6) := r⁻¹ • v with hw
  have hwn : ‖w‖ = 1 := by
    rw [hw, norm_smul, norm_inv, norm_norm, ← hr, inv_mul_cancel₀ hr0]
  have hpw : ⟪p, w⟫_ℝ = 0 := by rw [hw, inner_smul_right, hinner, mul_zero]
  have hwl : scalar w = 0 := by
    simp only [hw, scalar] at hlast ⊢
    simp [hlast]
  have hmem : ∀ s : ℝ, Real.cos s • p + Real.sin s • w ∈ inSpace (equator k) := by
    intro s
    apply mem_base.mpr
    constructor
    · have hsq : ‖Real.cos s • p + Real.sin s • w‖ ^ 2 = 1 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right, hpw, hpn, hwn,
          Real.norm_eq_abs, Real.norm_eq_abs]
        simp only [mul_zero, mul_one, add_zero, sq_abs]
        exact Real.cos_sq_add_sin_sq s
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [hsq, one_pow])
    · simp only [scalar] at hps hwl ⊢
      simp [hps, hwl]
  have hcurve : HasDerivAt (fun s : ℝ => Real.cos s • p + Real.sin s • w) w 0 := by
    have := ((Real.hasDerivAt_cos 0).smul_const p).add ((Real.hasDerivAt_sin 0).smul_const w)
    convert this using 1
    simp
  have h0 : (fun s : ℝ => Real.cos s • p + Real.sin s • w) 0 = p := by simp
  have hcomp : HasDerivAt (fun s : ℝ => g (Real.cos s • p + Real.sin s • w)) (fderiv ℝ g p w) 0 := by
    have hd' : HasFDerivAt g (fderiv ℝ g p) ((fun s : ℝ => Real.cos s • p + Real.sin s • w) 0) := by
      rw [h0]; exact hd.hasFDerivAt
    exact hd'.comp_hasDerivAt (0 : ℝ) hcurve
  have hconst : (fun s : ℝ => g (Real.cos s • p + Real.sin s • w)) = fun _ => 0 :=
    funext fun s => hg0 _ (hmem s)
  rw [hconst] at hcomp
  have hw0 : fderiv ℝ g p w = 0 := hcomp.unique (hasDerivAt_const 0 0)
  have hvw : v = r • w := by rw [hw, smul_smul, mul_inv_cancel₀ hr0, one_smul]
  rw [hvw, map_smul, hw0, smul_zero]

open Cartan.Polar Cartan.Round in
theorem density_second_jet : Cartan.Spec.cartan_equator_latitude_density_second_jet := by
  intro k H hzero hsmooth p hp
  have hHp : ContDiffAt ℝ ∞ H (0, p) := hsmooth p hp
  -- the joint spatial derivative is smooth
  have hD : ContDiffAt ℝ ∞ (fun pair : ℝ × Cartan.Vec (k + 6) =>
      fderiv ℝ (fun s => H (pair.1, s)) pair.2) (0, p) := by
    have hu : ContDiffAt ℝ ∞ (Function.uncurry (fun (pair : ℝ × Cartan.Vec (k + 6))
        (s : Cartan.Vec (k + 6)) => H (pair.1, s))) (((0 : ℝ), p), p) :=
      hHp.comp (f := fun q : (ℝ × Cartan.Vec (k + 6)) × Cartan.Vec (k + 6) => (q.1.1, q.2)) ((0, p), p)
        (contDiffAt_fst.fst.prodMk contDiffAt_snd)
    exact hu.fderiv (g := Prod.snd) contDiffAt_snd (by simp)
  have hcoord : ∀ i : Fin (k + 6), ContDiffAt ℝ ∞ (fun pair : ℝ × Cartan.Vec (k + 6) => pair.2 i) (0, p) :=
    fun i => ((contDiff_euclidean.mp contDiff_id i).comp contDiff_snd).contDiffAt
  have hR : ∀ row col : Fin (k + 5), ContDiffAt ℝ ∞ (fun pair : ℝ × Cartan.Vec (k + 6) =>
      equatorRotationDeriv row col (fun s => H (pair.1, s)) pair.2) (0, p) := by
    intro row col
    exact hD.clm_apply (((hcoord _).smul contDiffAt_const).sub ((hcoord _).smul contDiffAt_const))
  have hS : ContDiffAt ℝ ∞ (fun pair : ℝ × Cartan.Vec (k + 6) =>
      equatorSlopeSq k (fun s => H (pair.1, s)) pair.2) (0, p) := by
    unfold equatorSlopeSq
    apply ContDiffAt.sum; intro row _
    apply ContDiffAt.sum; intro col _
    exact (hR row col).pow 2
  have hcos : ContDiffAt ℝ ∞ (fun pair : ℝ × Cartan.Vec (k + 6) => Real.cos (H (pair.1, pair.2))) (0, p) :=
    have hH' : ContDiffAt ℝ ∞ (fun pair : ℝ × Cartan.Vec (k + 6) => H (pair.1, pair.2)) (0, p) := hHp
    Real.contDiff_cos.contDiffAt.comp ((0 : ℝ), p) hH'
  have hslope0 : ∀ (field : Cartan.Vec (k + 6) → ℝ) (x : Cartan.Vec (k + 6)), 0 ≤ equatorSlopeSq k field x :=
    fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨?_, ?_, ?_⟩
  · -- the initial speed is smooth
    have hswap : ContDiffAt ℝ ∞ (Function.uncurry (fun x t => H (t, x))) (p, (0 : ℝ)) :=
      hHp.comp (f := Prod.swap) (p, 0) (contDiffAt_snd.prodMk contDiffAt_fst)
    have hd := hswap.fderiv (m := (∞ : ℕ∞ω)) (g := fun _ => (0 : ℝ)) contDiffAt_const (by simp)
    exact (hd.clm_apply (contDiffAt_const (c := (1 : ℝ)))).of_le two_le_infty
  · -- the density is jointly smooth
    have hpos : Real.cos (H (0, p)) ^ 2 + equatorSlopeSq k (fun s => H (0, s)) p ≠ 0 := by
      have h1 := hslope0 (fun s => H (0, s)) p
      rw [hzero p hp, Real.cos_zero, one_pow]
      exact ne_of_gt (by linarith)
    have := (hcos.pow (k + 3)).mul (((hcos.pow 2).add hS).sqrt hpos)
    exact this.of_le two_le_infty
  · -- the second time derivative of the density
    set f := equatorHeightSpeed H with hf
    have ha : Jet2 (fun t => H (t, p)) 0 (f p) (deriv (deriv (fun t => H (t, p))) 0) := by
      have hsm : ContDiffAt ℝ ∞ (fun t : ℝ => H (t, p)) 0 :=
        hHp.comp (0 : ℝ) (contDiffAt_id.prodMk contDiffAt_const)
      exact (Jet2.of_contDiffAt (hsm.of_le two_le_infty)).of_eq (hzero p hp) rfl rfl
    have hc : Jet2 (fun t => Real.cos (H (t, p))) 1 0 (-(f p * f p)) :=
      (ha.comp (g := Real.cos) (g' := fun y => -Real.sin y) (c2 := -Real.cos 0)
        (Eventually.of_forall fun y => Real.hasDerivAt_cos y) (Real.hasDerivAt_sin 0).neg).of_eq
        (by simp) (by simp) (by simp)
    have hcm : Jet2 (fun t => Real.cos (H (t, p)) ^ (k + 3)) 1 0 (-((k : ℝ) + 3) * (f p * f p)) :=
      (hc.comp (g := fun y => y ^ (k + 3)) (g' := fun y => ((k + 3 : ℕ) : ℝ) * y ^ (k + 3 - 1))
        (Eventually.of_forall fun y => hasDerivAt_pow (k + 3) y)
        ((hasDerivAt_pow (k + 3 - 1) 1).const_mul _)).of_eq (by simp) (by simp) (by push_cast; ring)
    have hc2 : Jet2 (fun t => Real.cos (H (t, p)) ^ 2) 1 0 (-2 * (f p * f p)) :=
      ((hc.mul hc).congr fun t => (sq _).symm).of_eq (by simp) (by simp) (by ring)
    have hb : ∀ row col : Fin (k + 5), Jet2 (fun t => equatorRotationDeriv row col (fun s => H (t, s)) p) 0
        (equatorRotationDeriv row col f p)
        (deriv (deriv (fun t => equatorRotationDeriv row col (fun s => H (t, s)) p)) 0) := by
      intro row col
      have hsm : ContDiffAt ℝ ∞ (fun t => equatorRotationDeriv row col (fun s => H (t, s)) p) 0 := by
        have hu : ContDiffAt ℝ ∞ (Function.uncurry (fun (t : ℝ) (s : Cartan.Vec (k + 6)) => H (t, s)))
            ((0 : ℝ), p) := hHp
        exact (hu.fderiv (g := fun _ => p) contDiffAt_const (by simp)).clm_apply contDiffAt_const
      refine (Jet2.of_contDiffAt (hsm.of_le two_le_infty)).of_eq ?_ ?_ rfl
      · have hd0 : DifferentiableAt ℝ (fun s => H (0, s)) p :=
          ((hHp.comp p (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp))
        exact rotation_deriv_zero (g := fun s => H (0, s)) (fun x hx => hzero x hx) hp hd0 row col
      · exact (mixed_partials hHp _).deriv
    have hbsq : ∀ row col : Fin (k + 5), Jet2 (fun t => equatorRotationDeriv row col (fun s => H (t, s)) p ^ 2) 0 0
        (2 * equatorRotationDeriv row col f p ^ 2) := fun row col =>
      (((hb row col).mul (hb row col)).congr fun t => (sq _).symm).of_eq (by simp) (by simp) (by ring)
    have hS0 : Jet2 (fun t => equatorSlopeSq k (fun s => H (t, s)) p) 0 0 (2 * equatorSlopeSq k f p) :=
      (Jet2.sum Finset.univ fun row _ => Jet2.sum (Finset.Ioi row) fun col _ => hbsq row col).of_eq
        (by simp) (by simp) (by simp [equatorSlopeSq, Finset.mul_sum])
    have hu : Jet2 (fun t => Real.cos (H (t, p)) ^ 2 + equatorSlopeSq k (fun s => H (t, s)) p) 1 0
        (-2 * (f p * f p) + 2 * equatorSlopeSq k f p) :=
      (hc2.add hS0).of_eq (by simp) (by simp) rfl
    have hsqrt_d : DifferentiableAt ℝ (fun y : ℝ => 1 / (2 * Real.sqrt y)) 1 :=
      (differentiableAt_const _).div ((Real.hasDerivAt_sqrt one_ne_zero).differentiableAt.const_mul 2) (by simp)
    have hr : Jet2 (fun t => Real.sqrt (Real.cos (H (t, p)) ^ 2 + equatorSlopeSq k (fun s => H (t, s)) p)) 1 0
        (-(f p * f p) + equatorSlopeSq k f p) :=
      (hu.comp (g := Real.sqrt) (g' := fun y => 1 / (2 * Real.sqrt y))
        ((eventually_ne_nhds one_ne_zero).mono fun y hy => Real.hasDerivAt_sqrt hy)
        hsqrt_d.hasDerivAt).of_eq (by simp) (by simp) (by simp; ring)
    exact (hcm.mul hr).hasDerivAt_deriv.congr_deriv (by unfold equatorEnergyDensity; ring)

end Cartan.EquatorLatitudeDensityJet

namespace Cartan.Proof

theorem cartan_equator_latitude_density_second_jet : Cartan.Spec.cartan_equator_latitude_density_second_jet :=
  Cartan.EquatorLatitudeDensityJet.density_second_jet

end Cartan.Proof
