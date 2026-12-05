import Cartan.Lib.CylinderLocationCoordinates

/-!
A defining function for the lifted level: `ψ y = (x / |x|, arsinh (|a| / |x|))` inverts the
cylinder coordinates (`a` the axial and `x` the nonaxial part of `y`), is homogeneous of degree
zero, and `equation ∘ ψ` cuts out the lifted level inside the sphere.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff InnerProductSpace

namespace Cartan.Cylinder

open Cartan.Round

def nonaxialL (dim : ℕ) : Space (dim + 6) →L[ℝ] Space 6 :=
  LinearMap.toContinuousLinearMap
    { toFun := nonaxial dim
      map_add' := fun p q => by ext i; simp [nonaxial]
      map_smul' := fun c p => by ext i; simp [nonaxial] }

def axialPartL (dim : ℕ) : Space (dim + 6) →L[ℝ] Space dim :=
  LinearMap.toContinuousLinearMap
    { toFun := axialPart dim
      map_add' := fun p q => by ext i; simp [axialPart]
      map_smul' := fun c p => by ext i; simp [axialPart] }

@[simp] lemma nonaxialL_apply (dim : ℕ) (y : Space (dim + 6)) : nonaxialL dim y = nonaxial dim y := rfl
@[simp] lemma axialPartL_apply (dim : ℕ) (y : Space (dim + 6)) : axialPartL dim y = axialPart dim y :=
  rfl

lemma nonaxial_add' (dim : ℕ) (y v : Space (dim + 6)) (s : ℝ) :
    nonaxial dim (y + s • v) = nonaxial dim y + s • nonaxial dim v := by
  simp [← nonaxialL_apply, map_add, map_smul]

lemma axialPart_add' (dim : ℕ) (y v : Space (dim + 6)) (s : ℝ) :
    axialPart dim (y + s • v) = axialPart dim y + s • axialPart dim v := by
  simp [← axialPartL_apply, map_add, map_smul]

set_option synthInstance.maxHeartbeats 400000 in
def appendRealL : (Space 6 × ℝ) →L[ℝ] Space 7 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => appendReal p.1 p.2
      map_add' := fun p q => by
        ext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [appendReal, PiLp.add_apply, PiLp.toLp_apply, Fin.snoc_last, Prod.fst_add,
            Prod.snd_add]
        · simp [appendReal]
      map_smul' := fun c p => by
        ext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [appendReal, PiLp.smul_apply, PiLp.toLp_apply, Fin.snoc_last, Prod.smul_fst,
            Prod.smul_snd, RingHom.id_apply]
        · simp [appendReal] }

set_option synthInstance.maxHeartbeats 400000 in
@[simp] lemma appendRealL_apply (p : Space 6 × ℝ) : appendRealL p = appendReal p.1 p.2 := by
  simp [appendRealL]

@[simp] lemma horizontal_appendReal (w : Space 6) (r : ℝ) : horizontal (appendReal w r) = w := by
  ext i; simp [horizontal, appendReal]

@[simp] lemma axial_appendReal (w : Space 6) (r : ℝ) : axial (appendReal w r) = r := by
  simp only [axial, appendReal, PiLp.toLp_apply, Fin.snoc_last]

lemma appendReal_horizontal_axial (p : Space 7) : appendReal (horizontal p) (axial p) = p := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [appendReal, PiLp.toLp_apply, Fin.snoc_last, axial]
  · simp [appendReal, horizontal]

lemma inner_appendReal (w w' : Space 6) (r r' : ℝ) :
    ⟪appendReal w r, appendReal w' r'⟫_ℝ = ⟪w, w'⟫_ℝ + r * r' := by
  rw [inner_space7]; simp

/-- The inverse of the cylinder coordinates, homogeneous of degree zero. -/
def liftInverse (dim : ℕ) (y : Space (dim + 6)) : Space 7 :=
  appendReal (‖nonaxial dim y‖⁻¹ • nonaxial dim y)
    (Real.arsinh (‖axialPart dim y‖ / ‖nonaxial dim y‖))

/-- The defining function of the lifted level. -/
def liftDefining (dim : ℕ) (equation : Space 7 → ℝ) (y : Space (dim + 6)) : ℝ :=
  equation (liftInverse dim y)

lemma liftInverse_location {dim : ℕ} {t : ℝ} {θ : Space 6} {dir : Space dim} (ht : 0 < t)
    (hθ : ‖θ‖ = 1) (hdir : ‖dir‖ = 1) : liftInverse dim (location t θ dir) = appendReal θ t := by
  have hc := Real.cosh_pos t
  have hth := tanh_pos_of_pos'' ht
  unfold liftInverse location
  rw [nonaxial_join', axialPart_join', norm_smul, norm_smul, hθ, hdir, mul_one, mul_one,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hc), abs_of_pos hth, inv_inv,
    smul_smul, mul_inv_cancel₀ hc.ne', one_smul, Real.tanh_eq_sinh_div_cosh]
  congr 1
  rw [show Real.sinh t / Real.cosh t / (Real.cosh t)⁻¹ = Real.sinh t by field_simp,
    Real.arsinh_sinh]

lemma liftInverse_smul {dim : ℕ} (y : Space (dim + 6)) {c : ℝ} (hc : 0 < c) :
    liftInverse dim (c • y) = liftInverse dim y := by
  unfold liftInverse
  rw [← nonaxialL_apply, ← axialPartL_apply, map_smul, map_smul, nonaxialL_apply, axialPartL_apply,
    norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hc, smul_smul]
  by_cases hx : nonaxial dim y = 0
  · simp [hx]
  have hxp : 0 < ‖nonaxial dim y‖ := norm_pos_iff.2 hx
  congr 2
  · field_simp
  · field_simp

lemma location_mem_level {dim : ℕ} {domain : Set (Space 7)} {equation : Space 7 → ℝ}
    {point : Space 7} (hp : point ∈ levels domain equation) {dir : Space dim} (hdir : ‖dir‖ = 1) :
    location (axial point) (horizontal point) dir ∈ liftedLevel dim domain equation :=
  ⟨point, hp, dir, hdir, rfl⟩

lemma liftInverse_location_level {dim : ℕ} {domain : Set (Space 7)} {equation : Space 7 → ℝ}
    {point : Space 7} (hp : point ∈ levels domain equation) {dir : Space dim} (hdir : ‖dir‖ = 1) :
    liftInverse dim (location (axial point) (horizontal point) dir) = point := by
  rw [liftInverse_location hp.2.1 hp.2.2.1 hdir, appendReal_horizontal_axial]

lemma norm_location {dim : ℕ} (t : ℝ) {θ : Space 6} {dir : Space dim} (hθ : ‖θ‖ = 1)
    (hdir : ‖dir‖ = 1) : ‖location t θ dir‖ = 1 := by
  have h : ‖location t θ dir‖ ^ 2 = 1 := by
    unfold location
    rw [norm_join_sq', norm_smul, norm_smul, hθ, hdir, mul_one, mul_one, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs, Real.tanh_eq_sinh_div_cosh]
    have hc := Real.cosh_pos t
    field_simp
    rw [Real.cosh_sq]
  have h0 := norm_nonneg (location t θ dir)
  nlinarith

lemma mem_liftedLevel_iff {dim : ℕ} {domain : Set (Space 7)} {equation : Space 7 → ℝ}
    (y : Space (dim + 6)) :
    y ∈ liftedLevel dim domain equation ↔
      ‖y‖ = 1 ∧ axialPart dim y ≠ 0 ∧ nonaxial dim y ≠ 0 ∧ liftInverse dim y ∈ domain ∧
        liftDefining dim equation y = 0 := by
  constructor
  · rintro ⟨point, hp, dir, hdir, rfl⟩
    have ht := hp.2.1
    have hc := Real.cosh_pos (axial point)
    have hth := tanh_pos_of_pos'' ht
    refine ⟨norm_location _ hp.2.2.1 hdir, ?_, ?_, ?_, ?_⟩
    · unfold location
      rw [axialPart_join']
      intro h
      have := congrArg norm h
      rw [norm_smul, hdir, mul_one, norm_zero, Real.norm_eq_abs, abs_of_pos hth] at this
      linarith
    · unfold location
      rw [nonaxial_join']
      intro h
      have := congrArg norm h
      rw [norm_smul, hp.2.2.1, mul_one, norm_zero, Real.norm_eq_abs,
        abs_of_pos (inv_pos.2 hc)] at this
      have := inv_pos.2 hc
      linarith
    · rw [liftInverse_location_level hp hdir]; exact hp.1
    · unfold liftDefining
      rw [liftInverse_location_level hp hdir]; exact hp.2.2.2
  · rintro ⟨hy, ha, hx, hdom, heq⟩
    set a := axialPart dim y with ha_def
    set x := nonaxial dim y with hx_def
    have hapos : 0 < ‖a‖ := norm_pos_iff.2 ha
    have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx
    have hsum : ‖a‖ ^ 2 + ‖x‖ ^ 2 = 1 := by
      rw [ha_def, hx_def, ← norm_join_sq', join_axialPart_nonaxial', hy]; norm_num
    set point := liftInverse dim y with hpoint
    have hax : axial point = Real.arsinh (‖a‖ / ‖x‖) := by
      simp only [hpoint, liftInverse, axial_appendReal]; rfl
    have hhor : horizontal point = ‖x‖⁻¹ • x := by
      simp only [hpoint, liftInverse, horizontal_appendReal]; rfl
    have hlev : point ∈ levels domain equation := by
      refine ⟨hdom, ?_, ?_, heq⟩
      · rw [hax]; exact Real.arsinh_pos_iff.2 (div_pos hapos hxpos)
      · rw [hhor, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hxpos.ne']
    refine ⟨point, hlev, ‖a‖⁻¹ • a, ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hapos.ne']
    · have hcosh : Real.cosh (Real.arsinh (‖a‖ / ‖x‖)) = ‖x‖⁻¹ := by
        rw [Real.cosh_arsinh]
        rw [show 1 + (‖a‖ / ‖x‖) ^ 2 = (‖x‖⁻¹) ^ 2 by field_simp; linarith [hsum]]
        exact Real.sqrt_sq (by positivity)
      have htanh : Real.tanh (Real.arsinh (‖a‖ / ‖x‖)) = ‖a‖ := by
        rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_arsinh, hcosh]
        field_simp
      unfold location
      rw [hax, hhor, htanh, hcosh, inv_inv, smul_smul, smul_smul, mul_inv_cancel₀ hapos.ne',
        mul_inv_cancel₀ hxpos.ne', one_smul, one_smul, ha_def, hx_def, join_axialPart_nonaxial']

/-- The open set on which the defining function is smooth. -/
def liftDomain (dim : ℕ) (domain : Set (Space 7)) : Set (Space (dim + 6)) :=
  {y | axialPart dim y ≠ 0 ∧ nonaxial dim y ≠ 0 ∧ liftInverse dim y ∈ domain}

lemma contDiffAt_liftInverse {dim : ℕ} {y : Space (dim + 6)} (ha : axialPart dim y ≠ 0)
    (hx : nonaxial dim y ≠ 0) : ContDiffAt ℝ ∞ (liftInverse dim) y := by
  have hX : ContDiffAt ℝ ∞ (fun z => nonaxial dim z) y := (nonaxialL dim).contDiff.contDiffAt
  have hA : ContDiffAt ℝ ∞ (fun z => axialPart dim z) y := (axialPartL dim).contDiff.contDiffAt
  have hnX : ContDiffAt ℝ ∞ (fun z => ‖nonaxial dim z‖) y :=
    (contDiffAt_norm ℝ hx).comp y hX
  have hnA : ContDiffAt ℝ ∞ (fun z => ‖axialPart dim z‖) y :=
    (contDiffAt_norm ℝ ha).comp y hA
  have hxpos : ‖nonaxial dim y‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have h1 : ContDiffAt ℝ ∞ (fun z => ‖nonaxial dim z‖⁻¹ • nonaxial dim z) y :=
    (hnX.inv hxpos).smul hX
  have h2 : ContDiffAt ℝ ∞ (fun z => Real.arsinh (‖axialPart dim z‖ / ‖nonaxial dim z‖)) y :=
    (hnA.div hnX hxpos).arsinh
  have h3 := appendRealL.contDiff.contDiffAt.comp y (h1.prodMk h2)
  have heq : liftInverse dim = appendRealL ∘ (fun z => (‖nonaxial dim z‖⁻¹ • nonaxial dim z,
      Real.arsinh (‖axialPart dim z‖ / ‖nonaxial dim z‖))) := by
    funext z; simp [liftInverse]
  rw [heq]
  exact h3

lemma isOpen_liftDomain (dim : ℕ) {domain : Set (Space 7)} (hdom : IsOpen domain) :
    IsOpen (liftDomain dim domain) := by
  have h1 : IsOpen {y : Space (dim + 6) | axialPart dim y ≠ 0 ∧ nonaxial dim y ≠ 0} :=
    (isOpen_ne_fun (axialPartL dim).continuous continuous_const).inter
      (isOpen_ne_fun (nonaxialL dim).continuous continuous_const)
  have h2 : ContinuousOn (liftInverse dim) {y : Space (dim + 6) | axialPart dim y ≠ 0 ∧
      nonaxial dim y ≠ 0} := fun y hy =>
    (contDiffAt_liftInverse hy.1 hy.2).continuousAt.continuousWithinAt
  have h3 := h2.isOpen_inter_preimage h1 hdom
  convert h3 using 1
  ext y
  simp [liftDomain, and_assoc]

lemma contDiffAt_liftDefining {dim : ℕ} {domain : Set (Space 7)} {equation : Space 7 → ℝ}
    (hdom : IsOpen domain) (hsm : ContDiffOn ℝ smoothOrder equation domain) {y : Space (dim + 6)}
    (hy : y ∈ liftDomain dim domain) : ContDiffAt ℝ ∞ (liftDefining dim equation) y :=
  (hsm.contDiffAt (hdom.mem_nhds hy.2.2)).comp y (contDiffAt_liftInverse hy.1 hy.2.1)

end Cartan.Cylinder
