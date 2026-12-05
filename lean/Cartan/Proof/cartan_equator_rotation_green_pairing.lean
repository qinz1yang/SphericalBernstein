import Cartan.Spec.cartan_equator_rotation_green_pairing
import Cartan.Lib.EquatorLatitudeCoordinates

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff

namespace Cartan.Proof.EquatorRotationGreen

open Cartan.Round Cartan.Polar

/-- The rotation by the angle `s` in the coordinate plane of `axis i` and `axis j`. -/
def rot {m : ℕ} (i j : Fin m) (s : ℝ) (p : Cartan.Vec m) : Cartan.Vec m :=
  p + (Real.cos s - 1) • (p i • axis i + p j • axis j) + Real.sin s • (p i • axis j - p j • axis i)

theorem rot_apply {m : ℕ} (i j : Fin m) (s : ℝ) (p : Cartan.Vec m) (l : Fin m) :
    rot i j s p l = p l + (Real.cos s - 1) * (p i * (if l = i then 1 else 0) +
      p j * (if l = j then 1 else 0)) + Real.sin s * (p i * (if l = j then 1 else 0) -
      p j * (if l = i then 1 else 0)) := by
  simp [rot, axis]
  split_ifs <;> ring

theorem rot_apply_left {m : ℕ} {i j : Fin m} (hij : i ≠ j) (s : ℝ) (p : Cartan.Vec m) :
    rot i j s p i = Real.cos s * p i - Real.sin s * p j := by
  rw [rot_apply]; simp [hij]; ring

theorem rot_apply_right {m : ℕ} {i j : Fin m} (hij : i ≠ j) (s : ℝ) (p : Cartan.Vec m) :
    rot i j s p j = Real.sin s * p i + Real.cos s * p j := by
  rw [rot_apply]; simp [hij.symm]; ring

theorem rot_apply_other {m : ℕ} {i j l : Fin m} (hi : l ≠ i) (hj : l ≠ j) (s : ℝ)
    (p : Cartan.Vec m) : rot i j s p l = p l := by
  rw [rot_apply]; simp [hi, hj]

theorem rot_zero {m : ℕ} (i j : Fin m) (p : Cartan.Vec m) : rot i j 0 p = p := by
  simp [rot]

theorem rot_sub {m : ℕ} (i j : Fin m) (s : ℝ) (p q : Cartan.Vec m) :
    rot i j s p - rot i j s q = rot i j s (p - q) := by
  ext l; simp only [PiLp.sub_apply, rot_apply]; ring

theorem norm_rot {m : ℕ} {i j : Fin m} (hij : i ≠ j) (s : ℝ) (p : Cartan.Vec m) :
    ‖rot i j s p‖ = ‖p‖ := by
  have h : ‖rot i j s p‖ ^ 2 = ‖p‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, ← sub_eq_zero,
      ← Finset.sum_sub_distrib, Fintype.sum_eq_add i j hij]
    · rw [rot_apply_left hij, rot_apply_right hij]
      linear_combination (p i ^ 2 + p j ^ 2) * Real.sin_sq_add_cos_sq s
    · rintro l ⟨hli, hlj⟩
      rw [rot_apply_other hli hlj]; ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

theorem rot_neg_rot {m : ℕ} {i j : Fin m} (hij : i ≠ j) (s : ℝ) (p : Cartan.Vec m) :
    rot i j (-s) (rot i j s p) = p := by
  ext l
  by_cases hli : l = i
  · rw [hli, rot_apply_left hij, rot_apply_left hij, rot_apply_right hij, Real.cos_neg,
      Real.sin_neg]
    linear_combination p i * Real.sin_sq_add_cos_sq s
  · by_cases hlj : l = j
    · rw [hlj, rot_apply_right hij, rot_apply_left hij, rot_apply_right hij, Real.cos_neg,
        Real.sin_neg]
      linear_combination p j * Real.sin_sq_add_cos_sq s
    · rw [rot_apply_other hli hlj, rot_apply_other hli hlj]

theorem isometry_rot {m : ℕ} {i j : Fin m} (hij : i ≠ j) (s : ℝ) : Isometry (rot i j s) :=
  Isometry.of_dist_eq fun p q => by rw [dist_eq_norm, dist_eq_norm, rot_sub, norm_rot hij]

theorem hasDerivAt_rot {m : ℕ} {i j : Fin m} (hij : i ≠ j) (s : ℝ) (p : Cartan.Vec m) :
    HasDerivAt (fun t => rot i j t p) (rot i j s p i • axis j - rot i j s p j • axis i) s := by
  have h1 : HasDerivAt (fun t => rot i j t p) ((-Real.sin s) • (p i • axis i + p j • axis j) +
      Real.cos s • (p i • axis j - p j • axis i)) s :=
    ((((Real.hasDerivAt_cos s).sub_const 1).smul_const (p i • axis i + p j • axis j)).const_add
      p).add ((Real.hasDerivAt_sin s).smul_const (p i • axis j - p j • axis i))
  convert h1 using 1
  rw [rot_apply_left hij, rot_apply_right hij]
  ext l
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The plane rotation as an isometry of the unit sphere. -/
def rotSphere {m : ℕ} {i j : Fin m} (hij : i ≠ j) (s : ℝ) :
    sphere (0 : Cartan.Vec m) 1 ≃ᵢ sphere (0 : Cartan.Vec m) 1 where
  toFun x := ⟨rot i j s x.1, by
    rw [mem_sphere_zero_iff_norm, norm_rot hij]; exact mem_sphere_zero_iff_norm.mp x.2⟩
  invFun x := ⟨rot i j (-s) x.1, by
    rw [mem_sphere_zero_iff_norm, norm_rot hij]; exact mem_sphere_zero_iff_norm.mp x.2⟩
  left_inv x := Subtype.ext (rot_neg_rot hij s x.1)
  right_inv x := Subtype.ext (by simpa using rot_neg_rot hij (-s) x.1)
  isometry_toFun := Isometry.of_dist_eq fun x y => (isometry_rot hij s).dist_eq x.1 y.1

theorem mem_equator_iff {k : ℕ} (x : Cartan.Sphere (k + 5)) :
    x ∈ equator k ↔ x.val (Fin.last (k + 5)) = 0 := by
  have hi : Fin.natAdd k (Fin.last 5) = Fin.last (k + 5) := Fin.ext (by simp)
  change x.val (Fin.natAdd k (Fin.last 5)) = 0 ↔ _
  rw [hi]

theorem isClosed_equator (k : ℕ) : IsClosed (equator k) := by
  have h : equator k = {x : Cartan.Sphere (k + 5) | x.val (Fin.last (k + 5)) = 0} := by
    ext x; exact mem_equator_iff x
  rw [h]
  exact isClosed_eq ((contDiff_euclidean.mp (contDiff_id (𝕜 := ℝ) (n := 0)) (Fin.last (k + 5))).continuous.comp
    continuous_subtype_val) continuous_const

theorem rot_mem {k : ℕ} {i j : Fin (k + 5 + 1)} (hij : i ≠ j) (hi : i ≠ Fin.last (k + 5))
    (hj : j ≠ Fin.last (k + 5)) (s : ℝ) {p : Cartan.Vec (k + 6)}
    (hp : p ∈ inSpace (equator k)) : rot i j s p ∈ inSpace (equator k) := by
  rw [Latitude.mem_base] at hp ⊢
  refine ⟨by rw [norm_rot hij]; exact hp.1, ?_⟩
  unfold Latitude.scalar at hp ⊢
  rw [rot_apply_other (Ne.symm hi) (Ne.symm hj)]; exact hp.2

theorem integral_rot {k : ℕ} {i j : Fin (k + 5 + 1)} (hij : i ≠ j) (hi : i ≠ Fin.last (k + 5))
    (hj : j ≠ Fin.last (k + 5)) (s : ℝ) (g : Cartan.Vec (k + 6) → ℝ) :
    ∫ x in equator k, g (rot i j s x.val) ∂μH[(k : ℝ) + 4] =
      ∫ x in equator k, g x.val ∂μH[(k : ℝ) + 4] := by
  let e := rotSphere hij s
  have hpre : e ⁻¹' equator k = equator k := by
    ext x
    rw [Set.mem_preimage, mem_equator_iff, mem_equator_iff]
    change rot i j s x.val (Fin.last (k + 5)) = 0 ↔ _
    rw [rot_apply_other (Ne.symm hi) (Ne.symm hj)]
  have h := (e.measurePreserving_hausdorffMeasure ((k : ℝ) + 4)).setIntegral_preimage_emb
    e.toHomeomorph.toMeasurableEquiv.measurableEmbedding (fun y => g y.val) (equator k)
  rw [hpre] at h
  exact h

theorem integrable_of_continuousOn {k : ℕ} (harea : Cartan.area (equator k) < ⊤)
    {f : Cartan.Sphere (k + 5) → ℝ} (hf : ContinuousOn f (equator k)) :
    Integrable f (μH[(k : ℝ) + 4].restrict (equator k)) := by
  have hmeas : MeasurableSet (equator k) := (isClosed_equator k).measurableSet
  have : IsFiniteMeasure (μH[(k : ℝ) + 4].restrict (equator k)) :=
    isFiniteMeasure_restrict.mpr harea.ne
  obtain ⟨C, hC⟩ := (isClosed_equator k).isCompact.exists_bound_of_continuousOn hf
  exact Integrable.of_bound (hf.aestronglyMeasurable hmeas) C (ae_restrict_of_forall_mem hmeas hC)

theorem integrableOn_equator {k : ℕ} (harea : Cartan.area (equator k) < ⊤)
    {g : Cartan.Vec (k + 6) → ℝ} (hg : ∀ p ∈ inSpace (equator k), ContinuousAt g p) :
    IntegrableOn (fun x : Cartan.Sphere (k + 5) => g x.val) (equator k) μH[(k : ℝ) + 4] :=
  integrable_of_continuousOn harea fun x hx =>
    ((hg x.val ⟨x, hx, rfl⟩).comp continuous_subtype_val.continuousAt).continuousWithinAt

theorem contDiff_rotField {m : ℕ} (i j : Fin m) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun q : Cartan.Vec m => q i • axis j - q j • axis i) := by
  have hi : ContDiff ℝ n (fun q : Cartan.Vec m => q i) := contDiff_euclidean.mp contDiff_id i
  have hj : ContDiff ℝ n (fun q : Cartan.Vec m => q j) := contDiff_euclidean.mp contDiff_id j
  exact (hi.smul contDiff_const).sub (hj.smul contDiff_const)

theorem rotDeriv_contDiffAt {k : ℕ} (row col : Fin (k + 5)) {u : Cartan.Vec (k + 6) → ℝ}
    {p : Cartan.Vec (k + 6)} {m n : WithTop ℕ∞} (hu : ContDiffAt ℝ n u p) (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ m (equatorRotationDeriv row col u) p :=
  (hu.fderiv_right hmn).clm_apply (contDiff_rotField row.castSucc col.castSucc).contDiffAt

theorem integral_rotDeriv_eq_zero {k : ℕ} (row col : Fin (k + 5)) (hrc : row ≠ col)
    (u : Cartan.Vec (k + 6) → ℝ) (harea : Cartan.area (equator k) < ⊤)
    (hu : ∀ p ∈ inSpace (equator k), ContDiffAt ℝ 1 u p) :
    equatorIntegral k (equatorRotationDeriv row col u) = 0 := by
  set i : Fin (k + 5 + 1) := row.castSucc with hi_def
  set j : Fin (k + 5 + 1) := col.castSucc with hj_def
  have hij : i ≠ j := fun h => hrc (Fin.castSucc_injective _ h)
  have hi : i ≠ Fin.last (k + 5) := (Fin.castSucc_lt_last row).ne
  have hj : j ≠ Fin.last (k + 5) := (Fin.castSucc_lt_last col).ne
  have hmeas : MeasurableSet (equator k) := (isClosed_equator k).measurableSet
  have : IsFiniteMeasure (μH[(k : ℝ) + 4].restrict (equator k)) :=
    isFiniteMeasure_restrict.mpr harea.ne
  set X : Cartan.Vec (k + 6) → Cartan.Vec (k + 6) := fun q => q i • axis j - q j • axis i
    with hX_def
  have hXc : Continuous X := (contDiff_rotField (n := 0) i j).continuous
  have hLcont : ∀ p ∈ inSpace (equator k), ContinuousAt (fun q => fderiv ℝ u q (X q)) p :=
    fun p hp => ((hu p hp).continuousAt_fderiv one_ne_zero).clm_apply hXc.continuousAt
  obtain ⟨C, hC⟩ := (Latitude.compact_base k).exists_bound_of_continuousOn
    (fun p hp => (hLcont p hp).continuousWithinAt)
  have hmem : ∀ (s : ℝ) (x : Cartan.Sphere (k + 5)), x ∈ equator k →
      rot i j s x.val ∈ inSpace (equator k) := fun s x hx => rot_mem hij hi hj s ⟨x, hx, rfl⟩
  have hFcont : ∀ s, ContinuousOn (fun x : Cartan.Sphere (k + 5) => u (rot i j s x.val))
      (equator k) := fun s x hx =>
    ((hu _ (hmem s x hx)).continuousAt.comp (f := fun y : Cartan.Sphere (k + 5) => rot i j s y.val)
      ((isometry_rot hij s).continuous.comp continuous_subtype_val).continuousAt).continuousWithinAt
  have hF'cont : ContinuousOn (fun x : Cartan.Sphere (k + 5) =>
      fderiv ℝ u (rot i j 0 x.val) (X (rot i j 0 x.val))) (equator k) := fun x hx =>
    ((hLcont _ (hmem 0 x hx)).comp (f := fun y : Cartan.Sphere (k + 5) => rot i j 0 y.val)
      ((isometry_rot hij 0).continuous.comp continuous_subtype_val).continuousAt).continuousWithinAt
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μH[(k : ℝ) + 4].restrict (equator k))
    (F := fun s (x : Cartan.Sphere (k + 5)) => u (rot i j s x.val))
    (F' := fun s (x : Cartan.Sphere (k + 5)) => fderiv ℝ u (rot i j s x.val) (X (rot i j s x.val)))
    (x₀ := 0) (bound := fun _ => C) (s := univ) univ_mem
    (Eventually.of_forall fun s => (hFcont s).aestronglyMeasurable hmeas)
    (integrable_of_continuousOn harea (hFcont 0))
    (hF'cont.aestronglyMeasurable hmeas)
    (ae_restrict_of_forall_mem hmeas fun x hx s _ => hC _ (hmem s x hx))
    (integrable_const C)
    (ae_restrict_of_forall_mem hmeas fun x hx s _ =>
      ((hu _ (hmem s x hx)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt s
        (hasDerivAt_rot hij s x.val))
  have hconst : (fun s => ∫ x, u (rot i j s x.val) ∂(μH[(k : ℝ) + 4].restrict (equator k))) =
      fun _ => ∫ x in equator k, u x.val ∂μH[(k : ℝ) + 4] :=
    funext fun s => integral_rot hij hi hj s u
  rw [hconst] at key
  have h0 := key.2.unique (hasDerivAt_const _ _)
  simp only [rot_zero] at h0
  exact h0

theorem eqI_congr {k : ℕ} {g h : Cartan.Vec (k + 6) → ℝ}
    (hgh : ∀ p ∈ inSpace (equator k), g p = h p) : equatorIntegral k g = equatorIntegral k h :=
  setIntegral_congr_fun (isClosed_equator k).measurableSet fun x hx => hgh x.val ⟨x, hx, rfl⟩

theorem eqI_add {k : ℕ} {g h : Cartan.Vec (k + 6) → ℝ}
    (hg : IntegrableOn (fun x : Cartan.Sphere (k + 5) => g x.val) (equator k) μH[(k : ℝ) + 4])
    (hh : IntegrableOn (fun x : Cartan.Sphere (k + 5) => h x.val) (equator k) μH[(k : ℝ) + 4]) :
    equatorIntegral k (fun p => g p + h p) = equatorIntegral k g + equatorIntegral k h :=
  integral_add hg hh

theorem eqI_sub {k : ℕ} {g h : Cartan.Vec (k + 6) → ℝ}
    (hg : IntegrableOn (fun x : Cartan.Sphere (k + 5) => g x.val) (equator k) μH[(k : ℝ) + 4])
    (hh : IntegrableOn (fun x : Cartan.Sphere (k + 5) => h x.val) (equator k) μH[(k : ℝ) + 4]) :
    equatorIntegral k (fun p => g p - h p) = equatorIntegral k g - equatorIntegral k h :=
  integral_sub hg hh

theorem eqI_const_mul {k : ℕ} (c : ℝ) (g : Cartan.Vec (k + 6) → ℝ) :
    equatorIntegral k (fun p => c * g p) = c * equatorIntegral k g :=
  integral_const_mul c _

theorem eqI_sum {k : ℕ} {ι : Type*} (s : Finset ι) (g : ι → Cartan.Vec (k + 6) → ℝ)
    (hg : ∀ a ∈ s, IntegrableOn (fun x : Cartan.Sphere (k + 5) => g a x.val) (equator k)
      μH[(k : ℝ) + 4]) :
    equatorIntegral k (fun p => ∑ a ∈ s, g a p) = ∑ a ∈ s, equatorIntegral k (g a) :=
  integral_finsetSum s hg

theorem pair_identity {k : ℕ} (row col : Fin (k + 5)) (hrc : row ≠ col)
    (f : Cartan.Vec (k + 6) → ℝ) (harea : Cartan.area (equator k) < ⊤)
    (hf : ∀ p ∈ inSpace (equator k), ContDiffAt ℝ 2 f p) :
    equatorIntegral k (fun p => equatorRotationDeriv row col f p ^ 2) =
      -equatorIntegral k (fun p => f p * equatorRotationDeriv row col
        (equatorRotationDeriv row col f) p) := by
  set g := equatorRotationDeriv row col f with hg_def
  have hg : ∀ p ∈ inSpace (equator k), ContDiffAt ℝ 1 g p := fun p hp =>
    rotDeriv_contDiffAt row col (hf p hp) (by norm_num)
  have hf1 : ∀ p ∈ inSpace (equator k), ContDiffAt ℝ 1 f p := fun p hp =>
    (hf p hp).of_le (by norm_num)
  have hu := integral_rotDeriv_eq_zero row col hrc (fun q => f q * g q) harea
    (fun p hp => (hf1 p hp).mul (hg p hp))
  have hcongr : equatorIntegral k (equatorRotationDeriv row col (fun q => f q * g q)) =
      equatorIntegral k (fun p => g p ^ 2 + f p * equatorRotationDeriv row col g p) := by
    apply eqI_congr
    intro p hp
    change fderiv ℝ (fun q => f q * g q) p _ = _
    rw [fderiv_fun_mul ((hf1 p hp).differentiableAt one_ne_zero)
      ((hg p hp).differentiableAt one_ne_zero)]
    change f p * fderiv ℝ g p _ + g p * fderiv ℝ f p _ = _
    rw [hg_def]
    unfold equatorRotationDeriv
    ring
  rw [hcongr, eqI_add] at hu
  · linarith
  · exact integrableOn_equator harea fun p hp =>
      ((rotDeriv_contDiffAt (m := 1) row col (hf p hp) (by norm_num)).continuousAt).pow 2
  · exact integrableOn_equator harea fun p hp =>
      (hf p hp).continuousAt.mul
        (rotDeriv_contDiffAt (m := 0) row col (hg p hp) (by norm_num)).continuousAt

end Cartan.Proof.EquatorRotationGreen

namespace Cartan.Proof

open Cartan.Round Cartan.Polar Cartan.Proof.EquatorRotationGreen

theorem cartan_equator_rotation_green_pairing :
    Cartan.Spec.cartan_equator_rotation_green_pairing := by
  intro k f op harea hf hop
  have hint := fun (g : Cartan.Vec (k + 6) → ℝ)
    (hg : ∀ p ∈ inSpace (equator k), ContinuousAt g p) => integrableOn_equator harea hg
  have hfc : ∀ p ∈ inSpace (equator k), ContinuousAt f p := fun p hp => (hf p hp).continuousAt
  have hL1 : ∀ (r c : Fin (k + 5)), ∀ p ∈ inSpace (equator k),
      ContDiffAt ℝ 1 (equatorRotationDeriv r c f) p := fun r c p hp =>
    rotDeriv_contDiffAt r c (hf p hp) (by norm_num)
  have hLc : ∀ (r c : Fin (k + 5)), ∀ p ∈ inSpace (equator k),
      ContinuousAt (equatorRotationDeriv r c f) p := fun r c p hp => (hL1 r c p hp).continuousAt
  have hLLc : ∀ (r c : Fin (k + 5)), ∀ p ∈ inSpace (equator k),
      ContinuousAt (equatorRotationDeriv r c (equatorRotationDeriv r c f)) p := fun r c p hp =>
    (rotDeriv_contDiffAt (m := 0) r c (hL1 r c p hp) (by norm_num)).continuousAt
  have hL : equatorIntegral k (equatorEnergyDensity k f) = equatorIntegral k
      (fun p => (∑ r : Fin (k + 5), ∑ c ∈ Finset.Ioi r, equatorRotationDeriv r c f p ^ 2) -
        ((k : ℝ) + 4) * f p ^ 2) := rfl
  have hR : equatorIntegral k (fun p => f p * op p) = equatorIntegral k
      (fun p => (∑ r : Fin (k + 5), ∑ c ∈ Finset.Ioi r,
        f p * equatorRotationDeriv r c (equatorRotationDeriv r c f) p) +
        ((k : ℝ) + 4) * f p ^ 2) := by
    apply eqI_congr
    intro p hp
    rw [hop p hp]
    simp only [equatorRotationLaplacian, mul_add, Finset.mul_sum]
    ring
  have hsum1 : ∀ r : Fin (k + 5), IntegrableOn (fun x : Cartan.Sphere (k + 5) =>
      ∑ c ∈ Finset.Ioi r, equatorRotationDeriv r c f x.val ^ 2) (equator k) μH[(k : ℝ) + 4] :=
    fun r => integrable_finsetSum _ fun c _ => hint _ fun p hp => (hLc r c p hp).pow 2
  have hsum2 : ∀ r : Fin (k + 5), IntegrableOn (fun x : Cartan.Sphere (k + 5) =>
      ∑ c ∈ Finset.Ioi r, f x.val * equatorRotationDeriv r c (equatorRotationDeriv r c f) x.val)
      (equator k) μH[(k : ℝ) + 4] :=
    fun r => integrable_finsetSum _ fun c _ => hint _ fun p hp => (hfc p hp).mul (hLLc r c p hp)
  have hsq : IntegrableOn (fun x : Cartan.Sphere (k + 5) => ((k : ℝ) + 4) * f x.val ^ 2)
      (equator k) μH[(k : ℝ) + 4] :=
    hint _ fun p hp => continuousAt_const.mul ((hfc p hp).pow 2)
  have hA : IntegrableOn (fun x : Cartan.Sphere (k + 5) => ∑ r : Fin (k + 5),
      ∑ c ∈ Finset.Ioi r, equatorRotationDeriv r c f x.val ^ 2) (equator k) μH[(k : ℝ) + 4] :=
    integrable_finsetSum _ fun r _ => hsum1 r
  have hB : IntegrableOn (fun x : Cartan.Sphere (k + 5) => ∑ r : Fin (k + 5),
      ∑ c ∈ Finset.Ioi r, f x.val * equatorRotationDeriv r c (equatorRotationDeriv r c f) x.val)
      (equator k) μH[(k : ℝ) + 4] :=
    integrable_finsetSum _ fun r _ => hsum2 r
  have e1 : equatorIntegral k (fun p => (∑ r : Fin (k + 5), ∑ c ∈ Finset.Ioi r,
      equatorRotationDeriv r c f p ^ 2) - ((k : ℝ) + 4) * f p ^ 2) =
      (∑ r : Fin (k + 5), equatorIntegral k (fun p => ∑ c ∈ Finset.Ioi r,
        equatorRotationDeriv r c f p ^ 2)) - ((k : ℝ) + 4) * equatorIntegral k (fun p => f p ^ 2) := by
    rw [eqI_sub (g := fun p => ∑ r : Fin (k + 5), ∑ c ∈ Finset.Ioi r,
        equatorRotationDeriv r c f p ^ 2) (h := fun p => ((k : ℝ) + 4) * f p ^ 2) hA hsq,
      eqI_sum (g := fun r p => ∑ c ∈ Finset.Ioi r, equatorRotationDeriv r c f p ^ 2) Finset.univ
        (fun r _ => hsum1 r),
      eqI_const_mul]
  have e2 : equatorIntegral k (fun p => (∑ r : Fin (k + 5), ∑ c ∈ Finset.Ioi r,
      f p * equatorRotationDeriv r c (equatorRotationDeriv r c f) p) + ((k : ℝ) + 4) * f p ^ 2) =
      (∑ r : Fin (k + 5), equatorIntegral k (fun p => ∑ c ∈ Finset.Ioi r,
        f p * equatorRotationDeriv r c (equatorRotationDeriv r c f) p)) +
        ((k : ℝ) + 4) * equatorIntegral k (fun p => f p ^ 2) := by
    rw [eqI_add (g := fun p => ∑ r : Fin (k + 5), ∑ c ∈ Finset.Ioi r,
        f p * equatorRotationDeriv r c (equatorRotationDeriv r c f) p)
        (h := fun p => ((k : ℝ) + 4) * f p ^ 2) hB hsq,
      eqI_sum (g := fun r p => ∑ c ∈ Finset.Ioi r,
        f p * equatorRotationDeriv r c (equatorRotationDeriv r c f) p) Finset.univ
        (fun r _ => hsum2 r),
      eqI_const_mul]
  have hpair : ∀ r : Fin (k + 5), equatorIntegral k (fun p => ∑ c ∈ Finset.Ioi r,
      equatorRotationDeriv r c f p ^ 2) = -equatorIntegral k (fun p => ∑ c ∈ Finset.Ioi r,
      f p * equatorRotationDeriv r c (equatorRotationDeriv r c f) p) := by
    intro r
    rw [eqI_sum (g := fun c p => equatorRotationDeriv r c f p ^ 2) _
        (fun c _ => hint _ fun p hp => (hLc r c p hp).pow 2),
      eqI_sum (g := fun c p => f p * equatorRotationDeriv r c (equatorRotationDeriv r c f) p) _
        (fun c _ => hint _ fun p hp => (hfc p hp).mul (hLLc r c p hp)),
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun c hc =>
      pair_identity r c (ne_of_lt (Finset.mem_Ioi.mp hc)) f harea hf
  rw [hL, hR, e1, e2, Finset.sum_congr rfl fun r _ => hpair r, Finset.sum_neg_distrib]
  ring

end Cartan.Proof
