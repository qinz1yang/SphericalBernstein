import Cartan.Lib.RoundMeanVector
import Cartan.Lib.RoundExtension
import Cartan.Lib.RoundPerturbation

/-!
Setup for the normal variation of a closed round hypersurface: the chosen patches, the
graph area, the ambient deformation built from smooth extensions of the speed and the unit
normal, and time rescaling of derivatives.
-/

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff InnerProductSpace ENNReal NNReal
open Cartan.EuclidVar.Analysis.GeometricMeasure.Submanifold
open Cartan.EuclidVar.Analysis.GeometricMeasure.FirstVariation

namespace Cartan.RoundVar

open Cartan.Round

theorem patchAt_spec {n amb : ℕ} {S : Set (Space amb)} (hreg : Regular n S) {y : Space amb}
    (hy : y ∈ S) : (patchAt n S y).At S y := by
  unfold patchAt
  rw [dif_pos (hreg y hy)]
  exact (hreg y hy).choose_spec

theorem norm_normalPoint {N : ℕ} {p v : Space N} (hp : ‖p‖ = 1) (hv : ‖v‖ = 1)
    (hpv : ⟪p, v⟫_ℝ = 0) (t : ℝ) : ‖normalPoint p v t‖ = 1 := by
  have h : ‖normalPoint p v t‖ ^ 2 = 1 := by
    unfold normalPoint
    rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right, hpv, hp, hv]
    simp only [Real.norm_eq_abs, mul_one, mul_zero, add_zero, RCLike.conj_to_real]
    rw [sq_abs, sq_abs]
    linarith [Real.sin_sq_add_cos_sq t]
  rw [← Real.sqrt_sq (norm_nonneg _), h, Real.sqrt_one]

/-- Unit normal facts at points of the surface. -/
theorem unitNormal_at {n : ℕ} {S : Set (Space (n + 2))} (hreg : Regular n S)
    {ν : Space (n + 2) → Space (n + 2)} (hν : UnitNormal n S ν) {y : Space (n + 2)} (hy : y ∈ S) :
    ‖ν y‖ = 1 ∧ ⟪y, ν y⟫_ℝ = 0 := by
  have h := hν.2 y _ (patchAt_spec hreg hy)
  have hpt := (patchAt_spec hreg hy).1
  refine ⟨h.1, ?_⟩
  have := h.2.1
  rw [hpt] at this
  exact this

theorem graph_image_subset {k : ℕ} {surface : Set (Cartan.Sphere (k + 5))}
    (hsurf : ClosedSurface (k + 4) surface) {ν : Space (k + 6) → Space (k + 6)}
    (hν : UnitNormal (k + 4) (inSpace surface) ν) (height : Space (k + 6) → ℝ) :
    (fun p => normalPoint p (ν p) (height p)) '' inSpace surface ⊆
      range (Subtype.val : Cartan.Sphere (k + 5) → Space (k + 6)) := by
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨h1, h2⟩ := unitNormal_at hsurf.2.2 hν hp
  refine ⟨⟨normalPoint p (ν p) (height p), ?_⟩, rfl⟩
  rw [mem_sphere_zero_iff_norm]
  exact norm_normalPoint (norm_of_mem_inSpace hp) h1 h2 _

theorem cast_dim (k : ℕ) : ((k + 4 : ℕ) : ℝ) = (k : ℝ) + 4 := by push_cast; ring

theorem area_graph {k : ℕ} {surface : Set (Cartan.Sphere (k + 5))}
    (hsurf : ClosedSurface (k + 4) surface) {ν : Space (k + 6) → Space (k + 6)}
    (hν : UnitNormal (k + 4) (inSpace surface) ν) (height : Space (k + 6) → ℝ) :
    Cartan.area (graph surface ν height) =
      (μH[((k + 4 : ℕ) : ℝ)] : Measure (Space (k + 6)))
        ((fun p => normalPoint p (ν p) (height p)) '' inSpace surface) := by
  unfold Cartan.area graph
  rw [muH_sphere_image (k + 5) _ (by positivity), Subtype.image_preimage_coe, cast_dim]
  congr 1
  exact inter_eq_right.2 (fun x hx => by
    obtain ⟨q, rfl⟩ := graph_image_subset hsurf hν height hx
    exact q.property)

theorem normalArea_eq {k : ℕ} {surface : Set (Cartan.Sphere (k + 5))}
    (hsurf : ClosedSurface (k + 4) surface) {ν : Space (k + 6) → Space (k + 6)}
    (hν : UnitNormal (k + 4) (inSpace surface) ν) (speed : Space (k + 6) → ℝ) (s : ℝ) :
    normalArea surface ν speed s =
      ((μH[((k + 4 : ℕ) : ℝ)] : Measure (Space (k + 6)))
        ((fun p => normalPoint p (ν p) (s * speed p)) '' inSpace surface)).toReal := by
  unfold normalArea
  rw [area_graph hsurf hν]

/-- Time rescaling of a first derivative. -/
theorem hasDerivAt_of_scaled {G : ℝ → ℝ} {c ε D : ℝ} (hc : c ≠ 0) (hε : ε ≠ 0)
    (h : HasDerivAt (fun t => c * G (ε * t)) D 0) : HasDerivAt G (D / (c * ε)) 0 := by
  have h2 : HasDerivAt (fun s : ℝ => s / ε) (1 / ε) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).div_const ε
  have h3 : HasDerivAt ((fun t => c * G (ε * t)) ∘ fun s : ℝ => s / ε) (D * (1 / ε)) 0 := by
    have h' : HasDerivAt (fun t => c * G (ε * t)) D ((fun s : ℝ => s / ε) 0) := by simpa using h
    exact h'.comp 0 h2
  have h4 : ((fun t => c * G (ε * t)) ∘ fun s : ℝ => s / ε) = fun s => c * G s := by
    funext s
    simp only [Function.comp_apply]
    rw [mul_div_cancel₀ s hε]
  rw [h4] at h3
  have h5 := h3.const_mul c⁻¹
  simp only [← mul_assoc, inv_mul_cancel₀ hc, one_mul] at h5
  convert h5 using 1
  field_simp

theorem deriv_scaled (G : ℝ → ℝ) (c ε t : ℝ) :
    deriv (fun t => c * G (ε * t)) t = c * ε * deriv G (ε * t) := by
  have h : deriv (fun t => G (ε * t)) t = ε * deriv G (ε * t) := by
    rw [deriv_comp_mul_left, smul_eq_mul]
  simp only [deriv_const_mul_field', h]
  ring

/-- The normal deformation built from ambient extensions. -/
def normalPerturbation {N : ℕ} (ũ : Space N → ℝ) (Ñ : Space N → Space N) (s : ℝ) (y : Space N) :
    Space N :=
  normalPoint y (Ñ y) (s * ũ y) - y

theorem normalPerturbation_contDiff {N : ℕ} {ũ : Space N → ℝ} {Ñ : Space N → Space N} {m : ℕ}
    (hũ : ContDiff ℝ m ũ) (hÑ : ContDiff ℝ m Ñ) :
    ContDiff ℝ m (fun q : ℝ × Space N => normalPerturbation ũ Ñ q.1 q.2) := by
  unfold normalPerturbation normalPoint
  have ha : ContDiff ℝ m (fun q : ℝ × Space N => q.1 * ũ q.2) :=
    contDiff_fst.mul (hũ.comp contDiff_snd)
  exact (((Real.contDiff_cos.comp ha).smul contDiff_snd).add
    ((Real.contDiff_sin.comp ha).smul (hÑ.comp contDiff_snd))).sub contDiff_snd

theorem normalPerturbation_zero {N : ℕ} (ũ : Space N → ℝ) (Ñ : Space N → Space N) (y : Space N) :
    normalPerturbation ũ Ñ 0 y = 0 := by
  simp [normalPerturbation, normalPoint]

theorem normalPerturbation_of_eq_zero {N : ℕ} {ũ : Space N → ℝ} (Ñ : Space N → Space N) (s : ℝ)
    {y : Space N} (hy : ũ y = 0) : normalPerturbation ũ Ñ s y = 0 := by
  simp [normalPerturbation, normalPoint, hy]

theorem hasDerivAt_normalPerturbation {N : ℕ} (ũ : Space N → ℝ) (Ñ : Space N → Space N) (ε : ℝ)
    (y : Space N) (t : ℝ) :
    HasDerivAt (fun t => y + normalPerturbation ũ Ñ (ε * t) y)
      ((ε * ũ y) • (-(Real.sin (ε * t * ũ y)) • y + Real.cos (ε * t * ũ y) • Ñ y)) t := by
  unfold normalPerturbation normalPoint
  have ha : HasDerivAt (fun t => ε * t * ũ y) (ε * ũ y) t := by
    simpa using ((hasDerivAt_id t).const_mul ε).mul_const (ũ y)
  have hc := (Real.hasDerivAt_cos (ε * t * ũ y)).comp t ha
  have hs := (Real.hasDerivAt_sin (ε * t * ũ y)).comp t ha
  have h := (((hc.smul_const y).add (hs.smul_const (Ñ y))).sub_const y).const_add y
  refine h.congr_deriv ?_
  rw [smul_add, smul_smul, smul_smul]
  congr 1 <;> congr 1 <;> ring

theorem initialVelocity_normal {N : ℕ} (ũ : Space N → ℝ) (Ñ : Space N → Space N) (ε : ℝ) :
    initialVelocity (fun t y => y + normalPerturbation ũ Ñ (ε * t) y) =
      fun y => (ε * ũ y) • Ñ y := by
  funext y
  unfold initialVelocity
  rw [(hasDerivAt_normalPerturbation ũ Ñ ε y 0).deriv]
  simp

end Cartan.RoundVar
