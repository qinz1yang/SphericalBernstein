import Cartan.Spec.cartan_equator_normal_extension_slope_sq
import Cartan.Proof.cartan_equator_jacobi_rotation_trace
import Cartan.Lib.EquatorLatitudeCoordinates

noncomputable section

open Set Filter Topology
open scoped InnerProductSpace

namespace Cartan.Proof.EquatorNormalExtensionSlopeSq

open Cartan.Round

variable {k : ℕ}

theorem direction_smul_pos {size : ℕ} {c : ℝ} (hc : 0 < c) (v : Cartan.Vec size) :
    Cartan.direction (c • v) = Cartan.direction v := by
  simp only [Cartan.direction, norm_smul, Real.norm_eq_abs, abs_of_pos hc, mul_inv, smul_smul]
  congr 1
  rw [mul_right_comm, inv_mul_cancel₀ hc.ne', one_mul]

theorem vertical_const (speed : Cartan.Vec (k + 6) → ℝ) (p : Cartan.Vec (k + 6))
    (hl : p (Fin.last (k + 5)) = 0) (t : ℝ) :
    Cartan.EquatorChamber.normalExtension k speed (p + t • axis (Fin.last (k + 5))) =
      Cartan.EquatorChamber.normalExtension k speed p := by
  simp only [Cartan.EquatorChamber.normalExtension]
  have h : p + t • axis (Fin.last (k + 5)) -
      (p + t • axis (Fin.last (k + 5))) (Fin.last (k + 5)) • axis (Fin.last (k + 5)) =
      p - p (Fin.last (k + 5)) • axis (Fin.last (k + 5)) := by
    simp [axis, hl]
  rw [h]

theorem radial_const (speed : Cartan.Vec (k + 6) → ℝ) (p : Cartan.Vec (k + 6)) {c : ℝ}
    (hc : 0 < c) :
    Cartan.EquatorChamber.normalExtension k speed (c • p) =
      Cartan.EquatorChamber.normalExtension k speed p := by
  simp only [Cartan.EquatorChamber.normalExtension]
  have h : c • p - (c • p) (Fin.last (k + 5)) • axis (Fin.last (k + 5)) =
      c • (p - p (Fin.last (k + 5)) • axis (Fin.last (k + 5))) := by
    rw [smul_sub, smul_smul, PiLp.smul_apply, smul_eq_mul]
  rw [h, direction_smul_pos hc]

theorem fderiv_vertical (speed : Cartan.Vec (k + 6) → ℝ) (p : Cartan.Vec (k + 6))
    (hl : p (Fin.last (k + 5)) = 0)
    (hd : DifferentiableAt ℝ (Cartan.EquatorChamber.normalExtension k speed) p) :
    fderiv ℝ (Cartan.EquatorChamber.normalExtension k speed) p (axis (Fin.last (k + 5))) = 0 := by
  set f := Cartan.EquatorChamber.normalExtension k speed with hf
  set e : Cartan.Vec (k + 6) := axis (Fin.last (k + 5)) with he
  have hline : HasDerivAt (fun t : ℝ => p + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add p
  have h1 : HasDerivAt (fun t : ℝ => f (p + t • e)) (fderiv ℝ f p e) 0 :=
    hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  have h2 : HasDerivAt (fun t : ℝ => f (p + t • e)) 0 0 := by
    have : (fun t : ℝ => f (p + t • e)) = fun _ => f p := funext fun t => by
      rw [hf, he]; exact vertical_const speed p hl t
    rw [this]; exact hasDerivAt_const _ _
  exact h1.unique h2

theorem fderiv_radial (speed : Cartan.Vec (k + 6) → ℝ) (p : Cartan.Vec (k + 6))
    (hd : DifferentiableAt ℝ (Cartan.EquatorChamber.normalExtension k speed) p) :
    fderiv ℝ (Cartan.EquatorChamber.normalExtension k speed) p p = 0 := by
  set f := Cartan.EquatorChamber.normalExtension k speed with hf
  have hline : HasDerivAt (fun t : ℝ => p + t • p) p 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const p).const_add p
  have h1 : HasDerivAt (fun t : ℝ => f (p + t • p)) (fderiv ℝ f p p) 0 :=
    hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  have h2 : HasDerivAt (fun t : ℝ => f (p + t • p)) 0 0 := by
    refine (hasDerivAt_const (0 : ℝ) (f p)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 by norm_num)]
      with t ht
    have hpos : 0 < 1 + t := by linarith [ht.1]
    have : p + t • p = (1 + t) • p := by rw [add_smul, one_smul]
    rw [this, hf]
    exact radial_const speed p hpos
  exact h1.unique h2

open Cartan.Proof.EquatorJacobiRotationTrace in
theorem slope_sq : Cartan.Spec.cartan_equator_normal_extension_slope_sq := by
  intro k speed point hp field hd
  obtain ⟨hn, hs⟩ := Cartan.Polar.Latitude.mem_base.mp hp
  have hl : point (Fin.last (k + 5)) = 0 := hs
  set L := fderiv ℝ field point with hL
  set a := (InnerProductSpace.toDual ℝ (Cartan.Vec (k + 6))).symm L with ha
  have hLa : ∀ v, L v = ⟪a, v⟫_ℝ := fun v => InnerProductSpace.toDual_symm_apply.symm
  have hap : ⟪a, point⟫_ℝ = 0 := by
    rw [← hLa]; exact fderiv_radial speed point hd
  have hae : ⟪a, axis (Fin.last (k + 5))⟫_ℝ = 0 := by
    rw [← hLa]; exact fderiv_vertical speed point hl hd
  have hpp : ⟪point, point⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hn]; norm_num
  have hproj : FrameTangentProjection.project point (axis (Fin.last (k + 5))) a = a := by
    simp only [FrameTangentProjection.project]
    rw [hap, hae, zero_smul, zero_smul, sub_zero, sub_zero]
  have hnorm : ‖L‖ = ‖a‖ := ((InnerProductSpace.toDual ℝ (Cartan.Vec (k + 6))).symm.norm_map L).symm
  calc Cartan.Polar.equatorSlopeSq k field point
      = ∑ r : Fin (k + 5), ∑ c ∈ Finset.Ioi r,
          ⟪rot r c point, a⟫_ℝ * ⟪rot r c point, a⟫_ℝ := by
        simp only [Cartan.Polar.equatorSlopeSq, Cartan.Polar.equatorRotationDeriv]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
        rw [sq, hLa, real_inner_comm a (rot r c point)]
        rfl
    _ = ⟪∑ r : Fin (k + 5), ∑ c ∈ Finset.Ioi r, ⟪rot r c point, a⟫_ℝ • rot r c point, a⟫_ℝ := by
        simp only [sum_inner, real_inner_smul_left]
    _ = ⟪a, a⟫_ℝ := by rw [rot_frame point a hpp hl, hproj]
    _ = ‖L‖ ^ 2 := by rw [real_inner_self_eq_norm_sq, hnorm]

end Cartan.Proof.EquatorNormalExtensionSlopeSq

namespace Cartan.Proof

theorem cartan_equator_normal_extension_slope_sq : Cartan.Spec.cartan_equator_normal_extension_slope_sq :=
  Cartan.Proof.EquatorNormalExtensionSlopeSq.slope_sq

end Cartan.Proof
