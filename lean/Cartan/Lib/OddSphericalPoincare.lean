import Cartan.Lib.AveragedGreatCircleEnergy

noncomputable section

open Set MeasureTheory Filter Metric
open scoped InnerProductSpace Topology

namespace Cartan.SphericalAverage

set_option maxHeartbeats 1000000

def energy {n : ℕ} (field : Vec (n + 1) → ℝ) (point : Vec (n + 1)) : ℝ :=
  ‖fderiv ℝ field point‖ ^ 2 - (fderiv ℝ field point point) ^ 2 - n * field point ^ 2

theorem continuousAt_energy {n : ℕ} {field : Vec (n + 1) → ℝ} {point : Vec (n + 1)}
    (smooth : ContDiffAt ℝ 1 field point) : ContinuousAt (energy field) point := by
  have hd := smooth.continuousAt_fderiv (by simp)
  exact ((hd.norm.pow 2).sub ((hd.clm_apply continuousAt_id).pow 2)).sub
    (continuousAt_const.mul (smooth.continuousAt.pow 2))

theorem average_energy_nonneg {n : ℕ} (field : Vec (n + 1) → ℝ)
    (smooth : ∀ point, ‖point‖ = 1 → ContDiffAt ℝ 1 field point)
    (odd : ∀ point, ‖point‖ = 1 → field (-point) = -field point) :
    0 ≤ ∫ rot, energy field (move rot (EuclideanSpace.single (Fin.last n) 1)) ∂haar (n + 1) := by
  let basis := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  let pole := basis (Fin.last n)
  let value := fun (rot : Group (n + 1)) (j : Fin n) => frameDensity field (move rot pole) (move rot (basis j.castSucc))
  have each (j : Fin n) : 0 ≤ ∫ rot, value rot j ∂haar (n + 1) := by
    apply rotation_pair_energy field smooth odd (basis.norm_eq_one _) (basis.norm_eq_one _)
    rw [basis.inner_eq_ite]
    simp [(Fin.castSucc_ne_last j).symm]
  have cv (u : Vec (n + 1)) : Continuous fun rot : Group (n + 1) => move rot u :=
    (continuous_move _).comp (continuous_id.prodMk continuous_const)
  have integrable (j : Fin n) : Integrable (fun rot => value rot j) (haar (n + 1)) := by
    let : IsFiniteMeasureOnCompacts (haar (n+1)) := isFiniteMeasure_iff_isFiniteMeasureOnCompacts_of_compactSpace.mp (haarFinite _)
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    apply continuous_iff_continuousAt.mpr
    intro rot
    have hs := smooth (move rot pole) ((norm_move rot _).trans (basis.norm_eq_one _))
    let pos := fun rot : Group (n + 1) => move rot pole
    have cd := (hs.continuousAt_fderiv (by simp)).comp (x := rot) (f := pos) (cv _).continuousAt
    have cf := hs.continuousAt.comp (x := rot) (f := pos) (cv _).continuousAt
    exact ((cd.clm_apply (cv _).continuousAt).pow 2).sub (cf.pow 2)
  have total (rot : Group (n + 1)) : ∑ j, value rot j = energy field (move rot pole) := by
    let frame := basis.map (Unitary.linearIsometryEquiv rot)
    let op := fderiv ℝ field (move rot pole)
    let grad := (InnerProductSpace.toDual ℝ (Vec (n+1))).symm op
    have parseval := frame.sum_sq_inner_left grad
    have ev (i : Fin (n + 1)) : ⟪grad, frame i⟫_ℝ = op (move rot (basis i)) := by
      change (InnerProductSpace.toDual ℝ (Vec (n+1)) grad) (move rot (basis i)) = _
      rw [show InnerProductSpace.toDual ℝ (Vec (n+1)) grad = op from LinearIsometryEquiv.apply_symm_apply _ _]
    simp_rw [ev] at parseval
    rw [Fin.sum_univ_castSucc, show ‖grad‖ = ‖op‖ from (InnerProductSpace.toDual ℝ _).symm.norm_map _] at parseval
    change (∑ j : Fin n, ((op (move rot (basis j.castSucc))) ^ 2 - field (move rot pole) ^ 2)) =
      ‖op‖ ^ 2 - op (move rot (basis (Fin.last n))) ^ 2 - _
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  have hpole : EuclideanSpace.single (Fin.last n) (1 : ℝ) = pole := by simp [pole, basis, EuclideanSpace.basisFun_apply]
  rw [hpole]
  simp_rw [← total]
  rw [integral_finsetSum _ (fun j _ => integrable j)]
  exact Finset.sum_nonneg (fun j _ => each j)

private def moveSphere {n : ℕ} (rot : Group (n+1)) : Sphere n ≃ᵢ Sphere n where
  toFun p := ⟨move rot p, mem_sphere_zero_iff_norm.mpr ((norm_move rot _).trans (mem_sphere_zero_iff_norm.mp p.property))⟩
  invFun p := ⟨move rot⁻¹ p, mem_sphere_zero_iff_norm.mpr ((norm_move rot⁻¹ _).trans (mem_sphere_zero_iff_norm.mp p.property))⟩
  left_inv p := Subtype.ext (by change move rot⁻¹ (move rot p.val) = _; rw [← move_mul, inv_mul_cancel]; rfl)
  right_inv p := Subtype.ext (by change move rot (move rot⁻¹ p.val) = _; rw [← move_mul, mul_inv_cancel]; rfl)
  isometry_toFun := fun x y => (Unitary.linearIsometryEquiv rot).isometry x.val y.val

theorem odd_sphere_energy_nonneg {n : ℕ} (field : Vec (n+1) → ℝ)
    (smooth : ∀ point, ‖point‖ = 1 → ContDiffAt ℝ 1 field point) (odd : ∀ point, ‖point‖ = 1 → field (-point) = -field point)
    (finite : (μH[(n : ℝ)] : Measure (Sphere n)) univ < ⊤) :
    0 ≤ ∫ p : Sphere n, energy field p.val ∂μH[(n : ℝ)] := by
  let measure : Measure (Sphere n) := μH[(n : ℝ)]
  let : IsFiniteMeasure measure := ⟨finite⟩
  let : SigmaFinite (haar (n+1)) := IsFiniteMeasure.toSigmaFinite _
  let : IsFiniteMeasure ((haar (n+1)).prod measure) := inferInstance
  let : IsFiniteMeasureOnCompacts ((haar (n+1)).prod measure) :=
    isFiniteMeasure_iff_isFiniteMeasureOnCompacts_of_compactSpace.mp inferInstance
  let u := energy field
  let integrand := fun arg : Group (n+1) × Sphere n => u (move arg.1 arg.2.val)
  have cs : Continuous integrand := by
    have c : Continuous (fun arg : Group (n+1) × Sphere n => move arg.1 arg.2.val) :=
      (continuous_move _).comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
    apply continuous_iff_continuousAt.mpr
    intro arg
    have hs := smooth _ ((norm_move arg.1 _).trans (mem_sphere_zero_iff_norm.mp arg.2.property))
    exact (continuousAt_energy hs).comp (x := arg) (f := fun p : Group (n+1) × Sphere n => move p.1 p.2.val) c.continuousAt
  have cut : Integrable integrand ((haar (n+1)).prod measure) := cs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have normal (p : Sphere n) : 0 ≤ ∫ rot, integrand (rot, p) ∂haar (n+1) := by
    apply (average_energy_nonneg field smooth odd).trans_eq
    exact average_independent u (first := EuclideanSpace.single (Fin.last n) 1) (second := p.val)
      (by simp [mem_sphere_zero_iff_norm.mp p.property])
  have invariance (rot : Group (n+1)) : (∫ p, integrand (rot, p) ∂measure) = ∫ p : Sphere n, u p.val ∂measure := by
    let iso := moveSphere rot
    have eq := iso.measurePreserving_hausdorffMeasure (n : ℝ)
    exact eq.integral_comp iso.toHomeomorph.measurableEmbedding (fun p => u p.val)
  have nonnegative : 0 ≤ ∫ p, (∫ rot, integrand (rot, p) ∂haar (n+1)) ∂measure := integral_nonneg normal
  rw [integral_integral_swap (f := fun (p : Sphere n) (rot : Group (n+1)) => integrand (rot, p)) cut.swap] at nonnegative
  simp only [invariance, integral_const, smul_eq_mul] at nonnegative
  exact nonneg_of_mul_nonneg_right nonnegative (haar_mass_pos _)

end Cartan.SphericalAverage
