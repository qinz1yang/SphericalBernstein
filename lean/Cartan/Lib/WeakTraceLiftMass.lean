import Cartan.Lib.ForcedDivergenceLift
import Cartan.Lib.ClassicalDivergenceMoser

noncomputable section

open MeasureTheory Metric Set Cartan.DivergenceJets Cartan.DivergenceJets.Lift
open scoped ENNReal ContDiff

namespace Cartan.WeakTraceLiftMass

variable {dim : ℕ}

def splitCoordinates : Space (dim + 1) ≃ᵐ ℝ × Space dim :=
  ((MeasurableEquiv.toLp 2 _).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (dim + 1) => ℝ) 0)).trans
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 _))

theorem split_apply (point : Space (dim + 1)) : splitCoordinates point = (point 0, tail point) := by
  apply Prod.ext
  · rfl
  · ext index
    change point ((0 : Fin (dim + 1)).succAbove index) = point index.succ
    simp

theorem split_preserves : MeasurePreserving (splitCoordinates (dim := dim)) volume volume :=
  ((PiLp.volume_preserving_ofLp (Fin (dim + 1))).trans
    (volume_preserving_piFinSuccAbove (fun _ : Fin (dim + 1) => ℝ) 0)).trans
      ((MeasurePreserving.id (μ := (volume : Measure ℝ))).prod
        (PiLp.volume_preserving_toLp (Fin dim)))

theorem tail_mem {center : Space dim} {radius : ℝ} {point : Space (dim + 1)}
    (member : point ∈ ball (insert center) radius) : tail point ∈ ball center radius := by
  have smaller := tail_norm_le (point - insert center)
  simpa only [mem_ball, dist_eq_norm, map_sub, tail_insert] using smaller.trans_lt member

theorem vertical_lt {center : Space dim} {radius : ℝ} {point : Space (dim + 1)}
    (member : point ∈ ball (insert center) radius) : |point 0| < radius := by
  have small := (head_abs_le (point - insert center)).trans_lt member
  simpa using small

theorem tail_integral_le (center : Space dim) (radius : ℝ) (integrand : Space dim → ℝ)
    (int : IntegrableOn integrand (ball center radius)) (nonneg : ∀ point, 0 ≤ integrand point) :
    (∫ point in ball (insert center) radius, integrand (tail point)) ≤
      volume.real (ball (0 : ℝ) radius) * ∫ point in ball center radius, integrand point := by
  let slab := ball (0 : ℝ) radius ×ˢ ball center radius
  let split := splitCoordinates (dim := dim)
  have inside : ball (insert center) radius ⊆ split ⁻¹' slab := by
    intro point member
    change splitCoordinates point ∈ slab
    rw [split_apply]
    exact ⟨by simpa [mem_ball, Real.dist_eq] using vertical_lt member, tail_mem member⟩
  have finite : IsFiniteMeasure (volume.restrict (ball (0 : ℝ) radius)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have prodInt : IntegrableOn (fun pair : ℝ × Space dim => integrand pair.2) slab := by
    change Integrable _ ((volume.prod volume).restrict _)
    rw [← Measure.prod_restrict]
    exact int.comp_snd _
  have pullInt := (split_preserves.integrableOn_comp_preimage split.measurableEmbedding).2 prodInt
  have same (point : Space (dim + 1)) : (split point).2 = tail point := congrArg Prod.snd (split_apply point)
  calc
    _ = ∫ point in ball (Lift.insert center) radius, integrand (split point).2 := by simp_rw [same]
    _ ≤ ∫ point in split ⁻¹' slab, integrand (split point).2 :=
      setIntegral_mono_set pullInt (ae_of_all _ fun point => nonneg _) (ae_of_all _ inside)
    _ = ∫ pair in slab, integrand pair.2 := split_preserves.setIntegral_preimage_emb
      split.measurableEmbedding (fun pair => integrand pair.2) slab
    _ = _ := by
      rw [show (volume : Measure (ℝ × Space dim)) = volume.prod volume from rfl,
        setIntegral_prod _ prodInt]
      simp only [setIntegral_const, smul_eq_mul]

theorem square_integral_of_mass {center : Space dim} {radius mass : ℝ} {value : Space dim → ℝ}
    (massBound : eLpNorm value 2 (volume.restrict (ball center radius)) ≤ ENNReal.ofReal mass) :
    IntegrableOn (fun point => value point ^ 2) (ball center radius) ∧
      (∫ point in ball center radius, value point ^ 2) ≤ |mass| ^ 2 := by
  have mem : MemLp value 2 (volume.restrict (ball center radius)) :=
    massBound.trans_lt ENNReal.ofReal_lt_top
  have int := mem.integrable_sq
  refine ⟨int, ?_⟩
  rw [mem.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)] at massBound
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at massBound
  have realBound := ENNReal.toReal_mono ENNReal.ofReal_ne_top massBound
  simp only [ENNReal.toReal_ofReal'] at realBound
  have nonneg : 0 ≤ ∫ point in ball center radius, value point ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have root : Real.sqrt (∫ point in ball center radius, value point ^ 2) ≤ |mass| := by
    rw [Real.sqrt_eq_rpow, one_div]
    simpa [max_eq_left (Real.rpow_nonneg nonneg (2 : ℝ)⁻¹)] using realBound.trans
      (show max mass 0 ≤ |mass| from max_le (le_abs_self _) (abs_nonneg _))
  simpa [Real.sq_sqrt nonneg] using pow_le_pow_left₀ (Real.sqrt_nonneg _) root 2

end Cartan.WeakTraceLiftMass
