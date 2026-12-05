import Cartan.Lib.PhysicalTrialRadialSmoothing

noncomputable section

open Filter Set Real MeasureTheory
open scoped Topology ContDiff

namespace Cartan.PhysicalTrialRadialProfiles

open PhysicalTrialRadialSmoothing ChamberTrialCutoff

def profile (scale : ℝ) (row : Fin 17 → ℝ) (beta : ℝ) :=
  ∑ slot : Fin 17, row slot * hat (coordinate scale beta - slot.val)

def approx (scale : ℝ) (row : Fin 17 → ℝ) (index : ℕ) (beta : ℝ) :=
  ∑ slot : Fin 17, row slot * smoothHat index (coordinate scale beta - slot.val)

theorem approx_smooth {scale : ℝ} (hs : 0 < scale) (row : Fin 17 → ℝ) (index : ℕ) :
    ContDiff ℝ ∞ (approx scale row index) := by
  apply ContDiff.sum
  intro slot _
  exact contDiff_const.mul ((smoothHat_smooth index).comp ((coordinate_smooth hs).sub contDiff_const))

theorem approx_bound {scale : ℝ} (hs : 0 < scale) (row : Fin 17 → ℝ) : ∃ bound : ℝ, 0 ≤ bound ∧
    ∀ index beta, beta ∈ Icc 0 (π / 2) →
      |approx scale row index beta| ≤ bound ∧ |deriv (approx scale row index) beta| ≤ bound := by
  obtain ⟨db, hd, hdiff⟩ := exists_transition_bound
  have hc := coordinate_smooth hs
  obtain ⟨place, _, hpeak⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := π / 2)).exists_isMaxOn
    (nonempty_Icc.mpr (by positivity)) ((hc.continuous_deriv (by decide)).abs.continuousOn)
  let speed := |deriv (coordinate scale) place|
  let bound := max (66 : ℝ) (4 * (1 + db) * speed)
  refine ⟨∑ slot : Fin 17, |row slot| * bound, Finset.sum_nonneg (fun slot _ =>
    mul_nonneg (abs_nonneg _) ((by norm_num : (0 : ℝ) ≤ 66).trans (le_max_left _ _))), ?_⟩
  intro index beta hbeta
  have hslope : |deriv (coordinate scale) beta| ≤ speed := hpeak hbeta
  let pos := fun slot : Fin 17 => coordinate scale beta - slot.val
  have hb (slot : Fin 17) := smoothHat_bounds hd hdiff index (value := pos slot) (by
    obtain ⟨hlo, hhi⟩ := coordinate_mem hs beta
    have hn : (slot.val : ℝ) ≤ 16 := by exact_mod_cast (show slot.val ≤ 16 by omega)
    have hz := Nat.cast_nonneg (α := ℝ) slot.val
    dsimp [pos]; exact abs_le.mpr ⟨by linarith, by linarith⟩)
  constructor
  · apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro slot _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((hb slot).1.trans (le_max_left _ _)) (abs_nonneg _)
  · have hder := fun (slot : Fin 17) => (((smoothHat_smooth index).differentiable (by decide)
        (pos slot)).hasDerivAt.comp beta (((hc.differentiable (by decide) beta).hasDerivAt).sub_const (slot.val : ℝ))).const_mul (row slot)
    have heq : deriv (approx scale row index) beta = ∑ slot : Fin 17, row slot *
        (deriv (smoothHat index) (pos slot) * deriv (coordinate scale) beta) :=
      (HasDerivAt.fun_sum (fun slot _ => hder slot)).deriv
    rw [heq]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro slot _
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul (hb slot).2 hslope (abs_nonneg _) (by positivity)).trans
      (le_max_right _ _)) (abs_nonneg _)

theorem ae_coordinate_ne {scale : ℝ} (hs : 0 < scale) (value : ℝ) :
    ∀ᵐ beta ∂volume.restrict (Ioo 0 (π / 2)), coordinate scale beta ≠ value := by
  let interval := Ioo 0 (π / 2)
  have hsmall : {beta | beta ∈ interval ∧ coordinate scale beta = value}.Subsingleton :=
    fun first hf second hg => (coordinate_strictMono hs).injOn hf.1 hg.1 (hf.2.trans hg.2.symm)
  have he : ∀ᵐ beta ∂volume, ¬ (beta ∈ interval ∧ coordinate scale beta = value) := by
    rw [ae_iff]; simpa only [not_not] using hsmall.measure_zero volume
  filter_upwards [ae_restrict_of_ae he, ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0 : ℝ)) (b := π / 2))]
    with beta hbad hin
  exact fun h => hbad ⟨hin, h⟩

theorem approx_eventually {scale : ℝ} (hs : 0 < scale) (row : Fin 17 → ℝ) :
    ∀ᵐ beta ∂volume.restrict (Ioo 0 (π / 2)),
      ∀ᶠ index : ℕ in atTop, approx scale row index =ᶠ[𝓝 beta] profile scale row := by
  have hslots (slot : Fin 17) : ∀ᵐ beta ∂volume.restrict (Ioo 0 (π / 2)),
      ∀ᶠ index : ℕ in atTop, (fun arg => smoothHat index (coordinate scale arg - slot.val)) =ᶠ[𝓝 beta]
        fun arg => hat (coordinate scale arg - slot.val) := by
    filter_upwards [ae_coordinate_ne hs ((slot.val : ℝ) - 1), ae_coordinate_ne hs slot.val,
      ae_coordinate_ne hs ((slot.val : ℝ) + 1)] with beta hm hz hp
    have hhat := smoothHat_eventually (value := coordinate scale beta - slot.val) (by intro he; apply hm; linarith)
      (sub_ne_zero.mpr hz) (by intro he; apply hp; linarith)
    have hcont : ContinuousAt (fun arg => coordinate scale arg - slot.val) beta :=
      (coordinate_smooth hs).continuous.continuousAt.sub continuousAt_const
    exact hhat.mono fun index he => hcont.eventually he
  filter_upwards [eventually_all.mpr hslots] with beta hbeta
  filter_upwards [eventually_all.mpr hbeta] with index hindex
  filter_upwards [eventually_all.mpr hindex] with arg harg
  exact Finset.sum_congr rfl fun slot _ => congrArg (row slot * ·) (harg slot)

end Cartan.PhysicalTrialRadialProfiles
