import Cartan.Lib.InteriorSobolev.Elliptic.Euclidean.Regularity.HigherOrder
import Cartan.Lib.InteriorSobolev.Elliptic.Euclidean.EigenRegularity
import Cartan.Lib.InteriorSobolev.Sobolev.Euclidean.Multiplication.Local
import Cartan.Defs

noncomputable section

open Set MeasureTheory Filter
open scoped ContDiff Topology ENNReal

namespace Cartan.WeakTraceInteriorBootstrap

open TraceRegularity.Analysis TraceRegularity.Analysis.Sobolev.Euclidean
open TraceRegularity.Analysis.Sobolev.NirenbergEuclidean DeGiorgi

variable {dim : ℕ} [NeZero dim] {domain : Set (Vec dim)}

theorem smooth_memWkp_on_precompact {region : Set (Vec dim)} (regionOpen : IsOpen region)
    (compact : IsCompact (closure region)) {field : Vec dim → ℝ} (smooth : ContDiff ℝ ∞ field)
    (order : ℕ) : MemWkp order 2 field region := by
  obtain ⟨cutoff, regular, support, one, _, _⟩ :=
    exists_bump_compact compact isOpen_univ (subset_univ _)
  have mem := MemWkp_of_smooth_compactSupport isOpen_univ (regular.mul smooth)
    (support.mul_right (f' := field)) (subset_univ _) (p := 2) (by norm_num) order
  apply (MemWkp_congr_ae (by norm_num : (1 : ℝ≥0∞) ≤ 2) regionOpen _).mp
    (mem.mono_set (by norm_num) regionOpen (subset_univ _))
  filter_upwards [ae_restrict_mem (μ := volume) regionOpen.measurableSet] with point member
  simp [one.self_of_nhdsSet (subset_closure member)]

theorem exists_scalar_rep {value load potential : Vec dim → ℝ} (domainOpen : IsOpen domain)
    (coeff : EllipticCoeff dim domain) (witness : MemW1pWitness 2 value domain)
    (loadSmooth : ContDiff ℝ ∞ load) (potentialSmooth : ContDiff ℝ ∞ potential)
    (variational : ∀ test, MemH01 test domain → ∀ testWitness : MemW1pWitness 2 test domain,
      bilinFormOfCoeff coeff witness testWitness = ∫ point in domain,
        (load point - potential point * value point) * test point)
    (extension : ∀ compact : Set (Vec dim), IsCompact compact → compact ⊆ domain →
      ∃ extended : SmoothEllipticBilinearForm dim univ, EqOn coeff.a extended.a compact) :
    ∃ field : Vec dim → ℝ, ContDiffOn ℝ ∞ field domain ∧ value =ᵐ[volume.restrict domain] field := by
  apply DeGiorgi.exists_contDiffOn_rep domainOpen
  intro order
  induction order using Nat.twoStepInduction with
  | zero =>
    intro region _ _ inside
    exact witness.memLp.mono_measure (Measure.restrict_mono (subset_closure.trans inside) le_rfl)
  | one =>
    intro region regionOpen _ inside
    exact MemWkp.one_iff_memW1p.mpr (witness.restrict regionOpen (subset_closure.trans inside)).memW1p
  | more order previous _ =>
    intro region regionOpen compact inside
    obtain ⟨collar, collarOpen, inner, outer, collarCompact⟩ :=
      exists_open_between_and_isCompact_closure compact domainOpen inside
    have within := subset_closure.trans outer
    obtain ⟨extended, agrees⟩ := extension _ collarCompact outer
    have source := (smooth_memWkp_on_precompact collarOpen collarCompact loadSmooth order).sub
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) collarOpen
      (MemWkp.mul_contDiffOn (by norm_num) collarOpen isOpen_univ collarCompact (subset_univ _)
        potentialSmooth.contDiffOn (previous _ collarOpen collarCompact outer))
    refine DeGiorgi.memWkp_add_two_of_bilinFormOfCoeff_eq_integral order collarOpen regionOpen compact
      inner (A := coeff.restrict within) (witness.restrict collarOpen within) source ?_ extended (rho := 1) one_ne_zero ?_
    · exact fun _ zeroTrace testWitness => DeGiorgi.bilinFormOfCoeff_restrict_eq_integral domainOpen
        collarOpen within witness variational zeroTrace testWitness
    · intro point member row column
      simp only [EllipticCoeff.restrict_a, agrees (subset_closure member), one_mul]

end Cartan.WeakTraceInteriorBootstrap
