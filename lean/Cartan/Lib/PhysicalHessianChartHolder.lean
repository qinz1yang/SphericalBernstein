import Cartan.Lib.PhysicalJetSmoothness
import Cartan.Lib.SchauderPatchRayCoordinates

noncomputable section

open Set Metric
open scoped ContDiff

namespace Cartan.PhysicalHessianChartHolder

open DivergenceJets EllipticRegularity PhysicalDistanceSchauder PhysicalSchauderAtlas
open DifferentialGeometry.Analysis.Schauder

theorem chart_trace_holder {dim order : ℕ} {center : PhysicalCenter}
    (patch : Patch (dim + 4) (dim + 6) (centerSet dim center)) {field : PhysicalDistanceHomotopy.Height dim}
    (degree : order ≤ 2) (trace : HasHolderTrace dim center order field) :
    LocalHolder order (1 / 8) (field ∘ patch.chart) (PhysicalSchauderAtlas.ball (dim + 4) 3) := by
  obtain ⟨representative, bound, equal, control⟩ := trace
  have chartHolder : LocalHolder order (1 / 8) patch.chart (PhysicalSchauderAtlas.ball (dim + 4) 3) :=
    localHolder_of_succ isOpen_ball (by norm_num) (by norm_num)
      (patch.regular.of_le (by exact_mod_cast (show order + 1 ≤ 4 by omega)))
  have ambient : LocalHolder order (1 / 8) representative univ :=
    ⟨control.regular, fun _ _ _ => ⟨bound, fun left _ right _ =>
      control.holder left (mem_univ _) right (mem_univ _)⟩⟩
  apply localHolder_congr isOpen_ball (right := representative ∘ patch.chart)
  · exact fun point member => (equal (SchauderPatchRayCoordinates.chart_mem patch member)).symm
  exact isLocallyHolderCk_comp _ _ _ _ _ _ _ _ _ (by norm_num) (by norm_num) isOpen_ball isOpen_univ
    (mapsTo_univ ..) (Or.inr (Or.inl (patch.regular.of_le (by decide))))
    chartHolder.1 chartHolder.2 ambient.1 ambient.2

theorem compact_jet_bound {dim order : ℕ} {Target : Type} [NormedAddCommGroup Target] [NormedSpace ℝ Target]
    {exponent : ℝ} {field : Vec dim → Target} {domain small large : Set (Vec dim)}
    (openDomain : IsOpen domain) (inside : small ⊆ large) (interior : large ⊆ domain)
    (compact : IsCompact large) (holder : LocalHolder order exponent field domain) :
    ∃ bound, HolderJetBound small order exponent bound field := by
  have bounds (index : Fin (order + 1)) : ∃ cap, ∀ point ∈ large, ‖iteratedFDeriv ℝ index.val field point‖ ≤ cap :=
    compact.exists_bound_of_continuousOn ((ContinuousOn.continuousOn_iteratedFDeriv holder.1 openDomain
      (by exact_mod_cast Nat.le_of_lt_succ index.isLt)).mono interior)
  choose caps estimates using bounds
  obtain ⟨cap, estimate⟩ := holder.2 large compact interior
  let total := ∑ index, |caps index|
  refine ⟨max total cap, holder.1.mono (inside.trans interior), ?_, ?_⟩
  · intro index allowed point member
    let entry : Fin (order + 1) := ⟨index, Nat.lt_succ_of_le allowed⟩
    exact (estimates entry point (inside member)).trans ((le_abs_self _).trans
      ((Finset.single_le_sum (f := fun pos => |caps pos|) (fun pos _ => abs_nonneg _) (Finset.mem_univ entry)).trans
        (le_max_left total cap)))
  · intro left hl right hr
    exact (estimate left (inside hl) right (inside hr)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (norm_nonneg _) _))

theorem divergence_eq {dim : ℕ} {field : Vec dim → Vec dim} {point : Vec dim}
    (regular : DifferentiableAt ℝ field point) :
    EllipticRegularity.fieldDivergence field point = DivergenceJets.fieldDivergence field point := by
  apply Finset.sum_congr rfl
  intro index _
  have jac := (EuclideanSpace.proj index (𝕜 := ℝ)).hasFDerivAt.comp point regular.hasFDerivAt
  exact DFunLike.congr_fun jac.fderiv _

theorem divergence_holder {dim : ℕ} {domain : Set (Vec dim)} {field : Vec dim → Vec dim}
    (openDomain : IsOpen domain) (holder : LocalHolder 1 (1 / 8) field domain) :
    LocalHolder 0 (1 / 8) (EllipticRegularity.fieldDivergence field) domain := by
  let contract := fun linear : Vec dim →L[ℝ] Vec dim =>
    ∑ index : Fin dim, (linear (EuclideanSpace.single index 1)) index
  have contraction : ContDiff ℝ ∞ contract := by dsimp [contract]; fun_prop
  have derivative := ((isLocallyHolderCk_succ_iff_fderiv dim (Vec dim) 0 (1 / 8) field domain openDomain).1.mp holder).2
  apply localHolder_congr openDomain (right := contract ∘ fderiv ℝ field)
  · intro point member
    exact divergence_eq ((holder.1.contDiffAt (openDomain.mem_nhds member)).differentiableAt (by decide))
  exact localHolder_smooth_comp openDomain isOpen_univ (mapsTo_univ ..) (by norm_num) (by norm_num)
    derivative contraction.contDiffOn

end Cartan.PhysicalHessianChartHolder
