import Cartan.Lib.RoundSignedJacobiKernel
import Cartan.Lib.RoundPatchFieldExtension
import Cartan.Lib.RoundPatchLocalRetraction
import Cartan.Lib.EulerSupportQuadratic

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Cartan.RoundSignedJacobiMassShift

open Round FoldedGateNormalChart SignedNormalHolderChart RoundJacobiChartCoefficients RoundSignedJacobiFredholm

theorem laplace_nonpos_of_localMax {dim amb : ℕ} (chart : Vec dim → Vec amb) {base : Vec dim}
    {field : Vec dim → ℝ} (regular : ContDiffAt ℝ 2 field base) (maximum : IsLocalMax field base) :
    laplace chart base field ≤ 0 := by
  have nonpositive (vector : Vec dim) : fderiv ℝ (fderiv ℝ field) base vector vector ≤ 0 := by
    have maxTest : IsLocalMax (fun arg => (1 : ℝ) * (field arg - (0 : ℝ))) base := by simpa using maximum
    simpa [EulerSupportQuadratic.hess] using EulerSupportQuadratic.signed_second maxTest regular contDiffAt_const vector
  have gram : (metric chart base).PosSemidef := Matrix.posSemidef_gram (𝕜 := ℝ) (first chart base)
  simpa only [laplace, first, maximum.fderiv_eq_zero, zero_apply, mul_zero, Finset.sum_const_zero, sub_zero,
    NormalTube.second_eq_fderiv2 regular] using
    (EulerSupportQuadratic.contraction_nonpos (base := axis) _ gram.inv _ nonpositive :
      ∑ row, ∑ col, (metric chart base)⁻¹ row col * fderiv ℝ (fderiv ℝ field) base (axis row) (axis col) ≤ 0)

variable {dim : ℕ} {surface : Set (Sphere (dim + 5))} {normal : Vec (dim + 6) → Vec (dim + 6)}
  {force : Vec (dim + 6) → ℝ} {time : unitInterval} {collar : Collar dim surface}
  {operator : collar.sections 2 →L[ℝ] collar.sections 0}

theorem exists_patch_potential_bound (closed : ClosedSurface (dim + 4) surface)
    (unit : UnitNormal (dim + 4) (inSpace surface) normal) (forceSmooth : ContDiff ℝ ∞ force) (time : ℝ) :
    ∃ bound : ℝ, ∀ point ∈ inSpace surface, ∃ patch : Patch (dim + 4) (dim + 6),
      patch.At (inSpace surface) point ∧ potential patch.chart normal force time patch.base ≤ bound := by
  let bounded (bound : ℝ) (point : Vec (dim + 6)) := ∃ patch : Patch (dim + 4) (dim + 6),
    patch.At (inSpace surface) point ∧ potential patch.chart normal force time patch.base ≤ bound
  have mono {low high : ℝ} (le : low ≤ high) {point} : bounded low point → bounded high point := by
    rintro ⟨patch, hp, estimate⟩
    exact ⟨patch, hp, estimate.trans le⟩
  apply (closed.2.1.image continuous_subtype_val).induction_on
    (p := fun region => ∃ bound, ∀ point ∈ region, bounded bound point)
  · exact ⟨0, fun _ ht => ht.elim⟩
  · rintro small large sub ⟨bound, estimate⟩
    exact ⟨bound, fun point hp => estimate point (sub hp)⟩
  · rintro left right ⟨leftBound, hl⟩ ⟨rightBound, hr⟩
    exact ⟨max leftBound rightBound, fun point hp => hp.elim
      (fun h => mono (le_max_left ..) (hl point h)) (fun h => mono (le_max_right ..) (hr point h))⟩
  · intro point member
    obtain ⟨patch, atPatch⟩ := closed.2.2 point member
    obtain ⟨domain, memberBase, parametrizes⟩ := atPatch.2
    let coeff := potential patch.chart normal force time
    let cap := coeff patch.base + 1
    have smooth := potential_smooth time (RoundVar.chart_contDiffAt parametrizes memberBase)
      (unit.1 point patch atPatch) forceSmooth (Angular.metric_det_pos (RoundVar.chart_inj parametrizes memberBase))
    have near : ∀ᶠ other in 𝓝[inSpace surface] point, bounded cap other := by
      rw [← PatchFieldExtension.map_chart_nhds atPatch]
      change ∀ᶠ site in 𝓝 patch.base, bounded cap (patch.chart site)
      have control : ∀ᶠ site in 𝓝 patch.base, coeff site < cap := smooth.continuousAt.eventually_lt_const
        (lt_add_one _)
      filter_upwards [parametrizes.1.mem_nhds memberBase, control] with site hs bound
      exact ⟨⟨patch.chart, site⟩, RoundVar.chart_patchAt parametrizes hs, bound.le⟩
    exact ⟨{q | bounded cap q}, near, cap, fun _ hp => hp⟩

theorem large_shift_injective (signed : SignedHypersurface dim surface normal) (forceSmooth : ContDiff ℝ ∞ force)
    (action : JacobiAction collar normal force time operator) : ∃ bound : ℝ, ∀ mass > bound,
    Function.Injective (operator + (-mass) • inclusion collar) := by
  obtain ⟨bound, controlled⟩ := exists_patch_potential_bound signed.closed signed.unit forceSmooth (time : ℝ)
  refine ⟨bound, fun mass massLarge => ?_⟩
  let shifted := operator + (-mass) • inclusion collar
  have nonpositive (height : collar.sections 2) (zero : shifted height = 0) :
      ∀ point ∈ inSpace surface, collar.rep height point ≤ 0 := by
    have smooth : ContDiff ℝ 2 (collar.rep height) :=
      contDiffOn_univ.mp (PhysicalHolderJetBounds.jetBound_norm height.val).regular
    obtain ⟨peak, member, maximum⟩ := (signed.closed.2.1.image continuous_subtype_val).exists_isMaxOn
      (signed.closed.1.image Subtype.val) smooth.continuous.continuousOn
    suffices top : collar.rep height peak ≤ 0 from fun _ hp => (maximum hp).trans top
    by_contra! positive
    obtain ⟨patch, atPatch, controlledPeak⟩ := controlled peak member
    let value := collar.rep height ∘ patch.chart
    have localMaximum : IsLocalMax value patch.base := by
      filter_upwards [atPatch.locally_mem] with site inside
      change collar.rep height (patch.chart site) ≤ collar.rep height (patch.chart patch.base)
      rw [atPatch.1]
      exact maximum inside
    have laplaceBound := laplace_nonpos_of_localMax patch.chart
      (smooth.contDiffAt.comp patch.base (atPatch.smoothAt.of_le (by simp))) localMaximum
    have evalZero := congrArg (fun output : collar.sections 0 => collar.rep output peak) zero
    change collar.rep (operator height) peak + -mass * collar.rep height peak = 0 at evalZero
    rw [action height peak patch atPatch] at evalZero
    have formula : laplace patch.chart patch.base value +
        (potential patch.chart normal force (time : ℝ) patch.base - mass) * collar.rep height peak = 0 := by
      simp only [jacobi, potential, value, Function.comp_apply, atPatch.1, map_smul, smul_eq_mul] at evalZero ⊢
      linear_combination evalZero
    exact (ne_of_lt (add_neg_of_nonpos_of_neg laplaceBound (mul_neg_of_neg_of_pos
      (sub_neg.mpr (controlledPeak.trans_lt massLarge)) positive))) formula
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro height zero
  apply section_ext collar
  intro point member
  apply le_antisymm (nonpositive height zero point member)
  have negZero : shifted (-height) = 0 := by rw [map_neg, show shifted height = 0 from zero, neg_zero]
  exact neg_nonpos.mp (nonpositive (-height) negZero point member)

theorem isInvertible_of_large_shift_surjective (signed : SignedHypersurface dim surface normal)
    (forceSmooth : ContDiff ℝ ∞ force) (kernel : JacobiKernelZero dim surface normal force time)
    (action : JacobiAction collar normal force time operator)
    (solves : ∀ bound : ℝ, ∃ mass > bound, Function.Surjective (operator + (-mass) • inclusion collar)) :
    operator.IsInvertible := by
  obtain ⟨bound, injective⟩ := large_shift_injective signed forceSmooth action
  obtain ⟨mass, large, surjective⟩ := solves bound
  let shifted := operator + (-mass) • inclusion collar
  exact RoundSignedJacobiKernel.isInvertible_of_shift signed forceSmooth kernel action (shift := -mass)
    ⟨ContinuousLinearEquiv.ofBijective shifted (LinearMap.ker_eq_bot.mpr (injective mass large))
      (LinearMap.range_eq_top.mpr surjective), rfl⟩

end Cartan.RoundSignedJacobiMassShift
