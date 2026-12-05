import Cartan.Lib.MeridianAngularSampling
import Cartan.Lib.FoldedCompactChartRecovery

noncomputable section

open Set Filter Function Topology
open scoped ContDiff InnerProductSpace

namespace Cartan.FoldedTestOrbitCoordinates

open FoldedBindingMatrix FoldedBindingAmbient PhysicalFoldedBlockTests MeridianAngularFiber
open MeridianAngularSampling PhysicalBaseQuadraticRecovery

def polynomial (pair : ℝ × ℝ) : ℝ × ℝ :=
  (pair.1 ^ 2 + pair.2 ^ 2, 3 * pair.1 ^ 2 * pair.2 - pair.2 ^ 3)

theorem invariants_pair (rotation : Rotation) (first second : ℝ) :
    invariants (plane rotation (first, second)) = polynomial (first, second) := by
  change (‖action rotation (diagonal first second)‖ ^ 2,
    ⟪plane rotation (first,second), FoldedBindingMatrix.quadratic (plane rotation (first,second))⟫_ℝ) = _
  rw [(action rotation).norm_map, quadratic_plane]
  change (_, ⟪action rotation _, action rotation _⟫_ℝ) = _
  rw [(action rotation).inner_map_map]
  apply Prod.ext
  · simp [polynomial, FoldedBindingMatrix.diagonal, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
  · simp [polynomial, FoldedBindingMatrix.diagonal, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_succ]; ring

def chamber : Set (ℝ × ℝ) := {pair | 0 ≤ pair.1 ∧ 3 * pair.2 ^ 2 ≤ pair.1 ^ 2}

theorem polynomial_inj : InjOn polynomial chamber := by
  rintro ⟨first,second⟩ ⟨pos,bound⟩ ⟨other,next⟩ ⟨pos',bound'⟩ eqn
  have radius : first ^ 2 + second ^ 2 = other ^ 2 + next ^ 2 := congrArg Prod.fst eqn
  have cubicEq : 3 * first ^ 2 * second - second ^ 3 = 3 * other ^ 2 * next - next ^ 3 := congrArg Prod.snd eqn
  change 0 ≤ first at pos
  change 0 ≤ other at pos'
  change 3 * second ^ 2 ≤ first ^ 2 at bound
  change 3 * next ^ 2 ≤ other ^ 2 at bound'
  have same : second = next := by
    by_contra different
    have nonzero := sub_ne_zero.mpr different
    have factor : (second - next) * (3 * (first ^ 2 + second ^ 2) -
        4 * (second ^ 2 + second * next + next ^ 2)) = 0 := by
      linear_combination cubicEq - 3 * next * radius
    have zero := (mul_eq_zero.mp factor).resolve_left nonzero
    nlinarith only [zero, sq_pos_of_ne_zero nonzero, radius, bound, bound']
  subst next
  exact Prod.ext ((sq_eq_sq₀ pos pos').mp (by linarith only [radius])) rfl

theorem polynomial_rank {first second : ℝ} (positive : 0 < first) (strict : 3 * second ^ 2 < first ^ 2) :
    Injective (fderiv ℝ polynomial (first, second)) := by
  let base := (first, second)
  have left := hasFDerivAt_fst (𝕜 := ℝ) (p := base)
  have right := hasFDerivAt_snd (𝕜 := ℝ) (p := base)
  have jac := ((left.pow 2).add (right.pow 2)).prodMk
    (((((left.pow 2).const_mul 3).mul right).sub (right.pow 3)))
  change HasFDerivAt polynomial _ base at jac
  rw [jac.fderiv]
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨horizontal,vertical⟩ vanishes
  have front := congrArg Prod.fst vanishes
  have back := congrArg Prod.snd vanishes
  simp [base, smul_eq_mul] at front back
  have det : 0 < first * (first^2 - 3*second^2) := mul_pos positive (sub_pos.mpr strict)
  have vert : first * (first^2 - 3*second^2) * vertical = 0 := by
    linear_combination (first / 3) * back - first * second * front
  have vz := (mul_eq_zero.mp vert).resolve_left det.ne'
  subst vertical
  have van : first * horizontal = 0 := by linarith only [front]
  exact Prod.ext ((mul_eq_zero.mp van).resolve_left positive.ne') rfl

def compactPairs : Set (ℝ × ℝ) := (Icc (-1) 1 ×ˢ Icc (-1) 1) ∩ chamber

theorem pairs_compact : IsCompact compactPairs :=
  (isCompact_Icc.prod isCompact_Icc).inter_right ((isClosed_le continuous_const continuous_fst).inter
    (isClosed_le (continuous_const.mul (continuous_snd.pow 2)) (continuous_fst.pow 2)))

theorem pair_mem {mer : Vec 4} (unit : ‖mer‖ = 1) (gaps : ∀ idx, 0 ≤ gap mer.ofLp idx) :
    (mer 0, mer 1) ∈ compactPairs := by
  have bounds (idx : Fin 4) : mer idx ∈ Icc (-1) 1 := abs_le.mp (by
    simpa only [Real.norm_eq_abs, unit] using (PiLp.norm_apply_le (x := mer) idx))
  have left : 0 ≤ mer 0 + √3 * mer 1 := gaps 1
  have right : 0 ≤ mer 0 - √3 * mer 1 := gaps 2
  exact ⟨⟨bounds 0,bounds 1⟩, gaps 0, by nlinarith [mul_nonneg left right,
    show (√(3:ℝ))^2 * (mer 1)^2 = 3 * (mer 1)^2 by norm_num]⟩

def observables {dim : ℕ} (point : Vec (dim+6)) := invariants (targetCoords dim point).2.1

theorem observed {dim : ℕ} (mer : Vec 4) {angle : Vec (dim+5)} (member : angle ∈ angles dim) :
    observables (sample mer angle) = polynomial (mer 0, mer 1) := by
  obtain ⟨axis, _, rot, rfl⟩ := angle_rep member
  rw [sample_angleOf, observables, placed_blocks]
  exact invariants_pair rot _ _

def readAngle {dim : ℕ} (mer : Vec 4) (point : Vec (dim+6)) :=
  let blocks := targetCoords dim point
  (sourceCoords dim).symm ((mer 2)⁻¹ • blocks.1,
    unmix 1 (mer 0) (mer 1) (determinant 1 0 (mer 0) (mer 1)) blocks.2.1)

theorem readAngle_sample {dim : ℕ} (mer : Vec 4) {angle : Vec (dim+5)} (member : angle ∈ angles dim)
    (pos : 0 < mer 2) (gaps : ∀ idx, 0 < gap mer.ofLp idx) : readAngle mer (sample mer angle) = angle := by
  obtain ⟨axis, _, rot, rfl⟩ := angle_rep member
  have nz : determinant 1 0 (mer 0) (mer 1) ≠ 0 := (gap_determinant mer).symm ▸ (Finset.prod_pos (fun idx _ => gaps idx)).ne'
  unfold readAngle sample angleOf
  simp only [ContinuousLinearEquiv.apply_symm_apply, inv_smul_smul₀ pos.ne',
    unmix_plane rot (mer 0) (mer 1) 1 0 1 0 _ (by norm_num) (by norm_num) rfl nz]

theorem readAngle_smooth {dim : ℕ} {mer : Vec 4} (pos : 0 < mer 2) (gaps : ∀ idx, 0 < gap mer.ofLp idx)
    (point : Vec (dim+6)) : ContDiffAt ℝ ∞ (uncurry (readAngle (dim := dim))) (mer, point) := by
  have nz : determinant 1 0 (mer 0) (mer 1) ≠ 0 := (gap_determinant mer).symm ▸ (Finset.prod_pos (fun idx _ => gaps idx)).ne'
  unfold determinant at nz
  have blocks := (targetCoords dim).contDiff.contDiffAt.comp (mer,point) (contDiffAt_snd (E := Vec 4) (n := ∞))
  have quad := quadratic_smooth.contDiffAt.comp (mer,point) blocks.snd.fst
  unfold uncurry readAngle unmix determinant
  apply (sourceCoords dim).symm.contDiff.contDiffAt.comp (mer,point)
  dsimp only
  apply ContDiffAt.prodMk
  · exact ((by fun_prop : ContDiffAt ℝ ∞ (fun p : Vec 4 × Vec (dim+6) => p.1 2) (mer,point)).inv pos.ne').smul blocks.fst
  · have coeff : ContDiffAt ℝ ∞ (fun p : Vec 4 × Vec (dim+6) => determinant 1 0 (p.1 0) (p.1 1)) (mer,point) := by unfold determinant; fun_prop
    exact (coeff.inv nz).smul <| ((by fun_prop : ContDiffAt ℝ ∞ (fun p : Vec 4 × Vec (dim+6) => p.1 0 ^ 2 - p.1 1 ^ 2 * 1) (mer,point)).smul blocks.snd.fst).sub
        ((by fun_prop : ContDiffAt ℝ ∞ (fun p : Vec 4 × Vec (dim+6) => p.1 1) (mer,point)).smul quad)

def axisSize {dim : ℕ} (point : Vec (dim+6)) := ‖(targetCoords dim point).1‖

theorem axisSize_sample {dim : ℕ} (mer : Vec 4) {angle : Vec (dim+5)} (member : angle ∈ angles dim)
    (pos : 0 ≤ mer 2) : axisSize (sample mer angle) = mer 2 := by
  change ‖(targetCoords dim ((targetCoords dim).symm _)).1‖ = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  change ‖mer 2 • (sourceCoords dim angle).1‖ = _
  rw [norm_smul, mem_sphere_zero_iff_norm.mp member.1, mul_one, Real.norm_eq_abs, abs_of_nonneg pos]

theorem meridian_recovery {dim : ℕ} {mer : Vec 4} (unit : ‖mer‖ = 1) (pos : 0 < mer 2)
    (strict : ∀ idx, 0 < gap mer.ofLp idx) {angle : Vec (dim+5)} (member : angle ∈ angles dim) :
    let point := sample mer angle
    ∃ read : Vec (dim+6) → Vec 4, (∀ᶠ target in 𝓝 point, ContDiffAt ℝ ∞ read target) ∧
      ∀ᶠ target in 𝓝 point, ∀ (other : Vec 4) (flag : Vec (dim+5)), ‖other‖ = 1 → 0 ≤ other 2 →
        (∀ idx, 0 ≤ gap other.ofLp idx) → flag ∈ angles dim → sample other flag = target → read target = other := by
  let point := sample mer angle
  have poly : ContDiff ℝ ∞ polynomial := by unfold polynomial; fun_prop
  have left : 0 < mer 0 + √3 * mer 1 := strict 1
  have right : 0 < mer 0 - √3 * mer 1 := strict 2
  have rank := polynomial_rank (show 0 < mer 0 from strict 0)
    (by nlinarith [mul_pos left right, show (√(3:ℝ))^2 * (mer 1)^2 = 3 * (mer 1)^2 by norm_num] : 3*(mer 1)^2 < (mer 0)^2)
  obtain ⟨inv, region, near, opened, regular, recovers⟩ := FoldedCompactChartRecovery.compact_recovery
    pairs_compact poly.continuous.continuousOn (polynomial_inj.mono inter_subset_right)
    (pair_mem unit fun idx => (strict idx).le) (.of_forall fun _ => poly.contDiffAt) rank
  have obs : ContDiff ℝ ∞ (observables (dim := dim)) := invariants_smooth.comp (targetCoords dim).contDiff.snd.fst
  have hit : observables point = polynomial (mer 0,mer 1) := observed mer member
  rw [← hit] at near
  have regionNear := obs.continuous.continuousAt.tendsto.eventually near
  let pair := inv ∘ (observables (dim := dim))
  have ps : ContDiffAt ℝ ∞ pair point := (regular.contDiffAt near).comp point obs.contDiffAt
  have front : (targetCoords dim point).1 ≠ 0 := norm_ne_zero_iff.mp
    ((axisSize_sample mer member pos.le).trans_gt pos).ne'
  let read := fun target : Vec (dim+6) => !₂[(pair target).1, (pair target).2,
    axisSize target, (targetCoords dim target).2.2]
  refine ⟨read, ?_, ?_⟩
  · filter_upwards [regionNear, (targetCoords dim).continuous.fst.continuousAt.eventually_ne front] with target inside nz
    have psm : ContDiffAt ℝ ∞ pair target := (regular.contDiffAt (opened.mem_nhds inside)).comp target obs.contDiffAt
    exact MovingFoldedFrameSmooth.vec4 psm.fst psm.snd
      (((targetCoords dim).contDiff.fst.contDiffAt).norm ℝ nz) (targetCoords dim).contDiff.snd.snd.contDiffAt
  filter_upwards [regionNear] with target inRegion other flag ou op og hf eqn
  subst target
  have seen := observed other hf
  have pval : pair (sample other flag) = (other 0,other 1) := by
    unfold pair comp; rw [seen]; exact recovers _ (pair_mem ou og) (seen ▸ inRegion)
  have last : (targetCoords dim (sample other flag)).2.2 = other 3 := by simp [sample]
  ext idx
  fin_cases idx <;> simp [read,pval,axisSize_sample other hf op,last]

end Cartan.FoldedTestOrbitCoordinates
