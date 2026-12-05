import Cartan.Lib.FoldedGateJacobiBrackets
import Cartan.Lib.NegativePlaneSequentialTransfer
import Cartan.Lib.StrictFormBracketKernel

noncomputable section

open Set Filter Topology

namespace Cartan.FoldedGateJacobiDenseIndex

open Spectral NegativePlaneSequentialTransfer SharpContinuation Folded FoldedGateJacobiBrackets

variable {Energy Test : Type*} [NormedAddCommGroup Energy] [NormedSpace ℝ Energy]
  [AddCommGroup Test] [Module ℝ Test]

theorem negative_plane_dense_iff (embed : Test →ₗ[ℝ] Energy) (dense : DenseRange embed)
    (value : Energy → ℝ) (continuous : Continuous value)
    (homogeneous : ∀ (scalar : ℝ) vector, value (scalar • vector) = scalar ^ 2 * value vector) (count : ℕ) :
    HasNegativePlane (value ∘ embed) count ↔ HasNegativePlane value count := by
  classical
  constructor
  · intro negative
    obtain ⟨coords, strict⟩ := Proof.DenseFaceTrial.map_of_plane _ negative
    refine Proof.DenseFaceTrial.plane_of_map value ?_ (embed.comp coords) strict
    simpa using homogeneous 0 (0 : Energy)
  · intro negative
    obtain ⟨coords, strict⟩ := Proof.DenseFaceTrial.map_of_plane _ negative
    let basis (slot : Fin count) := coords (fun index => if slot = index then 1 else 0)
    have approximation (slot : Fin count) : ∃ seq : ℕ → Test, Tendsto (fun index => embed (seq index)) atTop (𝓝 (basis slot)) := by
      obtain ⟨seq, belongs, converges⟩ := mem_closure_iff_seq_limit.mp (dense (basis slot))
      choose sequence exactValue using belongs
      exact ⟨sequence, by simpa only [exactValue] using converges⟩
    choose approx converges using approximation
    refine of_sequence (value := value ∘ embed) (fun scalar vec => by simp [homogeneous])
      (fun stage => synthesis (fun slot => approx slot stage)) (fun coeff => value (coords coeff))
      (fun coeff unit => strict _ (by rintro rfl; simp at unit)) ?_
    intro subseq increasing coeff limit _ limitEq
    have each (slot : Fin count) := ((tendsto_pi_nhds.mp limitEq) slot).smul
      ((converges slot).comp increasing.tendsto_atTop)
    have total := continuous.continuousAt.tendsto.comp (tendsto_finsetSum Finset.univ (fun slot _ => each slot))
    rw [LinearMap.pi_apply_eq_sum_univ coords limit]
    simpa only [Function.comp_def, synthesis_apply, map_sum, map_smul, basis] using total

theorem zero_of_dense_brackets (embed : Test →ₗ[ℝ] Energy) (dense : DenseRange embed)
    (form : Energy →L[ℝ] Energy →L[ℝ] ℝ) (symmetric : LinearMap.BilinForm.IsSymm form.toLinearMap₁₂)
    {margin : ℝ} (positive : 0 < margin) {count : ℕ}
    (brackets : BracketsIndex count (fun test => form (embed test) (embed test) - margin * ‖embed test‖ ^ 2)
      (fun test => form (embed test) (embed test) + margin * ‖embed test‖ ^ 2))
    {speed : Energy} (kernel : ∀ test, form speed (embed test) = 0) : speed = 0 := by
  let shifted (shift : ℝ) (vec : Energy) := form vec vec + shift * ‖vec‖ ^ 2
  have transfer (shift : ℝ) (size : ℕ) : HasNegativePlane (shifted shift ∘ embed) size ↔ HasNegativePlane (shifted shift) size := by
    apply negative_plane_dense_iff embed dense
    · dsimp only [shifted]; fun_prop
    · intro scalar vec
      dsimp only [shifted]
      simp only [map_smul, smul_apply, smul_eq_mul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
  have cap : IndexAtMost (shifted (-margin)) count := by
    intro bad
    apply brackets.1
    simpa only [Function.comp_def, shifted, neg_mul, ← sub_eq_add_neg] using (transfer (-margin) _).2 bad
  have trial : HasNegativePlane (shifted margin) count := (transfer margin _).1 brackets.2
  apply StrictFormBracketKernel.eq_zero_of_strict_bracket form.toLinearMap₁₂ symmetric cap trial
  · intro vec nonzero
    change form vec vec + -margin * ‖vec‖ ^ 2 < form vec vec
    linarith only [mul_pos positive (sq_pos_of_pos (norm_pos_iff.mpr nonzero))]
  · intro vec _
    exact le_add_of_nonneg_right (mul_nonneg positive.le (sq_nonneg _))
  · have equal : (form speed : Energy → ℝ) = fun _ => 0 :=
      dense.equalizer (form speed).continuous continuous_const (funext kernel)
    exact fun vec => congrFun equal vec

theorem forced_kernel {dim : ℕ} {sectionMap : Field (Vec 4)} {force : Vec (dim + 6) → ℝ}
    {height : Field ℝ} (hp : 0 ≤ parameter dim) (regular : FoldedChamberHessianFiber.Regular (sectionSlice sectionMap))
    (hessian : HessianBounds (parameter dim) sectionMap) (small : SmallVolumeDerivative dim sectionMap force)
    {axis : Vec dim} (unit : ‖axis‖ = 1) (smooth : ChamberSmooth height) (jet : ClosedJet (parameter dim) sectionMap height)
    {factor : ℝ} (hf : |factor| ≤ 1) (embed : chamberTests →ₗ[ℝ] Energy) (dense : DenseRange embed)
    (normSq : ∀ test, ‖embed test‖ ^ 2 = energySq (parameter dim) sectionMap (testField test))
    (form : Energy →L[ℝ] Energy →L[ℝ] ℝ) (symmetric : LinearMap.BilinForm.IsSymm form.toLinearMap₁₂)
    (diag : ∀ test, form (embed test) (embed test) = forcedDiagonal sectionMap force axis height factor test)
    {speed : Energy} (kernel : ∀ test, form speed (embed test) = 0) : speed = 0 := by
  apply zero_of_dense_brackets embed dense form symmetric reserve_pos (count := 2) _ kernel
  simpa only [diag, normSq] using forced_brackets hp regular hessian small unit smooth jet hf

end Cartan.FoldedGateJacobiDenseIndex
