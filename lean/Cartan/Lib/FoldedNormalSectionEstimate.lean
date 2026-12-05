import Cartan.Lib.FoldedNormalSectionAlgebra
import Cartan.Lib.FoldedNormalSectionSamples
import Cartan.Lib.FoldedNormalSecantSlack
import Cartan.Lib.FoldedNormalOrbitComparison
import Cartan.Proof.physical_base_section_order

noncomputable section

open Set Filter Topology Manifold
open scoped ContDiff Manifold Matrix.Norms.Frobenius InnerProductSpace

namespace Cartan.FoldedNormalSectionEstimate

open FoldedNormalSectionAlgebra FoldedNormalSectionSamples FoldedNormalOrbitComparison
  PhysicalChamberJets PhysicalTubeTransfer

private theorem constant_inner {left right : Plane → Vec 4} {pair : Plane} {value : ℝ}
    (leftDiff : DifferentiableAt ℝ left pair) (rightDiff : DifferentiableAt ℝ right pair)
    (constant : (fun arg => ⟪left arg, right arg⟫_ℝ) =ᶠ[𝓝 pair] fun _ => value) (vel : Plane) :
    ⟪left pair, fderiv ℝ right pair vel⟫_ℝ + ⟪fderiv ℝ left pair vel, right pair⟫_ℝ = 0 := by
  rw [← fderiv_inner_apply ℝ leftDiff rightDiff, constant.fderiv_eq]
  simp

private theorem unit_derivative {field : Plane → Vec 4} {pair : Plane} (diff : DifferentiableAt ℝ field pair)
    (unit : ∀ᶠ arg in 𝓝 pair, ‖field arg‖ = 1) (vel : Plane) : ⟪field pair, fderiv ℝ field pair vel⟫_ℝ = 0 := by
  have eqn := constant_inner (value := 1) diff diff (unit.mono (fun arg h => by simp [h])) vel
  linarith only [eqn, real_inner_comm (field pair) (fderiv ℝ field pair vel)]

theorem regular_estimate {dim : ℕ} [NeZero dim] {center : PhysicalCenter}
    {base : Parametrization dim} {normal : AmbientField dim} (bounds : baseBounds dim center)
    (emb : NormalEmbedding ∞ ∞ base normal)
    (ps : Samples (fun xx zz => (physicalFrame center xx zz).1) (position base))
    (ns : Samples (fun xx zz => (physicalFrame center xx zz).2) (variation base normal))
    {pair : Plane} (member : interior pair.1 pair.2) :
    orderedPair 48 (point center pair) (normalAt center pair) ∧
    ∀ᶠ other in 𝓝 pair, dist (normalAt center other) (normalAt center pair) ≤ 48 * dist (point center other) (point center pair) := by
  let field : Field (Vec 4) := fun xx zz => (physicalFrame center xx zz).1
  let pos := point center
  let nor := normalAt center
  let tan := fderiv ℝ pos pair
  let var := fderiv ℝ nor pair
  let hess := fderiv ℝ (fderiv ℝ pos) pair
  let small : ℝ := if dim = 4 then 14 else 16
  have smallNonneg : 0 ≤ small := by dsimp [small]; split <;> norm_num
  obtain ⟨psm, nsm, pu, nu, orth, tangentOrth⟩ := section_data emb ps ns member
  have pd : DifferentiableAt ℝ pos pair := psm.differentiableAt (by norm_num)
  have nd : DifferentiableAt ℝ nor pair := nsm.differentiableAt (by norm_num)
  have near : ∀ᶠ arg : Plane in 𝓝 pair, interior arg.1 arg.2 :=
    (isOpen_Ioo.prod isOpen_Ioo).mem_nhds (show pair ∈ PhysicalChamberForms.chamber from member)
  have jets := fun {arg : Plane} (inside : interior arg.1 arg.2) => section_data emb ps ns inside
  have pperp (vec : Plane) : ⟪pos pair, tan vec⟫_ℝ = 0 :=
    unit_derivative pd (near.mono fun _ hi => (jets hi).2.2.1) vec
  have nperp (vec : Plane) : ⟪nor pair, var vec⟫_ℝ = 0 :=
    unit_derivative nd (near.mono fun _ hi => (jets hi).2.2.2.1) vec
  have pv (vec : Plane) : ⟪pos pair, var vec⟫_ℝ = 0 := by
    have eqn := constant_inner pd nd (near.mono fun _ hi => (jets hi).2.2.2.2.1) vec
    have ht : ⟪tan vec, nor pair⟫_ℝ = 0 := (real_inner_comm ..).trans (tangentOrth vec)
    change ⟪pos pair, var vec⟫_ℝ + ⟪tan vec, nor pair⟫_ℝ = 0 at eqn
    simpa only [ht, add_zero] using eqn
  have nvel (vec arg : Plane) : ⟪var vec, tan arg⟫_ℝ = -⟪hess vec arg, nor pair⟫_ℝ := by
    let evalArg := ContinuousLinearMap.apply ℝ (Vec 4) arg
    have hdiff : DifferentiableAt ℝ (fderiv ℝ pos) pair :=
      (psm.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hj := evalArg.hasFDerivAt.comp pair hdiff.hasFDerivAt
    have nh : (fun z => ⟪nor z, (evalArg ∘ fderiv ℝ pos) z⟫_ℝ) =ᶠ[𝓝 pair] fun _ => 0 :=
      near.mono (fun z hz => (jets hz).2.2.2.2.2 arg)
    have eqn := constant_inner nd hj.differentiableAt nh vec
    rw [hj.fderiv] at eqn
    change ⟪nor pair, hess vec arg⟫_ℝ + ⟪var vec, tan arg⟫_ℝ = 0 at eqn
    linarith only [eqn, real_inner_comm (nor pair) (hess vec arg)]
  have av (index : Fin 2) : derivAxis index field pair.1 pair.2 = tan (axis index) := axis_eq_fderiv (field := field) (pair := pair) pd index
  have hv (first second : Fin 2) : derivAxis first (derivAxis second field) pair.1 pair.2 = hess (axis first) (axis second) :=
    second_axis_eq (field := field) (pair := pair) psm first second
  let geom := physicalGeometry dim field pair.1 pair.2
  have gram : geom.metric = Matrix.gram ℝ (fun index => tan (axis index)) := by ext first second; exact congrArg₂ (inner ℝ) (av first) (av second)
  have form : geom.secondForm = Matrix.of (fun first second => ⟪hess (axis first) (axis second), compactNormal field pair.1 pair.2⟫_ℝ) := by
    ext first second; exact congrArg (fun v => ⟪v, compactNormal field pair.1 pair.2⟫_ℝ) (hv first second)
  obtain ⟨positive, upper, lower, _, gapBound, axialBound, _⟩ := bounds.2.2.2 _ _ member
  have posGram : geom.metric.PosDef := positive
  have rank := injective_of_gram (gram ▸ posGram)
  have sig : compactNormal field pair.1 pair.2 = nor pair ∨ compactNormal field pair.1 pair.2 = -nor pair :=
    compact_sign (nor pair) pu nu orth (fun i => by rw [av]; exact (real_inner_comm ..).trans (pperp _))
      (fun i => by rw [av]; exact (real_inner_comm ..).trans (tangentOrth _)) positive
  have diag (vec : Plane) : |⟪var vec, tan vec⟫_ℝ| ≤ small * ‖tan vec‖ ^ 2 := by
    have q : |quadratic geom.secondForm (coefficients vec)| ≤ small * quadratic geom.metric (coefficients vec) :=
      abs_quadratic lower upper _
    rw [gram, gram_eval, form, hessian_eval] at q
    rw [nvel, abs_neg]
    rcases sig with equal | equal <;> simpa only [equal, inner_neg_right, abs_neg] using q
  have opBound (vec : Plane) : ‖var vec‖ ≤ small * ‖tan vec‖ := by
    apply norm_of_diagonal smallNonneg _ _ diag
    · exact fun arg => range_of_perp rank (norm_ne_zero_iff.mp (pu.trans_ne one_ne_zero))
        (norm_ne_zero_iff.mp (nu.trans_ne one_ne_zero)) orth pperp tangentOrth (pv arg) (nperp arg)
    · intro first second
      rw [nvel, nvel, show hess first second = hess second first from (psm.isSymmSndFDerivAt (by norm_num)).eq ..]
  have boxMem := PhysicalChamberOrbitSigns.mem_box (pair := pair) member
  refine ⟨ordered_of_ratios (Cartan.Proof.physical_base_section_order dim center bounds pair boxMem) ?_ ?_,
    FoldedNormalSecantSlack.local_comparison pd nd rank smallNonneg (by dsimp [small]; split <;> norm_num) opBound⟩
  · by_cases zero : pos pair 2 = 0
    · have nv := (collapsed_gaps ps ns boxMem).1 zero
      rw [nv, abs_zero]; positivity
    have absBound : |geom.axialCurv| ≤ 48 := by nlinarith [sq_abs geom.axialCurv, abs_nonneg geom.axialCurv, show geom.axialCurv ^ 2 < 48 ^ 2 from axialBound]
    change |-compactNormal field pair.1 pair.2 2 / pos pair 2| ≤ 48 at absBound
    rw [abs_div, abs_neg, div_le_iff₀ (abs_pos.mpr zero)] at absBound
    rcases sig with eqn | eqn <;> simpa only [eqn, PiLp.neg_apply, abs_neg] using absBound
  · intro index
    by_cases zero : gap (pos pair).ofLp index = 0
    · have nv := (collapsed_gaps ps ns boxMem).2 index zero
      rw [nv, abs_zero]; positivity
    have leSum := Finset.single_le_sum (f := fun idx => geom.gapCurv idx ^ 2) (fun idx _ => sq_nonneg _) (Finset.mem_univ index)
    have absBound : |geom.gapCurv index| ≤ 48 := by nlinarith only [sq_abs (geom.gapCurv index), abs_nonneg (geom.gapCurv index), leSum, show (∑ idx, geom.gapCurv idx ^ 2) < 48 ^ 2 from gapBound]
    change |-(gap (compactNormal field pair.1 pair.2).ofLp index / gap (pos pair).ofLp index)| ≤ 48 at absBound
    rw [abs_neg, abs_div, div_le_iff₀ (abs_pos.mpr zero)] at absBound
    rcases sig with eqn | eqn
    · rwa [eqn] at absBound
    · have signGap : gap (-nor pair).ofLp index = -gap (nor pair).ofLp index := by
        fin_cases index <;> simp [gap] <;> ring
      rwa [eqn, signGap, abs_neg] at absBound

end Cartan.FoldedNormalSectionEstimate
