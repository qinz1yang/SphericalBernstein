import Cartan.Lib.BindingScalarSliceGeometry
import Cartan.Lib.NormalTubeCoords

noncomputable section

open Filter Topology Set Metric
open scoped ContDiff Matrix.Norms.Frobenius

namespace Cartan.BindingScalarTubeEquation

open FoldedGateNormalChart FoldedBindingAmbient FoldedBindingMatrix BindingScalarSliceGeometry Round

private theorem pole_blocks {dim : ℕ} (axis : Vec dim) : targetCoords dim (sectionPoint axis 0) = (axis,0) := by
  rw [section_blocks]; simp

private theorem pole_normal {dim : ℕ} {base : Set (Sphere (dim+5))} {normal : Vec (dim+6) → Vec (dim+6)}
    (signed : SignedHypersurface dim base normal) {axis : Vec dim} (member : sectionPoint axis 0 ∈ inSpace base) :
    ∃ factor : ℝ, |factor| = 1 ∧ targetCoords dim (normal (sectionPoint axis 0)) = (0,0,factor) := by
  let pole := sectionPoint axis 0
  let blocks := targetCoords dim (normal pole)
  have reversed := signed.reflected pole member
  rw [section_reflect, neg_zero] at reversed
  have firstEq := congrArg (fun vec => (targetCoords dim vec).1) reversed
  simp only [map_neg, reflect_blocks] at firstEq
  have front : blocks.1 = 0 := by
    ext index
    have eqn := congrArg (fun vec : Vec dim => vec index) firstEq
    change blocks.1 index = -blocks.1 index at eqn
    change blocks.1 index = 0
    linarith
  have middle : frame blocks.2.1 = 0 := by
    apply Proof.NormalEquator.matrix_eq_zero
    intro rotation
    left
    have rotated := signed.rotated rotation 1 pole member
    have fixed : act rotation 1 pole = pole := by
      change act rotation 1 (sectionPoint axis 0) = _
      rw [section_act]; simp [pole]; rfl
    rw [fixed] at rotated
    have eqn := congrArg (fun vec => (targetCoords dim vec).2.1) rotated.symm
    rw [act_blocks] at eqn
    have fixedMatrix := congrArg frame eqn
    change frame (frame.symm (conjugate rotation (frame blocks.2.1))) = frame blocks.2.1 at fixedMatrix
    rw [frame.apply_symm_apply] at fixedMatrix
    exact congrArg Subtype.val fixedMatrix
  have mat := (map_eq_zero_iff frame frame.injective).mp middle
  obtain ⟨patch, chart⟩ := signed.closed.2.2 pole member
  have normEq := ambient_norm_sq (normal pole)
  change ‖normal pole‖ ^ 2 = ‖blocks.1‖ ^ 2 + ‖blocks.2.1‖ ^ 2 + blocks.2.2 ^ 2 at normEq
  rw [(signed.unit.2 _ patch chart).1, front, mat] at normEq
  refine ⟨blocks.2.2, ?_, Prod.ext front (Prod.ext mat rfl)⟩
  nlinarith [sq_abs blocks.2.2, abs_nonneg blocks.2.2, norm_zero (E := Vec dim), norm_zero (E := Vec 5)]

theorem local_equation {dim : ℕ} {base : Set (Sphere (dim+5))} {normal : Vec (dim+6) → Vec (dim+6)}
    (signed : SignedHypersurface dim base normal) {axis : Vec dim} (unit : ‖axis‖ = 1)
    (member : sectionPoint axis 0 ∈ inSpace base) :
    ∃ tube > (0 : ℝ), ∃ factor : ℝ, |factor| = 1 ∧ ∃ (height : Site → ℝ) (foot : Site → Vec (dim+6)),
      height 0 = 0 ∧ fderiv ℝ height 0 (0,1) = 1 ∧
      ∀ᶠ site in 𝓝 (0 : Site), ContDiffAt ℝ ∞ height site ∧ ContDiffAt ℝ ∞ foot site ∧ foot site ∈ inSpace base ∧
        ∀ offset : Vec (dim+6) → ℝ, (∀ pos ∈ inSpace base, |offset pos| < tube) →
          (sectionPoint axis site ∈ inSpace (graph base normal offset) ↔ height site = factor * offset (foot site)) := by
  let pole := sectionPoint axis 0
  obtain ⟨factor, sign, normBlocks⟩ := pole_normal signed member
  have signSq : factor ^ 2 = 1 := by nlinarith only [sq_abs factor, sign]
  have nonzero : factor ≠ 0 := by intro eqn; simp [eqn] at sign
  obtain ⟨tube, data⟩ := NormalTube.exists_tubeData signed.closed signed.unit
  obtain ⟨chart, region, opened, poleMem, chartReg, rep⟩ := data.loc tube data.pos le_rfl pole member 0 (by simpa using data.pos)
  simp only [normalPoint, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero] at poleMem
  let embed := sectionPoint axis
  let disk := fun arg : Site => 1 - ‖arg.1‖ ^ 2 - arg.2 ^ 2
  let physicalHeight := fun pos : Vec (dim+6) => (chart.G pos).2.1
  let raw := physicalHeight ∘ embed
  let height := factor • raw
  let foot := fun pos : Site => chart.X (chart.G (embed pos)).1
  have diskNear : ∀ᶠ site in 𝓝 (0 : Site), 0 < disk site := by
    have cont : Continuous disk := by dsimp [disk]; fun_prop
    exact cont.continuousAt.eventually (lt_mem_nhds (by simp [disk] : 0 < disk 0))
  have regular := section_smooth axis diskNear.self_of_nhds
  have near := regular.continuousAt (opened.mem_nhds poleMem)
  have regAt (site : Site) (small : 0 < disk site) (inside : embed site ∈ region) :
      ContDiffAt ℝ ∞ raw site ∧ ContDiffAt ℝ ∞ foot site := by
    have gc := (chartReg.contDiffAt (opened.mem_nhds inside)).comp site (section_smooth axis small)
    have ball := (rep _ inside (section_unit unit small.le)).1
    exact ⟨contDiffAt_fst.comp site (contDiffAt_snd.comp site gc),
      (chart.chart.contDiffAt_X (chart.ball_sub ball)).comp site (contDiffAt_fst.comp site gc)⟩
  let ray := fun angle : ℝ => normalPoint pole (normal pole) angle
  have rayZero : ray 0 = pole := by simp [ray, normalPoint]
  have rayCont : Continuous ray := by dsimp [ray, normalPoint]; fun_prop
  have along : (physicalHeight ∘ ray) =ᶠ[𝓝 (0 : ℝ)] id := by
    have small : ∀ᶠ angle in 𝓝 (0 : ℝ), |angle| < tube := continuous_abs.continuousAt.eventually
      (gt_mem_nhds (by simpa using data.pos : |(0 : ℝ)| < tube))
    filter_upwards [small, rayCont.continuousAt (opened.mem_nhds (rayZero.symm ▸ poleMem))] with angle short inside
    obtain ⟨ball, width, repr⟩ := rep _ inside (data.norm_normalPoint member angle)
    exact (data.uniq _ (chart.chart.mem (chart.ball_sub ball)) _ member _ _ width short repr.symm).2
  have rawZero : raw 0 = 0 := by change physicalHeight pole = 0; simpa only [Function.comp_apply, rayZero, id_eq] using along.eq_of_nhds
  let path := fun angle : ℝ => ((0 : Vec 5), factor * Real.sin angle)
  have pathZero : path 0 = 0 := by simp [path]
  have pathEq : (embed ∘ path) =ᶠ[𝓝 (0 : ℝ)] ray := by
    have positive := Real.continuous_cos.continuousAt.eventually (lt_mem_nhds (by norm_num : 0 < Real.cos 0))
    filter_upwards [positive] with angle pos
    apply (targetCoords dim).injective
    change targetCoords dim (sectionPoint axis (0, factor * Real.sin angle)) = targetCoords dim
      (Real.cos angle • pole + Real.sin angle • normal pole)
    rw [section_blocks, map_add, map_smul, map_smul, pole_blocks, normBlocks]
    have eqn : √(1 - ‖(0 : Vec 5)‖^2 - (factor * Real.sin angle)^2) = Real.cos angle := by
      rw [show 1 - ‖(0 : Vec 5)‖ ^ 2 - (factor * Real.sin angle) ^ 2 = (Real.cos angle)^2 by
        rw [norm_zero, mul_pow, signSq]; nlinarith only [Real.sin_sq_add_cos_sq angle], Real.sqrt_sq pos.le]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at eqn
    simp [eqn, Prod.smul_mk, Prod.mk_add_mk, mul_comm]
  have pathJet : HasDerivAt path (0,factor) 0 := by
    simpa [path] using (hasDerivAt_const (0 : ℝ) (0 : Vec 5)).prodMk ((Real.hasDerivAt_sin 0).const_mul factor)
  have rawSmooth := (regAt 0 diskNear.self_of_nhds poleMem).1
  have atPath : HasFDerivAt raw (fderiv ℝ raw 0) (path 0) := pathZero.symm ▸ (rawSmooth.differentiableAt (by simp)).hasFDerivAt
  have compDer := atPath.comp_hasDerivAt 0 pathJet
  have compEq : (raw ∘ path) =ᶠ[𝓝 (0 : ℝ)] id := (pathEq.fun_comp physicalHeight).trans along
  have deri : fderiv ℝ raw 0 (0,factor) = 1 := compDer.unique ((hasDerivAt_id 0).congr_of_eventuallyEq compEq)
  refine ⟨tube, data.pos, factor, sign, height, foot, by simp [height, rawZero], ?_, ?_⟩
  · have eqn := ((rawSmooth.differentiableAt (by simp)).hasFDerivAt.const_smul factor).fderiv
    change fderiv ℝ (factor • raw) 0 (0,1) = 1
    rw [eqn, smul_apply, ← map_smul]
    simpa using deri
  · filter_upwards [diskNear, near] with site small inside
    have sphere := section_unit unit small.le
    obtain ⟨ball, width, repr⟩ := rep _ inside sphere
    have footMem := chart.chart.mem (chart.ball_sub ball)
    obtain ⟨heightReg, footReg⟩ := regAt site small inside
    refine ⟨heightReg.const_smul factor, footReg, footMem, ?_⟩
    intro offset short
    constructor
    · rintro ⟨point, ⟨pos, hit, eqn⟩, subEq⟩
      have same := data.uniq _ footMem _ hit _ _ width (short pos hit) (repr.symm.trans (eqn.trans subEq).symm)
      exact congrArg (factor * ·) (same.2.trans (congrArg offset same.1.symm))
    · intro eqn
      have value : raw site = offset (foot site) := mul_left_cancel₀ nonzero eqn
      refine ⟨⟨embed site,mem_sphere_zero_iff_norm.mpr sphere⟩, ⟨_,footMem,?_⟩, rfl⟩
      exact (congrArg (normalPoint (foot site) (normal (foot site))) value.symm).trans repr.symm

end Cartan.BindingScalarTubeEquation
