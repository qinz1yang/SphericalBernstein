import Cartan.Lib.FoldedSquareInverse

noncomputable section

open Set Filter Function
open scoped ContDiff Topology

namespace Cartan.FoldedSmoothSquareInverse

open Folded FoldedCenterPreparation FoldedSquareInverse

def sourceAt (sectionMap : Field (Vec 4)) (point : ℝ × ℝ) : ℝ :=
  sInf {radial ∈ Icc (0 : ℝ) 1 | axialSquare sectionMap point.2 radial = point.1}

theorem sourceAt_smooth {sectionMap : Field (Vec 4)} (buffer : SectionBuffer sectionMap)
    {square label radial : ℝ} (squareIn : square ∈ Ioo (0 : ℝ) 1)
    (labelIn : label ∈ Ioo (-(Real.pi / 6)) (Real.pi / 6)) (radialIn : radial ∈ Ioo (0 : ℝ) 1)
    (value : axialSquare sectionMap label radial = square)
    (smooth : ContDiffAt ℝ ∞ (uncurry (axialSquare sectionMap)) (label, radial)) :
    ContDiffAt ℝ ∞ (sourceAt sectionMap) (square, label) := by
  let base := (square, label)
  let residual := fun pos : (ℝ × ℝ) × ℝ => axialSquare sectionMap pos.1.2 pos.2 - pos.1.1
  have regular : ContDiffAt ℝ ∞ residual (base, radial) :=
    (smooth.comp (base, radial) ((contDiffAt_snd.comp _ contDiffAt_fst).prodMk contDiffAt_snd)).sub
      (contDiffAt_fst.comp _ contDiffAt_fst)
  let linear := fderiv ℝ residual (base, radial) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ
  have partialDeriv : HasFDerivAt (fun arg => residual (base, arg)) linear radial :=
    (regular.differentiableAt (by simp)).hasFDerivAt.comp radial (hasFDerivAt_prodMk_right base radial)
  have descent := (buffer.radial label (Ioo_subset_Icc_self labelIn)).2.2.2 radial (Ioo_subset_Icc_self radialIn)
  change derivWithin (axialSquare sectionMap label) (Icc 0 1) radial < 0 at descent
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds radialIn.1 radialIn.2)] at descent
  have negative : deriv (fun arg => residual (base, arg)) radial < 0 := by
    change deriv (fun arg => axialSquare sectionMap label arg - square) radial < 0
    rwa [deriv_sub_const]
  have he := partialDeriv.differentiableAt.hasDerivAt.hasFDerivAt_equiv negative.ne
  have invertible : linear.IsInvertible := ⟨_, he.unique partialDeriv⟩
  let branch := regular.implicitFunction (by simp) invertible
  have atBase : branch base = radial := regular.implicitFunction_apply_self (by simp) invertible
  have branchSmooth : ContDiffAt ℝ ∞ branch base := regular.contDiffAt_implicitFunction (by simp) invertible
  have nearRadial : ∀ᶠ pos in 𝓝 base, branch pos ∈ Ioo (0 : ℝ) 1 :=
    branchSmooth.continuousAt (isOpen_Ioo.mem_nhds (atBase.symm ▸ radialIn))
  have nearSquare : ∀ᶠ pos in 𝓝 base, pos.1 ∈ Ioo (0 : ℝ) 1 :=
    (isOpen_Ioo.preimage continuous_fst).mem_nhds squareIn
  have nearLabel : ∀ᶠ pos in 𝓝 base, pos.2 ∈ Ioo (-(Real.pi / 6)) (Real.pi / 6) :=
    (isOpen_Ioo.preimage continuous_snd).mem_nhds labelIn
  apply branchSmooth.congr_of_eventuallyEq
  filter_upwards [nearRadial, nearSquare, nearLabel, regular.eventually_apply_implicitFunction (by simp) invertible]
    with pos hr hs hl hres
  change axialSquare sectionMap pos.2 (branch pos) - pos.1 = axialSquare sectionMap label radial - square at hres
  exact inf_square_eq buffer (Ioo_subset_Icc_self hl) (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self hr)
    (by linarith only [value, hres])

theorem sourceAt_facts {sectionMap : Field (Vec 4)} (buffer : SectionBuffer sectionMap)
    {square label : ℝ} (squareIn : square ∈ Ioo (0 : ℝ) 1)
    (labelIn : label ∈ Icc (-(Real.pi / 6)) (Real.pi / 6)) :
    let radial := sourceAt sectionMap (square, label)
    radial ∈ Ioo (0 : ℝ) 1 ∧ axialSquare sectionMap label radial = square := by
  obtain ⟨radial, ⟨inside, value⟩, _⟩ := existsUnique_square buffer labelIn (Ioo_subset_Icc_self squareIn)
  have recover : sourceAt sectionMap (square, label) = radial := inf_square_eq buffer labelIn
    (Ioo_subset_Icc_self squareIn) inside value
  dsimp only
  rw [recover]
  obtain ⟨left, right, _⟩ := buffer.radial label labelIn
  refine ⟨⟨lt_of_le_of_ne inside.1 ?_, lt_of_le_of_ne inside.2 ?_⟩, value⟩
  · rintro rfl
    simp only [axialSquare, left, one_pow] at value
    linarith [squareIn.2]
  · rintro rfl
    simp only [axialSquare, right, zero_pow (by decide : 2 ≠ 0)] at value
    linarith [squareIn.1]

theorem beta_smooth {sectionMap : Field (Vec 4)} (buffer : SectionBuffer sectionMap)
    (time : ℝ) {label : ℝ} (labelIn : label ∈ Ioo (-(Real.pi / 6)) (Real.pi / 6))
    (smooth : ContDiffAt ℝ ∞ (uncurry (axialSquare sectionMap))
      (label, sourceAt sectionMap (logSquare time, label))) :
    ContDiffAt ℝ ∞ (uncurry (sectionBeta sectionMap)) (time, label) := by
  let radial := sourceAt sectionMap (logSquare time, label)
  have ⟨bounds, value⟩ := sourceAt_facts buffer (logSquare_mem time) (Ioo_subset_Icc_self labelIn)
  have hs := sourceAt_smooth buffer (logSquare_mem time) labelIn bounds value smooth
  have hil : ContDiff ℝ ∞ logSquare := by
    unfold logSquare FoldedSlice.targetLevel
    exact ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))).div
      (contDiff_const.add (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))) (fun _ => by positivity)
  have root := hs.sqrt bounds.1.ne'
  have rootLt : √radial < 1 := (Real.sqrt_lt' (by norm_num)).mpr (by simpa using bounds.2)
  have asSmooth := Real.contDiffAt_arcsin (n := ∞) (x := √radial)
    (by linarith [Real.sqrt_nonneg radial]) rootLt.ne
  exact (asSmooth.comp (logSquare time, label) root).comp (time, label)
    ((hil.contDiffAt.comp _ contDiffAt_fst).prodMk contDiffAt_snd)

end Cartan.FoldedSmoothSquareInverse
