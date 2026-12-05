import Cartan.Lib.FoldedAxialRowCoordinates

noncomputable section

open Set Function Filter
open scoped ContDiff Topology

namespace Cartan.FoldedCompactAxialInverse

open Folded FoldedCenterPreparation FoldedSquareInverse FoldedSmoothSquareInverse FoldedAxialRowCoordinates

def source (data : MovingData) (rows : BandRows) (axis label : ℝ) :=
  sourceAt (roundSection data rows) (axis ^ 2, label)

theorem source_chamber (data : MovingData) (rows : BandRows) (axis label : ℝ) :
    source data rows axis label = sourceAt (roundSection data rows) (axis ^ 2, chamberLabel label) := by
  unfold source sourceAt
  apply congrArg sInf
  ext radial
  apply and_congr_right
  intro hr
  rw [← modelSquare_eq data rows hr, modelSquare_chamber data rows hr]

theorem source_unique {data : MovingData} {rows : BandRows} (buffer : SectionBuffer (roundSection data rows))
    {axis label radial : ℝ} (axBound : axis ^ 2 ≤ 1) (inside : radial ∈ Icc (0 : ℝ) 1)
    (value : modelSquare data rows radial label = axis ^ 2) : source data rows axis label = radial := by
  rw [source_chamber]
  exact inf_square_eq buffer (chamberLabel_signed label) ⟨sq_nonneg _, axBound⟩ inside
    ((modelSquare_chamber data rows inside label).symm.trans value)

theorem source_facts {data : MovingData} {rows : BandRows} (buffer : SectionBuffer (roundSection data rows))
    {axis : ℝ} (axBound : axis ^ 2 < 1) (label : ℝ) :
    let radial := source data rows axis label
    radial ∈ Ioc (0 : ℝ) 1 ∧ modelSquare data rows radial label = axis ^ 2 := by
  obtain ⟨radial, ⟨inside, value⟩, _⟩ := existsUnique_square buffer (chamberLabel_signed label) ⟨sq_nonneg axis, axBound.le⟩
  have modelValue := (modelSquare_chamber data rows inside label).trans value
  dsimp only
  rw [source_unique buffer axBound.le inside modelValue]
  refine ⟨⟨lt_of_le_of_ne inside.1 ?_, inside.2⟩, modelValue⟩
  rintro rfl
  have atZero := (buffer.radial _ (chamberLabel_signed label)).1
  simp only [axialSquare, atZero, one_pow] at value
  linarith

theorem source_even (data : MovingData) (rows : BandRows) (axis label : ℝ) :
    source data rows (-axis) label = source data rows axis label := by simp only [source, neg_sq]

theorem source_smooth {data : MovingData} {param : ℝ} (tube : BufferedTube data param) (rows : BandRows)
    (cap : SmoothCapRows (fittedRows data param) rows) (buffer : SectionBuffer (roundSection data rows))
    {axis : ℝ} (bound : axis ^ 2 < 1) (label : ℝ) : ContDiffAt ℝ ∞ (uncurry (source data rows)) (axis, label) := by
  let base := (axis, label)
  let radial := source data rows axis label
  let site := (base, radial)
  have ⟨inside, value⟩ := source_facts buffer bound label
  let residual := fun arg : (ℝ × ℝ) × ℝ => modelSquare data rows arg.2 arg.1.2 - arg.1.1 ^ 2
  have scaleSmooth := axialFactor_smooth tube rows cap inside label
  have joint : ContDiffAt ℝ ∞ (uncurry (modelSquare data rows)) (radial, label) :=
    (contDiffAt_const.sub contDiffAt_fst).mul (scaleSmooth.pow 2)
  have hres : ContDiffAt ℝ ∞ residual site := (joint.comp site
    (contDiffAt_snd.prodMk (contDiffAt_snd.comp site contDiffAt_fst))).sub ((contDiffAt_fst.comp site contDiffAt_fst).pow 2)
  let partialMap := fderiv ℝ residual site ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ
  have partialDeriv : HasFDerivAt (fun arg => residual (base, arg)) partialMap radial :=
    (hres.differentiableAt (by simp)).hasFDerivAt.comp radial (hasFDerivAt_prodMk_right base radial)
  have hrcc : radial ∈ Icc (0 : ℝ) 1 := ⟨inside.1.le, inside.2⟩
  have agree : EqOn (fun arg => modelSquare data rows arg label) (axialSquare (roundSection data rows) (chamberLabel label))
      (Icc 0 1) := fun _ hm => modelSquare_chamber data rows hm label
  have desc := (derivWithin_congr agree (agree hrcc)).trans_lt
    ((buffer.radial _ (chamberLabel_signed label)).2.2.2 radial hrcc)
  have hd : DifferentiableAt ℝ (fun arg => modelSquare data rows arg label) radial :=
    (joint.differentiableAt (by simp)).comp (f := fun arg : ℝ => (arg, label)) radial
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) radial label).differentiableAt
  rw [hd.derivWithin (uniqueDiffOn_Icc_zero_one _ hrcc)] at desc
  have negative : deriv (fun arg => residual (base, arg)) radial < 0 := by
    change deriv (fun arg => modelSquare data rows arg label - axis ^ 2) radial < 0
    rwa [deriv_sub_const]
  have he := partialDeriv.differentiableAt.hasDerivAt.hasFDerivAt_equiv negative.ne
  have inv : partialMap.IsInvertible := ⟨_, he.unique partialDeriv⟩
  let branch := hres.implicitFunction (by simp) inv
  have hb : branch base = radial := hres.implicitFunction_apply_self (by simp) inv
  have smoothBranch : ContDiffAt ℝ ∞ branch base := hres.contDiffAt_implicitFunction (by simp) inv
  have nearPos : ∀ᶠ p in 𝓝 base, 0 < branch p := smoothBranch.continuousAt.eventually_mem
    (Ioi_mem_nhds (hb.symm ▸ inside.1))
  have continuousFactor : ContinuousAt (fun p : ℝ × ℝ => axialFactor data rows (branch p) p.2) base := by
    apply (ContinuousAt.comp (g := uncurry (axialFactor data rows)) (f := fun p : ℝ × ℝ => (branch p, p.2)) _
      (smoothBranch.continuousAt.prodMk continuousAt_snd))
    simpa only [hb] using scaleSmooth.continuousAt
  have scalePos : 0 < axialFactor data rows (branch base) base.2 := hb.symm ▸ axialFactor_positive tube rows cap buffer inside label
  have nearScale := continuousFactor.eventually_mem (Ioi_mem_nhds scalePos)
  have nearAxis : ∀ᶠ p : ℝ × ℝ in 𝓝 base, p.1 ^ 2 < 1 := (isOpen_lt (continuous_fst.pow 2) continuous_const).mem_nhds bound
  apply smoothBranch.congr_of_eventuallyEq
  filter_upwards [nearPos, nearScale, nearAxis, hres.eventually_apply_implicitFunction (by simp) inv] with p positive factor limit eq
  change modelSquare data rows (branch p) p.2 - p.1 ^ 2 = modelSquare data rows radial label - axis ^ 2 at eq
  have equal : modelSquare data rows (branch p) p.2 = p.1 ^ 2 := by linarith only [eq, value]
  have branchLe : branch p ≤ 1 := by
    have hn := equal.symm ▸ sq_nonneg p.1
    change 0 ≤ (1 - branch p) * axialFactor data rows (branch p) p.2 ^ 2 at hn
    exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_right (sq_pos_of_pos factor)).mp hn)
  exact source_unique buffer limit.le ⟨positive.le, branchLe⟩ equal

end Cartan.FoldedCompactAxialInverse
