import Cartan.Lib.FoldedAngularReflectionLaw
import Cartan.Lib.FoldedLocalTraceSplice

noncomputable section

open Set Filter Function
open scoped ContDiff InnerProductSpace Topology

namespace Cartan.FoldedSignedTraceQuotient

open Folded FoldedCenterPreparation FoldedTraceMotion FoldedTraceReflectionLaw FoldedClosedPhysicalTrace
open FoldedClosedAngularGaps FoldedClosedVolumeRatio FoldedPhysicalTraceFrame FoldedSignedAxialSlice
open FoldedAngularReflectionLaw FoldedPhysicalParallelCoordinates FoldedSignedParallelCoordinates
open FoldedAngularSpliceAssembly FoldedLocalTraceSplice

def unclosedRatio (data : MovingData) (rows : BandRows) (p : Parameter) :=
  meridianStretch (signedAngular data rows) p * ∏ i : Fin 3, rawGap data rows i p / rawGap data rows i (p.1,p.2.1,0)

def regularValue (data : MovingData) (rows : BandRows) (param : ℝ) (dim : ℕ) (p : Parameter) :=
  (physicalGeometry dim (physical data rows param) (sourceBetaSigned data rows p.1 p.2.1) p.2.1).trace / unclosedRatio data rows p

def extendedValue (data : MovingData) (rows : BandRows) (param : ℝ) (dim : ℕ) (p : Parameter) :=
  closedTrace data rows param dim (p.1,p.2.1) / closedRatio data rows p

theorem ratio_agrees (data : MovingData) (rows : BandRows) {p : Parameter} (outside : p.2.1 ≠ wallLabel) :
    closedRatio data rows p = unclosedRatio data rows p := by
  apply congrArg (meridianStretch (signedAngular data rows) p * ·)
  apply Finset.prod_congr rfl
  intro i _
  by_cases eq : i = 2
  · subst i
    rw [dividedGap_interior data rows outside, dividedGap_interior data rows (p := (p.1,p.2.1,0)) outside]
    exact div_div_div_cancel_right₀ (sub_ne_zero.mpr outside.symm) _ _
  · simp [dividedGap, eq]

theorem value_agrees {data : MovingData} {param : ℝ} (positive : 0 < param) (tube : BufferedTube data param) (rows : BandRows)
    (cap : SmoothCapRows (fittedRows data param) rows) (buffer : SectionBuffer (roundSection data rows))
    (dim : ℕ) {p : Parameter} (bound : p.1 ^ 2 < 1) (ax : p.1 ≠ 0) (wall : p.2.1 ≠ wallLabel) :
    extendedValue data rows param dim p = regularValue data rows param dim p :=
  congrArg₂ (· / ·) (closedTrace_eq positive tube rows cap buffer dim bound ax wall) (ratio_agrees data rows wall)

theorem value_smooth {data : MovingData} {param : ℝ} (positive : 0 < param) (tube : BufferedTube data param) (rows : BandRows)
    (cap : SmoothCapRows (fittedRows data param) rows) (buffer : SectionBuffer (roundSection data rows))
    (dim : ℕ) {p : Parameter} (bound : p.1 ^ 2 < 1) (inLabel : p.2.1 ∈ Icc (0 : ℝ) wallLabel) (height : |p.2.2| ≤ 1 / 2 ^ 18) :
    ContDiffAt ℝ ∞ (extendedValue data rows param dim) p := by
  have trace := closedTrace_smooth positive tube rows cap buffer dim (point := (p.1,p.2.1)) bound inLabel
  have hj := closedRatio_facts tube rows cap buffer bound inLabel height
  exact (trace.comp (f := fun q : Parameter => (q.1,q.2.1)) p (contDiffAt_fst.prodMk (contDiffAt_fst.comp _ contDiffAt_snd))).div hj.2 hj.1.ne'

theorem angularCurvature_image (motion : Mirror) {orig next : ℝ → Vec 3} (eq : ∀ z, next (motion.label z) = transform motion (orig z)) (z : ℝ) :
    ⟪deriv (deriv next) (motion.label z), FoldedMeridianFrenet.normal next (motion.label z)⟫_ℝ / ‖deriv next (motion.label z)‖ ^ 2 =
    motion.sign * (⟪deriv (deriv orig) z, FoldedMeridianFrenet.normal orig z⟫_ℝ / ‖deriv orig z‖ ^ 2) := by
  have first := label_deriv motion (weight := 1) (next := next) (orig := orig) (fun z => (eq z).trans (one_smul ℝ _).symm)
  simp only [mul_one] at first
  have second := label_deriv motion first z
  rw [← sq, rate_unit, one_smul] at second
  rw [second, first, normal_image motion eq, real_inner_smul_right, three_inner, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    rate_unit, one_mul, three_norm, mul_div_assoc]

theorem gap_product_image (motion : Mirror) (parallel foot : Vec 3) :
    (∏ i : Fin 3, sliceGap (transform motion parallel) i / sliceGap (transform motion foot) i) =
    ∏ i : Fin 3, sliceGap parallel i / sliceGap foot i := by
  have gap3 (v : Vec 3) (i : Fin 3) : sliceGap (transform motion v) i = gap (motion.linear (liftLinear v)).ofLp i := by fin_cases i <;> rfl
  simp only [gap3, gap_entry, Fin.prod_univ_three]
  have same (v : Vec 3) (i : Fin 3) : gap (liftLinear v).ofLp i = sliceGap v i := by fin_cases i <;> rfl
  cases motion <;> simp [same, Equiv.swap_apply_def, mul_div_mul_left] <;> ring_nf <;> simp

theorem ratio_image {data : MovingData} {param : ℝ} (positive : 0 < param) (tube : BufferedTube data param) (rows : BandRows)
    (cap : SmoothCapRows (fittedRows data param) rows) (buffer : SectionBuffer (roundSection data rows))
    (motion : Mirror) {p : Parameter} (bound : p.1 ^ 2 < 1) : unclosedRatio data rows (action motion p) = unclosedRatio data rows p := by
  let points := signedAngular data rows
  have curv := angularCurvature_image motion (angular_image positive tube rows cap buffer motion bound) p.2.1
  change curvature points (axisImage motion p.1) (motion.label p.2.1) = motion.sign * curvature points p.1 p.2.1 at curv
  have hz := parallel_image positive tube rows cap buffer motion (p := (p.1,p.2.1,0)) bound
  simp only [action, mul_zero] at hz
  have par := parallel_image positive tube rows cap buffer motion bound
  have str : meridianStretch points (action motion p) = meridianStretch points p := by
    simp only [meridianStretch, action, curv]
    cases motion <;> simp [Mirror.sign]
  unfold unclosedRatio
  apply congrArg₂ (· * ·) str
  simp only [rawGap, par]
  simp only [action, hz]
  exact gap_product_image _ _ _

theorem value_image {data : MovingData} {param : ℝ} (positive : 0 < param) (tube : BufferedTube data param) (rows : BandRows)
    (cap : SmoothCapRows (fittedRows data param) rows) (buffer : SectionBuffer (roundSection data rows))
    (dim : ℕ) (motion : Mirror) {p : Parameter} (bound : p.1 ^ 2 < 1) :
    regularValue data rows param dim (action motion p) = motion.sign * regularValue data rows param dim p := by
  simp only [regularValue, ratio_image positive tube rows cap buffer motion bound]
  simp only [action, beta_image, round_trace_covariant, mul_div_assoc]

def testParam {param scale : ℝ} (test : AnnulusTest param scale) : Parameter :=
  (timeAxis test.val.1,test.val.2)

theorem test_bounds {param scale : ℝ} (test : AnnulusTest param scale) :
    (testParam test).1 ≠ 0 ∧ (testParam test).1 ^ 2 < 1 ∧ (testParam test).2.1 ≠ wallLabel :=
  ⟨(Real.sqrt_pos.mpr (FoldedSquareInverse.logSquare_mem _).1).ne',
    (timeAxis_sq _).trans_lt (FoldedSquareInverse.logSquare_mem _).2, test.property.1.2.ne⟩

theorem tested_value {data : MovingData} {param scale : ℝ} (positive : 0 < param) (tube : BufferedTube data param) (rows : BandRows)
    (cap : SmoothCapRows (fittedRows data param) rows) (buffer : SectionBuffer (roundSection data rows)) (dim : ℕ) (test : AnnulusTest param scale) :
    regularValue data rows param dim (testParam test) = testTrace dim (roundSection data rows) test := by
  rcases test with ⟨⟨t,z,h⟩, inside,hb,rad⟩
  have beta := sourceBeta_branch tube rows cap buffer ((timeAxis_sq t).trans_lt (FoldedSquareInverse.logSquare_mem _).2) z
  dsimp only at beta
  rw [if_pos (show 0 ≤ timeAxis t from Real.sqrt_nonneg _)] at beta
  have bs : sourceBetaSigned data rows (timeAxis t) z = sectionBeta (roundSection data rows) t z := by
    rw [beta, FoldedCompactAxialInverse.source, timeAxis_sq]; rfl
  have hr := (ratio_agrees data rows (p := (timeAxis t,z,h)) inside.2.ne).symm.trans (closedRatio_eq buffer param t z h inside)
  change (physicalGeometry dim _ (sourceBetaSigned data rows (timeAxis t) z) z).trace / unclosedRatio data rows (timeAxis t,z,h) = _
  rw [bs, hr]
  rfl

end Cartan.FoldedSignedTraceQuotient
