import Cartan.Lib.PatchHausdorffInjectiveArea
import Cartan.Lib.PatchHausdorffGramDensity
import Cartan.Lib.AngularAreaRegularity
import Cartan.Lib.CompactParameterHessian

noncomputable section

open Set Filter MeasureTheory Topology
open scoped ContDiff InnerProductSpace

namespace Cartan.ShortGraphChartJets

abbrev Jet (amb : ℕ) := ℝ × (Vec amb →L[ℝ] ℝ)

def jet {amb : ℕ} (field : Vec amb → ℝ) (point : Vec amb) : Jet amb := (field point, fderiv ℝ field point)

theorem jet_regular {amb : ℕ} {field : Vec amb → ℝ} (hs : ContDiff ℝ 2 field) : ContDiff ℝ 1 (jet field) :=
  (hs.of_le (by decide)).prodMk (hs.fderiv_right le_rfl)

theorem jet_affine {amb : ℕ} {base test : Vec amb → ℝ} (hb : ContDiff ℝ 2 base) (ht : ContDiff ℝ 2 test)
    (step : ℝ) (point : Vec amb) : jet (base + step • test) point = jet base point + step • jet test point := by
  refine Prod.ext ?_ ?_
  · rfl
  change fderiv ℝ (fun point => base point + step • test point) point = _
  exact (((hb.differentiable (by decide) point).hasFDerivAt).add
    (((ht.differentiable (by decide) point).hasFDerivAt).const_smul step)).fderiv

theorem normDet_regular {dim amb : ℕ} {linear : Vec dim →L[ℝ] Vec amb} (rank : Function.Injective linear) :
    ContDiffAt ℝ 1 (fun op : Vec dim →L[ℝ] Vec amb => op.normDet) linear := by
  let basis := EuclideanSpace.basisFun (Fin dim) ℝ
  let gram := fun op : Vec dim →L[ℝ] Vec amb => Matrix.gram ℝ (fun index => op (basis index))
  have square (op : Vec dim →L[ℝ] Vec amb) : op.normDet ^ 2 = (gram op).det :=
    LinearMap.normDet_sq_eq_det_gram op.toLinearMap basis
  have hn : linear.normDet ≠ 0 := fun hz => (LinearMap.normDet_eq_zero_iff_ker_ne_bot.mp hz) (LinearMap.ker_eq_bot.mpr rank)
  have hg : ContDiffAt ℝ 1 (fun op => (gram op).det) linear := by
    apply Angular.contDiffAt_coordinateDet
    intro row col
    exact (contDiffAt_id.clm_apply contDiffAt_const).inner ℝ (contDiffAt_id.clm_apply contDiffAt_const)
  apply (hg.sqrt (by rw [← square]; exact pow_ne_zero _ hn)).congr_of_eventuallyEq
  exact .of_forall fun op => by change op.normDet = √(gram op).det; rw [← square, Real.sqrt_sq op.normDet_nonneg]

variable {dim amb : ℕ} (position : Vec dim → Vec amb) (ray : Vec dim × ℝ → Vec amb)

def tangent (arg : Vec dim × Jet amb) : Vec dim →L[ℝ] Vec amb :=
  (fderiv ℝ ray (arg.1, arg.2.1)).comp ((ContinuousLinearMap.id ℝ (Vec dim)).prod
    (arg.2.2.comp (fderiv ℝ position arg.1)))

def density (arg : Vec dim × Jet amb) := (tangent position ray arg).normDet

theorem tangent_regular (hp : ContDiff ℝ 2 position) (hr : ContDiff ℝ 2 ray) : ContDiff ℝ 1 (tangent position ray) := by
  let left := ContinuousLinearMap.inl ℝ (Vec dim) ℝ
  let right := ContinuousLinearMap.inr ℝ (Vec dim) ℝ
  have liftEq (arg : Vec dim × Jet amb) : (ContinuousLinearMap.id ℝ (Vec dim)).prod
      (arg.2.2.comp (fderiv ℝ position arg.1)) = left + right.comp (arg.2.2.comp (fderiv ℝ position arg.1)) := by
    ext vector <;> simp [left, right]
  unfold tangent
  simp_rw [liftEq]
  exact ((hr.fderiv_right le_rfl).comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).clm_comp
    (contDiff_const.add (contDiff_const.clm_comp ((contDiff_snd.comp contDiff_snd).clm_comp
      ((hp.fderiv_right le_rfl).comp contDiff_fst))))

theorem density_regular (hp : ContDiff ℝ 2 position) (hr : ContDiff ℝ 2 ray) {arg : Vec dim × Jet amb}
    (rank : Function.Injective (tangent position ray arg)) : ContDiffAt ℝ 1 (density position ray) arg :=
  (normDet_regular rank).comp arg (tangent_regular position ray hp hr).contDiffAt

def graph (field : Vec amb → ℝ) (point : Vec dim) := ray (point, field (position point))

theorem graph_derivative (hp : ContDiff ℝ 2 position) (hr : ContDiff ℝ 2 ray) {field : Vec amb → ℝ}
    (hf : ContDiff ℝ 2 field) (point : Vec dim) : HasFDerivAt (graph position ray field)
      (tangent position ray (point, jet field (position point))) point :=
  ((hr.differentiable (by decide) _).hasFDerivAt).comp point ((hasFDerivAt_id _).prodMk
    (((hf.differentiable (by decide) _).hasFDerivAt).comp point ((hp.differentiable (by decide) _).hasFDerivAt)))

end Cartan.ShortGraphChartJets
