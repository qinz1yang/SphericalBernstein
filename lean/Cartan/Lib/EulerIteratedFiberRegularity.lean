import Mathlib.Analysis.Calculus.ContDiff.Comp

open scoped ContDiff

namespace Cartan.EulerIteratedFiberRegularity

theorem iteratedFiber_contDiffAt {Base Fiber Target : Type*}
    [NormedAddCommGroup Base] [NormedSpace ℝ Base]
    [NormedAddCommGroup Fiber] [NormedSpace ℝ Fiber]
    [NormedAddCommGroup Target] [NormedSpace ℝ Target]
    {func : Base × Fiber → Target} {site : Base × Fiber}
    (smooth : ContDiffAt ℝ ∞ func site) (order : ℕ) :
    ContDiffAt ℝ ∞ (fun arg : Base × Fiber =>
      iteratedFDeriv ℝ order (fun fiber => func (arg.1, fiber)) arg.2) site := by
  induction order with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ Fiber Target).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp
      site smooth
  | succ order previous =>
    let insert := fun pair : (Base × Fiber) × Fiber => (pair.1.1, pair.2)
    have insertReg : ContDiff ℝ ∞ insert := contDiff_fst.fst.prodMk contDiff_snd
    have partialReg := (previous.comp (f := insert) (site, site.2) insertReg.contDiffAt).fderiv
      (f := fun (arg : Base × Fiber) => iteratedFDeriv ℝ order (fun fiber => func (arg.1, fiber)))
      (g := (Prod.snd : Base × Fiber → Fiber)) (m := ∞) contDiffAt_snd (by simp)
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (order + 1) => Fiber) Target).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp
      site partialReg

end Cartan.EulerIteratedFiberRegularity
