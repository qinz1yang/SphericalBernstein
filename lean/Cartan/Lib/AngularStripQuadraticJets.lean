import Cartan.Lib.AngularContactMetric
import Cartan.Lib.SignedStripBarrierCalculus

noncomputable section

open scoped ContDiff Topology

namespace Cartan.AngularCylinder.Contact

variable {size : ℕ} {a : Point size → ℝ} {x : Point size}

theorem grad_differentiable (ha : ContDiffAt ℝ ∞ a x) : DifferentiableAt ℝ (grad a) x := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ a) x := ha.fderiv_right (by norm_num)
  have hu : ContDiffAt ℝ ∞ (Function.uncurry (fun (p : Point size) (y : Vector size) =>
      a (p.1,y))) (x,x.2) :=
    ha.comp (x,x.2) (f := fun q : Point size × Vector size => (q.1.1,q.2)) (by fun_prop)
  have hs : ContDiffAt ℝ 1 (fun p : Point size => fderiv ℝ (fun y => a (p.1,y)) p.2) x :=
    hu.fderiv (g := Prod.snd) (by fun_prop) (by norm_num)
  have hg : DifferentiableAt ℝ (fun p : Point size => gradient (fun y => a (p.1,y)) p.2) x :=
    (InnerProductSpace.toDual ℝ (Vector size)).symm.differentiable.differentiableAt.comp x
      (hs.differentiableAt (by decide))
  have ht := hd.differentiableAt (by decide)
  have hy : DifferentiableAt ℝ (fun p : Point size => p.2) x := differentiableAt_snd
  exact (ht.clm_apply (differentiableAt_const (timeAxis size))).prodMk (hg.sub ((hy.inner ℝ hg).smul hy))

theorem quadratic_grad (ha : DifferentiableAt ℝ a x) (c sign t : ℝ) :
    grad (stripQuadraticTest a c sign t) x =
      sign • grad a x + (2*t*(x.1-c)) • timeAxis size := by
  have hj := (ha.hasFDerivAt.const_smul sign).fun_add
    ((((hasFDerivAt_fst (𝕜 := ℝ) (p := x)).sub_const c).pow 2).const_smul t)
  have ht : fderiv ℝ (stripQuadraticTest a c sign t) x (timeAxis size) =
      sign * fderiv ℝ a x (timeAxis size) + 2*t*(x.1-c) := by
    rw [show fderiv ℝ (stripQuadraticTest a c sign t) x = _ from hj.fderiv]
    simp [timeAxis] <;> ring
  have hv := ha.comp x.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) x.1 x.2).differentiableAt
  have hy := (hv.hasFDerivAt.const_smul sign).add_const (t*(x.1-c)^2)
  have hs : gradient (fun y => stripQuadraticTest a c sign t (x.1,y)) x.2 =
      sign • gradient (fun y => a (x.1,y)) x.2 := by
    unfold gradient
    rw [show fderiv ℝ (fun y => stripQuadraticTest a c sign t (x.1,y)) x.2 = _ from hy.fderiv]
    simp
    rfl
  unfold grad
  change tangent x (fderiv ℝ _ x (timeAxis size), _) = _
  rw [ht, hs]
  rw [← tan_smul, ← tan_time x, ← tan_smul, ← tan_add]
  congr 1
  ext1 <;> simp [timeAxis]

theorem quadratic_hessian {graph : LevelGraph size} (hx : x ∈ graph.tube) (c sign t : ℝ)
    (u v : Point size) : hessian (stripQuadraticTest graph.distance c sign t) x u v =
      sign * hessian graph.distance x u v + 2*t*u.1*v.1 := by
  have hs := graph.smooth_distance.contDiffAt (graph.tube_open.mem_nhds hx)
  have hloc : grad (stripQuadraticTest graph.distance c sign t) =ᶠ[𝓝 x]
      (fun y => sign • grad graph.distance y + (2*t*(y.1-c)) • timeAxis size) := by
    filter_upwards [graph.tube_open.mem_nhds hx] with y hy
    exact quadratic_grad ((graph.smooth_distance.contDiffAt (graph.tube_open.mem_nhds hy)).differentiableAt
      (by simp)) c sign t
  have hr := (((hasFDerivAt_fst (𝕜 := ℝ) (p := x)).sub_const c).const_smul (2*t)).smul_const
    (timeAxis size)
  have hj := (((grad_differentiable hs).hasFDerivAt.const_smul sign).fun_add hr).congr_of_eventuallyEq hloc
  unfold hessian
  rw [hj.fderiv]
  simp [ContinuousLinearMap.smulRight_apply, tangent, pairing, real_inner_smul_left] <;> ring

end Cartan.AngularCylinder.Contact
