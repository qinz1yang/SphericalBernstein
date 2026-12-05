import Cartan.Lib.CylinderInteriorPartialJets
import Cartan.Lib.ShortMeridianFrame

noncomputable section

open Filter Topology
open scoped InnerProductSpace

namespace Cartan.FoldedContactFrameCalculus

variable {Space : Type*} [NormedAddCommGroup Space] [NormedSpace ℝ Space]

def axisVector (axis : Fin 2) : ℝ × ℝ := if axis = 0 then (1,0) else (0,1)

theorem partial_eq {field : Field Space} {site : ℝ × ℝ}
    (smooth : DifferentiableAt ℝ (Function.uncurry field) site) (axis : Fin 2) :
    derivAxis axis field site.1 site.2 = fderiv ℝ (Function.uncurry field) site (axisVector axis) := by
  by_cases h : axis = 0
  · exact (by simpa only [derivAxis, axisVector, ite_eq_left h, Function.comp_def, Function.uncurry] using
      (smooth.hasFDerivAt.comp_hasDerivAt site.1 ((hasDerivAt_id' _).prodMk
        (hasDerivAt_const site.1 site.2))).deriv)
  · exact (by simpa only [derivAxis, axisVector, ite_eq_right h, Function.comp_def, Function.uncurry] using
      (smooth.hasFDerivAt.comp_hasDerivAt site.2 ((hasDerivAt_const site.2 site.1).prodMk
        (hasDerivAt_id' site.2))).deriv)

theorem mixed_eq {field : Field Space} {site : ℝ × ℝ} (first second : Fin 2)
    (smooth : ContDiffAt ℝ 2 (Function.uncurry field) site) :
    derivAxis first (derivAxis second field) site.1 site.2 = derivAxis second (derivAxis first field) site.1 site.2 := by
  let func := Function.uncurry field
  have deriv2 (row col : Fin 2) : derivAxis row (derivAxis col field) site.1 site.2 =
      fderiv ℝ (fderiv ℝ func) site (axisVector row) (axisVector col) := by
    have one : ContDiffAt ℝ 1 (Function.uncurry (derivAxis col field)) site :=
      CylinderInteriorPartialJets.axis_regular col smooth
    have germ : Function.uncurry (derivAxis col field) =ᶠ[𝓝 site] fun arg => fderiv ℝ func arg (axisVector col) := by
      filter_upwards [smooth.eventually (by decide)] with pos hs using partial_eq (hs.differentiableAt (by decide)) col
    rw [partial_eq (one.differentiableAt one_ne_zero) row, germ.fderiv_eq]
    have diff := (smooth.fderiv_right_succ (n := 1)).differentiableAt one_ne_zero
    exact congrArg (fun differential : (ℝ × ℝ) →L[ℝ] Space => differential (axisVector row))
      (((ContinuousLinearMap.apply ℝ Space (axisVector col)).hasFDerivAt.comp site diff.hasFDerivAt).fderiv)
  rw [deriv2, deriv2]
  exact (smooth.isSymmSndFDerivAt (by simp)).eq _ _

theorem inner_partial {left right : Field (Vec 3)} {site : ℝ × ℝ}
    (hl : DifferentiableAt ℝ (Function.uncurry left) site) (hr : DifferentiableAt ℝ (Function.uncurry right) site)
    (axis : Fin 2) : derivAxis axis (fun time label => ⟪left time label, right time label⟫_ℝ) site.1 site.2 =
      ⟪left site.1 site.2, derivAxis axis right site.1 site.2⟫_ℝ +
      ⟪derivAxis axis left site.1 site.2, right site.1 site.2⟫_ℝ := by
  fin_cases axis
  · have hd (field : Field (Vec 3)) (diff : DifferentiableAt ℝ (Function.uncurry field) site) :
        DifferentiableAt ℝ (fun arg => field arg site.2) site.1 :=
      diff.comp (f := fun arg : ℝ => (arg,site.2)) site.1 (by fun_prop)
    exact (((hd _ hl).hasDerivAt.inner ℝ (hd _ hr).hasDerivAt).deriv)
  · have hd (field : Field (Vec 3)) (diff : DifferentiableAt ℝ (Function.uncurry field) site) :
        DifferentiableAt ℝ (field site.1) site.2 :=
      diff.comp (f := fun arg : ℝ => (site.1,arg)) site.2 (by fun_prop)
    exact (((hd _ hl).hasDerivAt.inner ℝ (hd _ hr).hasDerivAt).deriv)

theorem inner_partial_const {left right : Field (Vec 3)} {site : ℝ × ℝ} {value : ℝ}
    (hl : DifferentiableAt ℝ (Function.uncurry left) site) (hr : DifferentiableAt ℝ (Function.uncurry right) site)
    (fixed : ∀ᶠ arg in 𝓝 site, ⟪left arg.1 arg.2, right arg.1 arg.2⟫_ℝ = value)
    (axis : Fin 2) : ⟪left site.1 site.2, derivAxis axis right site.1 site.2⟫_ℝ +
      ⟪derivAxis axis left site.1 site.2, right site.1 site.2⟫_ℝ = 0 := by
  rw [← inner_partial hl hr]
  fin_cases axis
  · have line : ContinuousAt (fun x : ℝ => (x,site.2)) site.1 := by fun_prop
    have eqn : (fun x => ⟪left x site.2, right x site.2⟫_ℝ) =ᶠ[𝓝 site.1] fun _ => value := line.tendsto fixed
    exact eqn.deriv_eq.trans (deriv_const ..)
  · have line : ContinuousAt (fun z : ℝ => (site.1,z)) site.2 := by fun_prop
    have eqn : (fun z => ⟪left site.1 z, right site.1 z⟫_ℝ) =ᶠ[𝓝 site.2] fun _ => value := line.tendsto fixed
    exact eqn.deriv_eq.trans (deriv_const ..)

theorem unit_partial {field : Field (Vec 3)} {site : ℝ × ℝ}
    (diff : DifferentiableAt ℝ (Function.uncurry field) site) (unit : ∀ᶠ arg in 𝓝 site, ‖field arg.1 arg.2‖ = 1)
    (axis : Fin 2) : ⟪field site.1 site.2, derivAxis axis field site.1 site.2⟫_ℝ = 0 := by
  have fixed : ∀ᶠ arg in 𝓝 site, ⟪field arg.1 arg.2, field arg.1 arg.2⟫_ℝ = 1 := by
    filter_upwards [unit] with arg ha; simp [ha]
  have eqn := inner_partial_const diff diff fixed axis
  rw [real_inner_comm (field site.1 site.2) (derivAxis axis field site.1 site.2)] at eqn
  linarith only [eqn]

theorem normal_perps (point vel : Vec 3) : ⟪point, direction (crossVec point vel)⟫_ℝ = 0 ∧
    ⟪vel, direction (crossVec point vel)⟫_ℝ = 0 := by
  have dot (first second : Vec 3) : ⟪first, second⟫_ℝ = first.ofLp ⬝ᵥ second.ofLp := by
    rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  constructor <;> simp [direction, dot, crossVec, dot_cross_self, dot_self_cross]

theorem cross_norm {point vel : Vec 3} (unit : ‖point‖ = 1) (orth : ⟪point, vel⟫_ℝ = 0) :
    ‖crossVec point vel‖ = ‖vel‖ := by
  have dot (first second : Vec 3) : first.ofLp ⬝ᵥ second.ofLp = ⟪first, second⟫_ℝ := by
    rw [real_inner_comm second first, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  have eqn := cross_dot_cross point.ofLp vel.ofLp point.ofLp vel.ofLp
  change (crossVec point vel).ofLp ⬝ᵥ (crossVec point vel).ofLp = _ at eqn
  simp only [dot, real_inner_self_eq_norm_sq, unit, orth, one_pow, one_mul, zero_mul, sub_zero] at eqn
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp eqn

theorem frame_expand (point normal along vec : Vec 3) (hp : ‖point‖ = 1) (hn : ‖normal‖ = 1)
    (he : ‖along‖ = 1) (pn : ⟪point, normal⟫_ℝ = 0) (pe : ⟪point, along⟫_ℝ = 0)
    (ne : ⟪normal, along⟫_ℝ = 0) : vec = ⟪point, vec⟫_ℝ • point + ⟪normal, vec⟫_ℝ • normal + ⟪along, vec⟫_ℝ • along := by
  let axes := ![point,normal,along]
  have orth : Orthonormal ℝ axes := by
    rw [orthonormal_iff_ite]
    intro row col
    fin_cases row <;> fin_cases col <;> simp [axes, hp, hn, he, pn, pe, ne,
      (real_inner_comm point normal).trans pn, (real_inner_comm point along).trans pe,
      (real_inner_comm normal along).trans ne]
  have card : Fintype.card (Fin 3) = Module.finrank ℝ (Vec 3) := by simp [Vec]
  let basis := basisOfOrthonormalOfCardEqFinrank orth card
  have idBasis : (basis : Fin 3 → Vec 3) = axes := coe_basisOfOrthonormalOfCardEqFinrank _ _
  have hon : Orthonormal ℝ basis := idBasis.symm ▸ orth
  have result := (basis.toOrthonormalBasis hon).sum_repr' vec
  simpa [Module.Basis.coe_toOrthonormalBasis, idBasis, Fin.sum_univ_three, axes, add_assoc] using result.symm

end Cartan.FoldedContactFrameCalculus
