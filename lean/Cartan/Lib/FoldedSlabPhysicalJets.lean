import Cartan.Lib.FoldedClosedPhysicalTrace
import Cartan.Lib.FoldedHessianMeridianJet

noncomputable section

open Set Filter Function Topology
open scoped InnerProductSpace ContDiff

namespace Cartan.FoldedSlabPhysicalJets

open Folded FoldedHessianMeridianJet FoldedMeridianCofactor FoldedPhysicalTraceFrame

theorem frame_of_derivative (points : Field (Vec 4)) (site : Site)
    (diff : DifferentiableAt ℝ (uncurry points) site) (unit : ∀ arg : Site, ‖uncurry points arg‖ = 1)
    (inj : Injective (fderiv ℝ (uncurry points) site)) :
    (metric points site).det ≠ 0 ∧ areaNormal (points site.1 site.2)
        (derivAxis 0 points site.1 site.2) (derivAxis 1 points site.1 site.2) ≠ 0 := by
  let lin := fderiv ℝ (uncurry points) site
  let base := points site.1 site.2
  let first := derivAxis 0 points site.1 site.2
  let second := derivAxis 1 points site.1 site.2
  have left := (diff.hasFDerivAt.comp site.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) site.1 site.2)).hasDerivAt
  have right := (diff.hasFDerivAt.comp site.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) site.1 site.2)).hasDerivAt
  have hl : first = lin (1,0) := left.deriv
  have hr : second = lin (0,1) := right.deriv
  have indep : LinearIndependent ℝ (![first,second] : Fin 2 → Vec 4) := by
    apply Fintype.linearIndependent_iff.mpr
    intro coeff vanish index
    rw [Fin.sum_univ_two] at vanish
    change coeff 0 • first + coeff 1 • second = 0 at vanish
    rw [hl,hr,← map_smul,← map_smul,← map_add,← lin.map_zero] at vanish
    have eqn : (coeff 0,coeff 1) = (0 : Site) := by simpa using inj vanish
    fin_cases index
    · exact congrArg Prod.fst eqn
    · exact congrArg Prod.snd eqn
  have det := Matrix.det_gram_ne_zero_iff_linearIndependent.mpr indep
  have same : metric points site = Matrix.gram ℝ ![first,second] := by
    ext row col; fin_cases row <;> fin_cases col <;> rfl
  have perp {curve : ℝ → Vec 4} {time : ℝ} (reg : DifferentiableAt ℝ curve time) (hu : ∀ arg, ‖curve arg‖ = 1) :
      ⟪curve time,deriv curve time⟫_ℝ = 0 := by
    have eqn : (fun arg => ⟪curve arg,curve arg⟫_ℝ) = fun _ => (1 : ℝ) :=
      funext fun arg => by rw [real_inner_self_eq_norm_sq,hu,one_pow]
    have hd := deriv_inner_apply ℝ reg reg
    rw [eqn,deriv_const,real_inner_comm (curve time) (deriv curve time)] at hd
    linarith
  have pfirst : ⟪base,first⟫_ℝ = 0 := perp left.differentiableAt (fun arg => unit (arg,site.2))
  have psecond : ⟪base,second⟫_ℝ = 0 := perp right.differentiableAt (fun arg => unit (site.1,arg))
  have bu : ‖base‖ = 1 := unit site
  refine ⟨same ▸ det, fun zero => det ?_⟩
  have sq := area_sq base first second
  rw [show areaNormal base first second = 0 from zero,norm_zero,zero_pow (by decide : 2 ≠ 0)] at sq
  rw [Matrix.det_fin_two]
  rw [Matrix.det_fin_three] at sq
  simp only [Matrix.gram_apply,Matrix.cons_val,real_inner_self_eq_norm_sq,bu,one_pow,pfirst,psecond,
    zero_mul,one_mul,add_zero,sub_zero] at sq ⊢
  linarith only [sq]

variable {Base : Type*} [NormedAddCommGroup Base] [NormedSpace ℝ Base]

theorem trace_frame_joint {field : Base × Site → Vec 4} {site : Base × Site}
    (smooth : ContDiffAt ℝ 2 field site) (unit : ∀ pos : Site, ‖field (site.1,pos)‖ = 1)
    (rank : Injective (fderiv ℝ (fun pos : Site => field (site.1,pos)) site.2)) :
    ContDiffAt ℝ 1 (fun arg : Base × Site => compactNormal (fiberField field arg.1) arg.2.1 arg.2.2) site ∧
    ContinuousAt (fun arg : Base × Site => meridianTrace (fiberField field arg.1) arg.2) site := by
  let tangent := fun (index : Fin 2) (arg : Base × Site) => derivAxis index (fiberField field arg.1) arg.2.1 arg.2.2
  have regular (index : Fin 2) : ContDiffAt ℝ 1 (tangent index) site := axis_joint (order := 1) index smooth
  have diff : DifferentiableAt ℝ (uncurry (fiberField field site.1)) site.2 :=
    (smooth.differentiableAt (by decide)).comp (f := fun pos : Site => (site.1,pos)) site.2 ((differentiableAt_const _).prodMk differentiableAt_id)
  obtain ⟨det,nz⟩ := frame_of_derivative (fiberField field site.1) site.2 diff unit rank
  let normal := fun arg : Base × Site => compactNormal (fiberField field arg.1) arg.2.1 arg.2.2
  have area : ContDiffAt ℝ 1 (fun arg => areaNormal (field arg) (tangent 0 arg) (tangent 1 arg)) site := by
    let combined := fun arg : Base × Site => (field arg,tangent 0 arg,tangent 1 arg)
    have universal : ContDiffAt ℝ ∞ (fun arg : Vec 4 × Vec 4 × Vec 4 => areaNormal arg.1 arg.2.1 arg.2.2) (combined site) :=
      area_smooth (by fun_prop) (by fun_prop) (by fun_prop)
    exact (universal.of_le (by simp)).comp (f := combined) site ((smooth.of_le (by decide)).prodMk ((regular 0).prodMk (regular 1)))
  have normalReg : ContDiffAt ℝ 1 normal site := SquareRoundSpatialModel.direction_regular area nz
  refine ⟨normalReg, ?_⟩
  have inverse (row col : Fin 2) : ContDiffAt ℝ 1 (fun arg : Base × Site => (metric (fiberField field arg.1) arg.2)⁻¹ row col) site :=
    Angular.contDiffAt_coordinateInv (fun i j => (regular i).inner ℝ (regular j)) det row col
  unfold meridianTrace Matrix.trace Matrix.diag
  apply ContDiffAt.continuousAt (𝕜 := ℝ) (n := 0)
  apply ContDiffAt.sum
  intro index _
  simp only [Matrix.mul_apply]
  apply ContDiffAt.sum
  intro slot _
  exact ((inverse index slot).of_le (by decide)).mul ((axis_joint (field := tangent index) (order := 0) slot (regular index)).inner ℝ (normalReg.of_le (by decide)))

theorem gap_joint {Space : Type*} [NormedAddCommGroup Space] [NormedSpace ℝ Space]
    {field : Space → Vec 4} {site : Space} {order : WithTop ℕ∞} (smooth : ContDiffAt ℝ order field site) (index : Fin 3) :
    ContDiffAt ℝ order (fun arg => gap (field arg).ofLp index) site := by
  have slots := (contDiffAt_piLp 2).1 smooth
  fin_cases index
  · exact slots 0
  · exact (slots 0).add (contDiffAt_const.mul (slots 1))
  · exact (slots 0).sub (contDiffAt_const.mul (slots 1))

end Cartan.FoldedSlabPhysicalJets
