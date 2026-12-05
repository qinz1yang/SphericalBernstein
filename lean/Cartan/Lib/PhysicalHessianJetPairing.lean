import Cartan.Lib.PhysicalHessianFiberBlocks
import Cartan.Lib.SchauderSupportedJetDerivative

noncomputable section

open Set Filter InnerProductSpace
open scoped InnerProductSpace ContDiff Topology

namespace Cartan.PhysicalHessianJetPairing

open DivergenceJets PhysicalHessianFiberBlocks SchauderSupportedJetDerivative

variable {dim : ℕ}

def rise (dim : ℕ) : Jet dim := (0, 1, 0)

def side (dim : ℕ) : Vec dim →L[ℝ] Jet dim :=
  (0 : Vec dim →L[ℝ] Vec dim).prod ((0 : Vec dim →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ _))

private def slopeVector (dim : ℕ) : (Jet dim →L[ℝ] ℝ) →L[ℝ] Vec dim :=
  (toDual ℝ (Vec dim)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((ContinuousLinearMap.compL ℝ (Vec dim) (Jet dim) ℝ).flip (side dim))

private theorem slopeVector_inner (form : Jet dim →L[ℝ] ℝ) (vector : Vec dim) :
    ⟪slopeVector dim form, vector⟫_ℝ = form (side dim vector) :=
  DFunLike.congr_fun ((toDual ℝ (Vec dim)).apply_symm_apply (form.comp (side dim))) vector

theorem heightPart_eq {Target : Type} [NormedAddCommGroup Target] [NormedSpace ℝ Target]
    {func : Jet dim → Target} {jet : Jet dim} (regular : DifferentiableAt ℝ func jet) :
    heightPart func jet = fderiv ℝ func jet (rise dim) := by
  have line : HasDerivAt (fun height : ℝ => (jet.1, height, jet.2.2)) (rise dim) jet.2.1 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _))
  exact ((regular.hasFDerivAt.comp_hasDerivAt jet.2.1 line).deriv : _)

theorem slopePart_eq {Target : Type} [NormedAddCommGroup Target] [NormedSpace ℝ Target]
    {func : Jet dim → Target} {jet : Jet dim} (regular : DifferentiableAt ℝ func jet) :
    slopePart func jet = (fderiv ℝ func jet).comp (side dim) := by
  have linear : HasFDerivAt (fun vec : Vec dim => (jet.1, jet.2.1, vec)) (side dim) jet.2.2 :=
    (hasFDerivAt_const _ _).prodMk ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))
  exact (regular.hasFDerivAt.comp jet.2.2 linear).fderiv

theorem bilinear_blocks {domain : Set (Jet dim)} (openDomain : IsOpen domain)
    {func : Jet dim → ℝ} (reg : ContDiffOn ℝ 2 func domain) {jet : Jet dim} (member : jet ∈ domain)
    (first second : ℝ) (left right : Vec dim) :
    fderiv ℝ (fderiv ℝ func) jet (0, first, left) (0, second, right) =
      ⟪slopePart (slopeGrad func) jet left, right⟫_ℝ +
      heightPart (heightPart func) jet * first * second +
      first * ⟪heightPart (slopeGrad func) jet, right⟫_ℝ + second * ⟪heightPart (slopeGrad func) jet, left⟫_ℝ := by
  let hess := fderiv ℝ (fderiv ℝ func) jet
  have localReg := reg.contDiffAt (openDomain.mem_nhds member)
  have diff := ((localReg.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)).hasFDerivAt
  have vertical : HasFDerivAt (fun pos : Jet dim => heightPart func pos) ((ContinuousLinearMap.apply ℝ ℝ (rise dim)).comp hess) jet := by
    apply ((ContinuousLinearMap.apply ℝ ℝ (rise dim)).hasFDerivAt.comp jet diff).congr_of_eventuallyEq
    filter_upwards [openDomain.mem_nhds member] with pos posMem
    exact heightPart_eq ((reg.contDiffAt (openDomain.mem_nhds posMem)).differentiableAt (by decide))
  have horizontal : HasFDerivAt (fun pos : Jet dim => slopeGrad func pos) ((slopeVector dim).comp hess) jet := by
    apply ((slopeVector dim).hasFDerivAt.comp jet diff).congr_of_eventuallyEq
    filter_upwards [openDomain.mem_nhds member] with pos posMem
    exact congrArg ((toDual ℝ (Vec dim)).symm) (slopePart_eq ((reg.contDiffAt
      (openDomain.mem_nhds posMem)).differentiableAt (by decide)))
  have tt : heightPart (heightPart func) jet = hess (rise dim) (rise dim) := by
    exact (heightPart_eq (jet := jet) vertical.differentiableAt).trans (DFunLike.congr_fun vertical.fderiv (rise dim))
  have tp (vec : Vec dim) : ⟪heightPart (slopeGrad func) jet, vec⟫_ℝ = hess (rise dim) (side dim vec) := by
    have eqn := (heightPart_eq (jet := jet) horizontal.differentiableAt).trans (DFunLike.congr_fun horizontal.fderiv (rise dim))
    rw [eqn]
    exact slopeVector_inner _ _
  have pp : ⟪slopePart (slopeGrad func) jet left, right⟫_ℝ = hess (side dim left) (side dim right) := by
    have eqn := (DFunLike.congr_fun (slopePart_eq (jet := jet) horizontal.differentiableAt) left).trans
      (DFunLike.congr_fun horizontal.fderiv (side dim left))
    rw [eqn]
    exact slopeVector_inner _ _
  have symmetry : hess (side dim left) (rise dim) = hess (rise dim) (side dim left) :=
    (localReg.isSymmSndFDerivAt (by simp)).eq _ _
  have split (scale : ℝ) (vec : Vec dim) : ((0, scale, vec) : Jet dim) = scale • rise dim + side dim vec := by
    simp [rise, side, Prod.smul_mk, Prod.mk_add_mk]
  rw [pp, tt, tp, tp]
  change hess _ _ = _
  rw [split first left, split second right]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, symmetry]
  ring

end Cartan.PhysicalHessianJetPairing
