import Cartan.Lib.NormalGraphElliptic
import Cartan.Lib.AngularAreaRegularity
import Cartan.Lib.PhysicalDivergenceJets

noncomputable section

open Set Filter Topology
open scoped ContDiff InnerProductSpace Matrix

namespace Cartan.NormalGraphAffineJetCoefficients

open Round NormalTube
open DivergenceJets (Jet firstJet)

variable {dim amb : ℕ}

def affine (jet : Jet dim) (coord : Space dim) : ℝ :=
  jet.2.1 + ⟪jet.2.2, coord - jet.1⟫_ℝ

def coefficient (chart normal : Space dim → Space amb) (jet : Jet dim) : Square dim :=
  graphSymbol chart normal (affine jet) jet.1

def flatTrace (chart normal : Space dim → Space amb) (jet : Jet dim) : ℝ :=
  graphTrace chart normal (affine jet) jet.1

theorem affine_smooth (jet : Jet dim) : ContDiff ℝ ∞ (affine jet) :=
  contDiff_const.add (contDiff_const.inner ℝ (contDiff_id.sub contDiff_const))

theorem affine_derivative (jet : Jet dim) (point : Space dim) :
    fderiv ℝ (affine jet) point = innerSL ℝ jet.2.2 := by
  change fderiv ℝ (fun coord => jet.2.1 + (innerSL ℝ jet.2.2) (coord - jet.1)) point = _
  rw [fderiv_const_add, fderiv_comp_sub, ContinuousLinearMap.fderiv]

theorem trace_decomposition {chart normal : Space dim → Space amb} {height : Space dim → ℝ}
    {point : Space dim} (chartReg : ContDiffAt ℝ 2 chart point) (normalReg : ContDiffAt ℝ 2 normal point)
    (heightReg : ContDiffAt ℝ 2 height point) :
    graphTrace chart normal height point - flatTrace chart normal (firstJet height point) =
      ∑ row, ∑ col, coefficient chart normal (firstJet height point) row col * second height point row col := by
  let jet := firstJet height point
  have same : height point = affine jet point := by simp [affine, jet, firstJet]
  have deriv : fderiv ℝ height point = fderiv ℝ (affine jet) point := by
    rw [affine_derivative]; ext vector; exact (inner_gradient_left ..).symm
  have reg := ((affine_smooth jet).of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)).contDiffAt (x := point)
  have difference := graphTrace_sub chartReg normalReg heightReg reg same deriv
  rw [graphSymbol_congr chartReg normalReg heightReg reg same deriv] at difference
  have zero (row col : Fin dim) : second (affine jet) point row col = 0 := by
    simp [second, first, affine_derivative]
  change graphTrace chart normal height point - graphTrace chart normal (affine jet) point =
    ∑ row, ∑ col, graphSymbol chart normal (affine jet) point row col * second height point row col
  simpa only [zero, sub_zero] using difference

private theorem regular_first {Parameter Target : Type} [NormedAddCommGroup Parameter] [NormedSpace ℝ Parameter]
    [NormedAddCommGroup Target] [NormedSpace ℝ Target] {field : Parameter → Space dim → Target}
    {atPair : Parameter × Space dim} (regular : ContDiffAt ℝ ∞ (Function.uncurry field) atPair) (index : Fin dim) :
    ContDiffAt ℝ ∞ (fun pair : Parameter × Space dim => first (field pair.1) pair.2 index) atPair := by
  let lift := fun args : (Parameter × Space dim) × Space dim => (args.1.1, args.2)
  have liftReg : ContDiff ℝ ∞ lift := (contDiff_fst.comp contDiff_fst).prodMk contDiff_snd
  have joint := regular.comp (atPair, atPair.2) (liftReg.contDiffAt (x := (atPair, atPair.2)))
  exact (joint.fderiv (f := fun pair : Parameter × Space dim => field pair.1) (g := Prod.snd)
    contDiffAt_snd (by simp)).clm_apply contDiffAt_const

theorem coefficients_smooth {chart normal : Space dim → Space amb} {jet : Jet dim} (dimension : 0 < dim)
    (chartReg : ContDiffAt ℝ ∞ chart jet.1) (normalReg : ContDiffAt ℝ ∞ normal jet.1)
    (positive : (coefficient chart normal jet).PosDef) :
    (∀ row col, ContDiffAt ℝ ∞ (fun data => coefficient chart normal data row col) jet) ∧
      ContDiffAt ℝ ∞ (flatTrace chart normal) jet := by
  let family := fun data : Jet dim => graphChart chart normal (affine data)
  let gram := fun data : Jet dim => metric (family data) data.1
  let ray := fun data : Jet dim => normalDirection (chart data.1) (normal data.1) (affine data data.1)
  let projected := fun data : Jet dim => ray data - tangentPart (family data) data.1 (ray data)
  let upward := fun data : Jet dim => graphNormal chart normal (affine data) data.1
  let index : Fin dim := ⟨0, dimension⟩
  have pos : 0 < coefficient chart normal jet index index := positive.diag_pos
  have gramUnit : IsUnit (gram jet).det := by
    by_contra h
    change 0 < ⟪upward jet, ray jet⟫_ℝ * (gram jet)⁻¹ index index at pos
    simp [Matrix.nonsing_inv_apply_not_isUnit _ h] at pos
  have transverse : projected jet ≠ 0 := by
    intro zero
    change 0 < ⟪‖projected jet‖⁻¹ • projected jet, ray jet⟫_ℝ * (gram jet)⁻¹ index index at pos
    simp [zero] at pos
  let site := fun data : Jet dim => (data, data.1)
  have siteReg : ContDiff ℝ ∞ site := contDiff_id.prodMk contDiff_fst
  have chartJoint := chartReg.comp (site jet) contDiffAt_snd
  have normalJoint := normalReg.comp (site jet) contDiffAt_snd
  have affineJoint : ContDiff ℝ ∞ (Function.uncurry (@affine dim)) := by
    exact ((contDiff_fst.comp contDiff_snd).comp contDiff_fst).add
      ((((contDiff_snd.comp contDiff_snd).comp contDiff_fst)).inner ℝ (contDiff_snd.sub (contDiff_fst.comp contDiff_fst)))
  have heightJoint := affineJoint.contDiffAt (x := site jet)
  have familyReg : ContDiffAt ℝ ∞ (Function.uncurry family) (site jet) :=
    (heightJoint.cos.smul chartJoint).add (heightJoint.sin.smul normalJoint)
  have firstReg (row : Fin dim) : ContDiffAt ℝ ∞ (fun data => first (family data) data.1 row) jet :=
    (regular_first familyReg row).comp jet siteReg.contDiffAt
  have secondReg (row col : Fin dim) : ContDiffAt ℝ ∞ (fun data => second (family data) data.1 row col) jet :=
    (regular_first (field := fun data coord => first (family data) coord col)
      (regular_first familyReg col) row).comp jet siteReg.contDiffAt
  have gramReg (row col : Fin dim) : ContDiffAt ℝ ∞ (fun data => gram data row col) jet :=
    (firstReg row).inner ℝ (firstReg col)
  have invReg := Angular.contDiffAt_coordinateInv gramReg (isUnit_iff_ne_zero.mp gramUnit)
  have heightReg := heightJoint.comp jet siteReg.contDiffAt
  have rayReg : ContDiffAt ℝ ∞ ray jet := (heightReg.sin.neg.smul (chartReg.comp jet contDiffAt_fst)).add
    (heightReg.cos.smul (normalReg.comp jet contDiffAt_fst))
  have projectedReg : ContDiffAt ℝ ∞ projected jet := by
    apply rayReg.sub
    apply ContDiffAt.sum; intro row _
    exact (ContDiffAt.sum (s := Finset.univ) fun col _ => (invReg row col).mul ((firstReg col).inner ℝ rayReg)).smul (firstReg row)
  have upReg : ContDiffAt ℝ ∞ upward jet :=
    ((projectedReg.norm ℝ transverse).inv (norm_ne_zero_iff.mpr transverse)).smul projectedReg
  refine ⟨fun row col => (upReg.inner ℝ rayReg).mul (invReg row col), ?_⟩
  change ContDiffAt ℝ ∞ (fun data => ∑ row, ∑ col, (gram data)⁻¹ row col *
    ⟪second (family data) data.1 col row, upward data⟫_ℝ) jet
  apply ContDiffAt.sum; intro row _
  exact ContDiffAt.sum (s := Finset.univ) fun col _ => (invReg row col).mul ((secondReg col row).inner ℝ upReg)

end Cartan.NormalGraphAffineJetCoefficients
