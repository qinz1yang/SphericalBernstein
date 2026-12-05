import Cartan.Lib.GaussianSectionDivergence
import Cartan.Lib.QuasilinearHessianRegularity

noncomputable section

open Set InnerProductSpace
open scoped ContDiff InnerProductSpace Matrix

namespace Cartan.RoundJacobiKernelRegularity

open Round
open DivergenceJets (Jet firstJet LocalHolder)

theorem smooth_of_jacobi {size amb : ℕ} (dimension : 1 ≤ size)
    {surface : Set (Space amb)} {chart normals : Space size → Space amb} {domain : Set (Space size)}
    (param : ParametrizesOn surface chart domain) (normalReg : ContDiffOn ℝ ∞ normals domain)
    {weight height : Space size → ℝ} (weightReg : ContDiffOn ℝ ∞ weight domain)
    {exponent : ℝ} (expPos : 0 < exponent) (expLt : exponent < 1)
    (initial : LocalHolder 2 exponent height domain)
    (equation : ∀ point ∈ domain, jacobi chart point (normals point) height = weight point * height point) :
    ContDiffOn ℝ ∞ height domain := by
  let inverse := fun point => (metric chart point)⁻¹
  let curvature := fun point => shape chart point (normals point)
  let potential := fun point => (curvature point * curvature point).trace + (size : ℝ)
  let connection := fun point row col => tangentCoeffs chart point (second chart point row col)
  let jetDomain : Set (Jet size) := Prod.fst ⁻¹' domain
  let source := fun jet : Jet size => (weight jet.1 - potential jet.1) * jet.2.1 +
    ∑ row, ∑ col, inverse jet.1 row col *
      ∑ index, connection jet.1 row col index * ⟪jet.2.2, axis index⟫_ℝ
  have chartAt (point) (member : point ∈ domain) := param.2.1.contDiffAt (param.1.mem_nhds member)
  have detPos (point) (member : point ∈ domain) := Angular.metric_det_pos (param.2.2.1 point member)
  have inverseReg (point) (member : point ∈ domain) (row col : Fin size) :
      ContDiffAt ℝ ∞ (fun loc => inverse loc row col) point :=
    contDiffAt_infty.mpr fun order => GaussianSection.contDiffAt_metric_inv_entry
      (m := order) ((chartAt point member).of_le (by simp)) (detPos point member) row col
  have secondReg (point) (member : point ∈ domain) (row col : Fin size) :
      ContDiffAt ℝ ∞ (fun loc => second chart loc row col) point := by
    have column : ContDiffAt ℝ ∞ (fun loc => first chart loc col) point :=
      ((chartAt point member).fderiv_right (by simp)).clm_apply contDiffAt_const
    exact (column.fderiv_right (by simp)).clm_apply contDiffAt_const
  have connectionReg (point) (member : point ∈ domain) (row col index : Fin size) :
      ContDiffAt ℝ ∞ (fun loc => connection loc row col index) point :=
    contDiffAt_infty.mpr fun order => GaussianSection.contDiffAt_tangentCoeffs (m := order)
      ((chartAt point member).of_le (by simp)) ((secondReg point member row col).of_le (by simp))
      (detPos point member) index
  have shapeReg (point) (member : point ∈ domain) (row col : Fin size) :
      ContDiffAt ℝ ∞ (fun loc => curvature loc row col) point := by
    simp only [curvature, shape, Matrix.mul_apply]
    apply ContDiffAt.sum (s := Finset.univ)
    intro index _
    exact (inverseReg point member row index).mul ((secondReg point member index col).inner ℝ
      (normalReg.contDiffAt (param.1.mem_nhds member)))
  have potentialReg (point) (member : point ∈ domain) : ContDiffAt ℝ ∞ potential point := by
    simp only [potential, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    apply ContDiffAt.add _ contDiffAt_const
    apply ContDiffAt.sum (s := Finset.univ)
    intro row _
    exact ContDiffAt.sum (s := Finset.univ) fun col _ =>
      (shapeReg point member row col).mul (shapeReg point member col row)
  apply QuasilinearHessianRegularity.smooth_of_jet_equation (jetDomain := jetDomain)
    (matrix := fun jet => inverse jet.1) (source := source) dimension param.1
    (param.1.preimage continuous_fst) expPos expLt initial (fun _ member => member)
  · intro row col jet member
    exact ((inverseReg jet.1 member row col).comp jet contDiffAt_fst).contDiffWithinAt
  · intro jet member
    have valueReg : ContDiffAt ℝ ∞ (fun data : Jet size => data.2.1) jet := contDiffAt_fst.comp jet contDiffAt_snd
    have slopeReg : ContDiffAt ℝ ∞ (fun data : Jet size => data.2.2) jet := contDiffAt_snd.comp jet contDiffAt_snd
    apply ContDiffAt.contDiffWithinAt
    dsimp only [source]
    apply ContDiffAt.add
    · exact (((weightReg.contDiffAt (param.1.mem_nhds member)).sub (potentialReg jet.1 member)).comp jet
        contDiffAt_fst).mul valueReg
    · apply ContDiffAt.sum (s := Finset.univ)
      intro row _
      apply ContDiffAt.sum (s := Finset.univ)
      intro col _
      apply ((inverseReg jet.1 member row col).comp jet contDiffAt_fst).mul
      exact ContDiffAt.sum (s := Finset.univ) fun index _ =>
        ((connectionReg jet.1 member row col index).comp jet contDiffAt_fst).mul (slopeReg.inner ℝ contDiffAt_const)
  · intro point member
    have gram : (metric chart point).PosSemidef := Matrix.posSemidef_gram ℝ (first chart point)
    exact (gram.posDef_iff_det_ne_zero.mpr (detPos point member).ne').inv
  · intro point member
    have localized := equation point member
    have coordinates (index : Fin size) : ⟪gradient height point, axis index⟫_ℝ = first height point index :=
      inner_gradient_left ..
    simp only [jacobi, laplace, mul_sub, Finset.sum_sub_distrib] at localized
    simp only [source, firstJet, inverse, potential, curvature, connection, coordinates]
    linarith only [localized]

end Cartan.RoundJacobiKernelRegularity
