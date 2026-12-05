import Cartan.Lib.PhysicalDivergenceJets

noncomputable section

open Filter InnerProductSpace Set
open scoped ContDiff Topology

namespace Cartan.DivergenceJets

variable {dim : ℕ} {domain : Set (Space dim)}
  {firstBound buffer lower upper : ℝ} {bounds : ℕ → ℝ}
  {flux : Jet dim → Space dim} {source : Jet dim → ℝ} {graph : Space dim → ℝ}

abbrev axis (index : Fin dim) : Space dim := EuclideanSpace.single index 1

def directionalSlope (graph : Space dim → ℝ) (direction point : Space dim) : ℝ :=
  fderiv ℝ graph point direction

def horizontalFlux (flux : Jet dim → Space dim) (graph : Space dim → ℝ)
    (direction point : Space dim) : Space dim :=
  fderiv ℝ flux (firstJet graph point) (direction, directionalSlope graph direction point, 0)

def linearizedForcing (flux : Jet dim → Space dim) (source : Jet dim → ℝ)
    (graph : Space dim → ℝ) (direction point : Space dim) : Space dim :=
  source (firstJet graph point) • direction - horizontalFlux flux graph direction point

def fieldDivergence (field : Space dim → Space dim) (point : Space dim) : ℝ :=
  ∑ index : Fin dim, (fderiv ℝ field point (axis index)) index

theorem firstJet_mem_jetTube {point : Space dim} (member : point ∈ domain) (margin : 0 < buffer) :
    firstJet graph point ∈ jetTube domain graph buffer :=
  ⟨member, point, member, by simpa using margin⟩

theorem norm_fderiv_eq_norm_gradient (point : Space dim) :
    ‖fderiv ℝ graph point‖ = ‖gradient graph point‖ :=
  ((toDual ℝ (Space dim)).symm.norm_map _).symm

theorem ControlledEquation.first_order_bounds
    (control : ControlledEquation domain firstBound buffer lower upper bounds flux source graph)
    {point : Space dim} (member : point ∈ domain) :
    ‖iteratedFDeriv ℝ 0 graph point‖ ≤ firstBound ∧
    ‖iteratedFDeriv ℝ 1 graph point‖ ≤ firstBound := by
  rw [norm_iteratedFDeriv_zero, norm_iteratedFDeriv_one, norm_fderiv_eq_norm_gradient]
  exact ⟨control.height point member, control.slope point member⟩

theorem contDiffAt_firstJet {point : Space dim} {order : ℕ∞ω}
    (regular : ContDiffAt ℝ (order + 1) graph point) :
    ContDiffAt ℝ order (firstJet graph) point := by
  have gradRegular : ContDiffAt ℝ order (gradient graph) point :=
    (toDual ℝ (Space dim)).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp point
      regular.fderiv_right_succ
  exact contDiffAt_id.prodMk ((regular.of_le (by exact le_self_add)).prodMk gradRegular)

theorem fderiv_gradient_apply {point : Space dim} (regular : ContDiffAt ℝ 2 graph point)
    (direction : Space dim) :
    fderiv ℝ (gradient graph) point direction = gradient (directionalSlope graph direction) point := by
  let dualInv : (Space dim →L[ℝ] ℝ) →L[ℝ] Space dim :=
    (toDual ℝ (Space dim)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have derivRegular : DifferentiableAt ℝ (fderiv ℝ graph) point :=
    (regular.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  have gradDeriv := dualInv.hasFDerivAt.comp point derivRegular.hasFDerivAt
  have evalDeriv := (ContinuousLinearMap.apply ℝ ℝ direction).hasFDerivAt.comp point
    derivRegular.hasFDerivAt
  change fderiv ℝ (dualInv ∘ fderiv ℝ graph) point direction =
    dualInv (fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ direction) ∘ fderiv ℝ graph) point)
  rw [gradDeriv.fderiv, evalDeriv.fderiv]
  apply congrArg dualInv
  ext vector
  exact (regular.isSymmSndFDerivAt (by simp)).eq direction vector

theorem slopeDerivative_apply {jet : Jet dim} (regular : DifferentiableAt ℝ flux jet)
    (vector : Space dim) : slopeDerivative flux jet vector = fderiv ℝ flux jet (0, 0, vector) := by
  have slopeMap := (hasFDerivAt_const jet.1 jet.2.2 (𝕜 := ℝ)).prodMk
    ((hasFDerivAt_const jet.2.1 jet.2.2 (𝕜 := ℝ)).prodMk (hasFDerivAt_id jet.2.2))
  exact congrArg (fun deriv : Space dim →L[ℝ] Space dim => deriv vector)
    (regular.hasFDerivAt.comp jet.2.2 slopeMap).fderiv

theorem fderiv_flux_firstJet {point : Space dim} (regular : ContDiffAt ℝ 2 graph point)
    (fluxRegular : DifferentiableAt ℝ flux (firstJet graph point)) (direction : Space dim) :
    fderiv ℝ (flux ∘ firstJet graph) point direction = horizontalFlux flux graph direction point +
      slopeDerivative flux (firstJet graph point) (gradient (directionalSlope graph direction) point) := by
  have gradRegular : DifferentiableAt ℝ (gradient graph) point :=
    (toDual ℝ (Space dim)).symm.toContinuousLinearEquiv.differentiableAt.comp point
      ((regular.fderiv_right (m := 1) (by decide)).differentiableAt (by decide))
  have jetDeriv := (hasFDerivAt_id point (𝕜 := ℝ)).prodMk
    (((regular.differentiableAt (by decide)).hasFDerivAt).prodMk gradRegular.hasFDerivAt)
  rw [(fluxRegular.hasFDerivAt.comp point jetDeriv).fderiv,
    slopeDerivative_apply fluxRegular, ← fderiv_gradient_apply regular]
  unfold horizontalFlux directionalSlope
  rw [← map_add]
  simp

theorem ControlledEquation.linearizedForcing_bound
    (control : ControlledEquation domain firstBound buffer lower upper bounds flux source graph)
    (margin : 0 < buffer) {point : Space dim} (member : point ∈ domain)
    {direction : Space dim} (unit : ‖direction‖ ≤ 1) :
    ‖linearizedForcing flux source graph direction point‖ ≤
      bounds 0 + bounds 1 * max 1 firstBound := by
  have inTube := firstJet_mem_jetTube (graph := graph) member margin
  have sourceNorm := (control.derivatives 0 _ inTube).2
  rw [norm_iteratedFDeriv_zero] at sourceNorm
  have fluxNorm := (control.derivatives 1 _ inTube).1
  rw [norm_iteratedFDeriv_one] at fluxNorm
  have slopeNorm : ‖directionalSlope graph direction point‖ ≤ firstBound := by
    calc
      _ ≤ ‖fderiv ℝ graph point‖ * ‖direction‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖fderiv ℝ graph point‖ := mul_le_of_le_one_right (norm_nonneg _) unit
      _ ≤ firstBound := (norm_fderiv_eq_norm_gradient point).trans_le (control.slope _ member)
  have argNorm : ‖(direction, directionalSlope graph direction point, (0 : Space dim))‖ ≤
      max 1 firstBound := by
    simp only [Prod.norm_def, norm_zero, max_le_iff]
    exact ⟨unit.trans (le_max_left ..), slopeNorm.trans (le_max_right ..),
      zero_le_one.trans (le_max_left ..)⟩
  calc
    _ ≤ ‖source (firstJet graph point) • direction‖ + ‖horizontalFlux flux graph direction point‖ :=
      norm_sub_le ..
    _ ≤ bounds 0 + bounds 1 * max 1 firstBound := by
      apply add_le_add
      · rw [norm_smul]
        exact (mul_le_of_le_one_right (norm_nonneg _) unit).trans sourceNorm
      · exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul fluxNorm argNorm (norm_nonneg _) ((norm_nonneg _).trans fluxNorm))

end Cartan.DivergenceJets
