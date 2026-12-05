import Cartan.Lib.PhysicalJetLinearization

noncomputable section

open Filter InnerProductSpace Set
open scoped ContDiff Topology

namespace Cartan.DivergenceJets

variable {dim : ℕ} {domain : Set (Space dim)} {firstBound buffer lower upper : ℝ}
  {bounds : ℕ → ℝ} {flux : Jet dim → Space dim} {source : Jet dim → ℝ}
  {graph : Space dim → ℝ} {point : Space dim}

theorem divergence_eq_fieldDivergence (regular : DifferentiableAt ℝ (flux ∘ firstJet graph) point) :
    divergence flux graph point = fieldDivergence (flux ∘ firstJet graph) point := by
  unfold divergence fieldDivergence
  apply Finset.sum_congr rfl
  intro index _
  exact congrArg (fun deriv : Space dim →L[ℝ] ℝ => deriv (axis index))
    (((EuclideanSpace.proj index (𝕜 := ℝ)).hasFDerivAt.comp point regular.hasFDerivAt).fderiv)

theorem fderiv_fieldDivergence {field : Space dim → Space dim}
    (regular : ContDiffAt ℝ 2 field point) (direction : Space dim) :
    fderiv ℝ (fieldDivergence field) point direction =
      fieldDivergence (fun pos => fderiv ℝ field pos direction) point := by
  have second := (regular.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  have component (index : Fin dim) := (EuclideanSpace.proj index (𝕜 := ℝ)).hasFDerivAt.comp point
    (((ContinuousLinearMap.apply ℝ (Space dim) (axis index)).hasFDerivAt).comp point
      second.hasFDerivAt)
  have diff (index : Fin dim) : DifferentiableAt ℝ
      (fun pos => (fderiv ℝ field pos (axis index)) index) point := (component index).differentiableAt
  unfold fieldDivergence
  rw [fderiv_fun_sum (fun index _ => diff index), sum_apply]
  apply Finset.sum_congr rfl
  intro index _
  have coordDeriv : fderiv ℝ (fun pos => (fderiv ℝ field pos (axis index)) index) point = _ :=
    (component index).fderiv
  have dirDeriv := (ContinuousLinearMap.apply ℝ (Space dim) direction).hasFDerivAt.comp point
    second.hasFDerivAt
  rw [coordDeriv]
  change (fderiv ℝ (fderiv ℝ field) point direction (axis index)) index =
    (fderiv ℝ ((ContinuousLinearMap.apply ℝ (Space dim) direction) ∘ fderiv ℝ field) point
      (axis index)) index
  rw [dirDeriv.fderiv]
  exact congrArg (fun value : Space dim => value index)
    ((regular.isSymmSndFDerivAt (by simp)).eq direction (axis index))

theorem fieldDivergence_smul_axis {scalar : Space dim → ℝ}
    (regular : DifferentiableAt ℝ scalar point) (index : Fin dim) :
    fieldDivergence (fun pos => scalar pos • axis index) point =
      fderiv ℝ scalar point (axis index) := by
  simp [fieldDivergence, fderiv_smul_const regular, axis, PiLp.single_apply, apply_ite]

theorem fieldDivergence_sub {left right : Space dim → Space dim}
    (leftRegular : DifferentiableAt ℝ left point) (rightRegular : DifferentiableAt ℝ right point) :
    fieldDivergence (left - right) point = fieldDivergence left point - fieldDivergence right point := by
  simp [fieldDivergence, fderiv_sub leftRegular rightRegular, Finset.sum_sub_distrib]

theorem fieldDivergence_congr {left right : Space dim → Space dim} (equal : left =ᶠ[𝓝 point] right) :
    fieldDivergence left point = fieldDivergence right point := by
  simp only [fieldDivergence, equal.fderiv_eq]

def linearizedField (flux : Jet dim → Space dim) (source : Jet dim → ℝ) (graph : Space dim → ℝ)
    (direction point : Space dim) : Space dim :=
  slopeDerivative flux (firstJet graph point) (gradient (directionalSlope graph direction) point) -
    linearizedForcing flux source graph direction point

variable (control : ControlledEquation domain firstBound buffer lower upper bounds flux source graph)
  (openDomain : IsOpen domain) (margin : 0 < buffer)

include control openDomain margin in
theorem ControlledEquation.flux_regular (member : point ∈ domain) :
    ContDiffAt ℝ 2 (flux ∘ firstJet graph) point :=
  ((control.coefficients _ (firstJet_mem_jetTube member margin)).1.of_le (by simp)).comp point
    (contDiffAt_firstJet (control.regular.contDiffAt (openDomain.mem_nhds member)))

include control openDomain margin in
theorem ControlledEquation.source_regular (member : point ∈ domain) :
    ContDiffAt ℝ 2 (source ∘ firstJet graph) point :=
  ((control.coefficients _ (firstJet_mem_jetTube member margin)).2.of_le (by simp)).comp point
    (contDiffAt_firstJet (control.regular.contDiffAt (openDomain.mem_nhds member)))

include control openDomain margin in
theorem ControlledEquation.linearizedField_eq (member : point ∈ domain) (direction : Space dim) :
    linearizedField flux source graph direction point =
      fderiv ℝ (flux ∘ firstJet graph) point direction - source (firstJet graph point) • direction := by
  have graphReg := (control.regular.contDiffAt (openDomain.mem_nhds member)).of_le
    (show (2 : ℕ∞ω) ≤ 3 by decide)
  have fluxReg := (control.coefficients _ (firstJet_mem_jetTube member margin)).1.differentiableAt
    (by simp)
  rw [linearizedField, linearizedForcing, fderiv_flux_firstJet graphReg fluxReg]
  abel

include control openDomain margin in
theorem ControlledEquation.linearizedField_contDiffOn (direction : Space dim) :
    ContDiffOn ℝ 1 (linearizedField flux source graph direction) domain := by
  intro pos member
  have fluxReg := ((control.flux_regular openDomain margin member).fderiv_right (m := 1)
    (by decide)).clm_apply (contDiffAt_const (c := direction))
  have sourceReg := ((control.source_regular openDomain margin member).of_le
    (show (1 : ℕ∞ω) ≤ 2 by decide)).smul (contDiffAt_const (c := direction))
  exact ((fluxReg.sub sourceReg).congr_of_eventuallyEq
    ((openDomain.eventually_mem member).mono
      (fun _ inside => control.linearizedField_eq openDomain margin inside direction))).contDiffWithinAt

include control openDomain margin in
theorem ControlledEquation.linearizedField_divergence (member : point ∈ domain) (index : Fin dim) :
    fieldDivergence (linearizedField flux source graph (axis index)) point = 0 := by
  let field := flux ∘ firstJet graph
  let scalar := source ∘ firstJet graph
  have fieldReg : ContDiffAt ℝ 2 field point := control.flux_regular openDomain margin member
  have scalarReg : DifferentiableAt ℝ scalar point :=
    (control.source_regular openDomain margin member).differentiableAt (by decide)
  have dirReg : DifferentiableAt ℝ (fun pos => fderiv ℝ field pos (axis index)) point :=
    ((fieldReg.fderiv_right (m := 1) (by decide)).clm_apply contDiffAt_const).differentiableAt (by decide)
  have divEq : fieldDivergence field =ᶠ[𝓝 point] scalar := by
    filter_upwards [openDomain.eventually_mem member] with pos inside
    exact (divergence_eq_fieldDivergence
      ((control.flux_regular openDomain margin inside).differentiableAt (by decide))).symm.trans
        (control.equation pos inside)
  have equal : linearizedField flux source graph (axis index) =ᶠ[𝓝 point]
      ((fun pos => fderiv ℝ field pos (axis index)) - (fun pos => scalar pos • axis index)) := by
    filter_upwards [openDomain.eventually_mem member] with pos inside
    exact control.linearizedField_eq openDomain margin inside _
  rw [fieldDivergence_congr equal, fieldDivergence_sub dirReg (scalarReg.smul_const _),
    fieldDivergence_smul_axis scalarReg, ← fderiv_fieldDivergence fieldReg, divEq.fderiv_eq, sub_self]

end Cartan.DivergenceJets
