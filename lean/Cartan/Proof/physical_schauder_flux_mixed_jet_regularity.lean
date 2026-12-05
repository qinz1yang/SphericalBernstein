import Cartan.Spec.physical_schauder_flux_mixed_jet_regularity
import Cartan.Lib.AngularAreaRegularity

noncomputable section

open Set
open scoped ContDiff

namespace Cartan.Proof

open PhysicalSchauderAtlas PhysicalSchauderLinearJets

variable {dim amb : ℕ}

private abbrev Jet (dim : ℕ) := DivergenceJets.Jet dim

private abbrev RayData (dim amb : ℕ) := (Vec dim →L[ℝ] Vec amb) × Vec amb

private def rayData (chart : Vec dim → Vec amb) (normal : Vec amb → Vec amb)
    (jet : Jet dim) : RayData dim amb :=
  (fderiv ℝ (fun base => Round.normalPoint (chart base) (normal (chart base)) jet.2.1) jet.1,
    Round.normalDirection (chart jet.1) (normal (chart jet.1)) jet.2.1)

private def areaModel (data : RayData dim amb) (slope : Vec dim) : ℝ :=
  Real.sqrt (Matrix.gram ℝ (fun index : Fin dim =>
    data.1 (EuclideanSpace.single index 1) + slope index • data.2)).det

private theorem rayData_regular {chart : Vec dim → Vec amb} {normal : Vec amb → Vec amb}
    (chartReg : ContDiffOn ℝ 4 chart (ball dim 3))
    (normalReg : ContDiffOn ℝ 3 (normal ∘ chart) (ball dim 3))
    {jet : Jet dim} (member : jet ∈ openJets dim) :
    ContDiffAt ℝ 2 (rayData chart normal) jet := by
  have baseNhds := Metric.isOpen_ball.mem_nhds member.1
  have chartAt : ContDiffAt ℝ 3 chart jet.1 :=
    (chartReg.contDiffAt baseNhds).of_le (by norm_num)
  have normalAt := normalReg.contDiffAt baseNhds
  unfold rayData
  apply ContDiffAt.prodMk
  · apply ContDiffAt.fderiv_succ _ (g := Prod.fst) contDiffAt_fst
    change ContDiffAt ℝ (2 + 1) (fun pair : Jet dim × Vec dim =>
      Real.cos pair.1.2.1 • chart pair.2 + Real.sin pair.1.2.1 • (normal ∘ chart) pair.2)
      (jet, jet.1)
    have heightAt : ContDiffAt ℝ 3 (fun pair : Jet dim × Vec dim => pair.1.2.1)
        (jet, jet.1) := by fun_prop
    have chartComp := chartAt.comp (jet, jet.1) contDiffAt_snd
    have normalComp := normalAt.comp (jet, jet.1) contDiffAt_snd
    exact (heightAt.cos.smul chartComp).add (heightAt.sin.smul normalComp)
  · have heightAt : ContDiffAt ℝ 2 (fun arg : Jet dim => arg.2.1) jet := by fun_prop
    exact (heightAt.sin.neg.smul ((chartAt.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)).comp _
      contDiffAt_fst)).add (heightAt.cos.smul ((normalAt.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)).comp _
      contDiffAt_fst))

private theorem areaModel_regular {data : RayData dim amb} {slope : Vec dim}
    (rank : Function.Injective (fun pair : Vec dim × ℝ => data.1 pair.1 + pair.2 • data.2)) :
    ContDiffAt ℝ 3 (Function.uncurry areaModel) (data, slope) := by
  let tangent := fun pair : RayData dim amb × Vec dim => fun index : Fin dim =>
    pair.1.1 (EuclideanSpace.single index 1) + pair.2 index • pair.1.2
  change ContDiffAt ℝ 3 (fun pair => Real.sqrt (Matrix.gram ℝ (tangent pair)).det) (data, slope)
  have tangentReg (index : Fin dim) : ContDiffAt ℝ 3 (fun pair => tangent pair index) (data, slope) := by
    dsimp [tangent]
    exact ((contDiffAt_fst.clm_apply contDiffAt_const).comp _ contDiffAt_fst).add
      (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin dim => ℝ) index).contDiff.contDiffAt.comp _ contDiffAt_snd).smul
        (contDiffAt_snd.comp _ contDiffAt_fst))
  have gramReg : ContDiffAt ℝ 3 (fun pair => (Matrix.gram ℝ (tangent pair)).det) (data, slope) :=
    Angular.contDiffAt_coordinateDet fun row col => (tangentReg row).inner ℝ (tangentReg col)
  apply gramReg.sqrt
  apply ne_of_gt
  apply Matrix.PosDef.det_pos
  apply Matrix.posDef_gram_of_linearIndependent
  let functional : Vec dim →L[ℝ] ℝ := innerSL ℝ slope
  let tilted : Vec dim →L[ℝ] Vec amb := data.1 + functional.smulRight data.2
  have inj : Function.Injective tilted := by
    intro left right eq
    exact congrArg Prod.fst (rank (a₁ := (left, functional left)) (a₂ := (right, functional right)) eq)
  have ident : tangent (data, slope) = tilted.toLinearMap ∘ ⇑(EuclideanSpace.basisFun (Fin dim) ℝ) := by
    funext index
    simp [tangent, tilted, functional, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right]
  rw [ident]
  exact (EuclideanSpace.basisFun (Fin dim) ℝ).toBasis.linearIndependent.map' _
    (LinearMap.ker_eq_bot.mpr inj)

private theorem openJets_open (dim : ℕ) : IsOpen (openJets dim) :=
  Metric.isOpen_ball.prod (isOpen_Ioo.prod isOpen_univ)

private def zeroJet (jet : Jet dim) : Jet dim := (jet.1, 0, 0)

private theorem zeroJet_mem {jet : Jet dim} (member : jet ∈ openJets dim) :
    zeroJet jet ∈ openJets dim :=
  ⟨member.1, ⟨by constructor <;> norm_num [zeroJet], mem_univ _⟩⟩

private theorem distFlux_regular {chart : Vec dim → Vec amb} {normal : Vec amb → Vec amb}
    (chartReg : ContDiffOn ℝ 4 chart (ball dim 3))
    (normalReg : ContDiffOn ℝ 3 (normal ∘ chart) (ball dim 3))
    (rank : ∀ jet ∈ openJets dim, rankAt chart normal jet.1 jet.2.1) :
    ContDiffOn ℝ 2 (fun pair : ℝ × Jet dim => flux chart normal pair.1 pair.2)
      (univ ×ˢ openJets dim) := by
  let slopeTerm := fun jet : Jet dim =>
    gradient (fun slope => density chart normal (jet.1, jet.2.1, slope)) jet.2.2
  have slopeReg (jet : Jet dim) (member : jet ∈ openJets dim) :
      ContDiffAt ℝ 2 slopeTerm jet := by
    have modelReg := areaModel_regular (slope := jet.2.2)
      (show Function.Injective (fun pair : Vec dim × ℝ =>
        (rayData chart normal jet).1 pair.1 + pair.2 • (rayData chart normal jet).2) from rank jet member)
    have modelDeriv : ContDiffAt ℝ 2 (fun pair : RayData dim amb × Vec dim =>
        fderiv ℝ (areaModel pair.1) pair.2) (rayData chart normal jet, jet.2.2) := by
      apply ContDiffAt.fderiv_succ _ (g := Prod.snd) contDiffAt_snd
      have rearrange : ContDiffAt ℝ 3 (fun arg : (RayData dim amb × Vec dim) × Vec dim =>
          (arg.1.1, arg.2)) ((rayData chart normal jet, jet.2.2), jet.2.2) := by fun_prop
      have composed := modelReg.comp ((rayData chart normal jet, jet.2.2), jet.2.2) rearrange
      exact composed
    have dataReg := rayData_regular chartReg normalReg member
    have slopeProj : ContDiffAt ℝ 2 (fun arg : Jet dim => arg.2.2) jet := by fun_prop
    have evalReg := modelDeriv.comp jet (dataReg.prodMk slopeProj)
    exact evalReg.continuousLinearMap_comp
      (InnerProductSpace.toDual ℝ (Vec dim)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  intro pair member
  apply ContDiffAt.contDiffWithinAt
  change ContDiffAt ℝ 2 (fun arg : ℝ × Jet dim =>
    slopeTerm arg.2 - (1 - arg.1) • slopeTerm (zeroJet arg.2)) pair
  have zeroReg : ContDiffAt ℝ 2 (fun arg : ℝ × Jet dim => zeroJet arg.2) pair := by
    unfold zeroJet
    fun_prop
  have zeroComp := (slopeReg _ (zeroJet_mem member.2)).comp pair zeroReg
  exact ((slopeReg _ member.2).comp pair contDiffAt_snd).sub
    ((contDiffAt_const.sub contDiffAt_fst).smul zeroComp)

private theorem distSource_regular {chart : Vec dim → Vec amb} {normal : Vec amb → Vec amb}
    (chartReg : ContDiffOn ℝ 4 chart (ball dim 3))
    (normalReg : ContDiffOn ℝ 3 (normal ∘ chart) (ball dim 3))
    (rank : ∀ jet ∈ openJets dim, rankAt chart normal jet.1 jet.2.1) :
    ContDiffOn ℝ 1 (fun pair : ℝ × Jet dim => source chart normal pair.1 pair.2)
      (univ ×ˢ openJets dim) := by
  have densityReg (jet : Jet dim) (member : jet ∈ openJets dim) :
      ContDiffAt ℝ 2 (density chart normal) jet := by
    have modelReg := areaModel_regular (slope := jet.2.2)
      (show Function.Injective (fun pair : Vec dim × ℝ =>
        (rayData chart normal jet).1 pair.1 + pair.2 • (rayData chart normal jet).2) from rank jet member)
    have composed := (modelReg.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)).comp jet
      ((rayData_regular chartReg normalReg member).prodMk
        (show ContDiffAt ℝ 2 (fun arg : Jet dim => arg.2.2) jet by fun_prop))
    exact composed
  let heightTerm := fun jet : Jet dim =>
    deriv (fun height => density chart normal (jet.1, height, jet.2.2)) jet.2.1
  have heightReg (jet : Jet dim) (member : jet ∈ openJets dim) :
      ContDiffAt ℝ 1 heightTerm jet := by
    simp only [heightTerm, deriv]
    apply ContDiffAt.clm_apply _ contDiffAt_const
    apply ContDiffAt.fderiv_succ _ (g := fun arg : Jet dim => arg.2.1) (by fun_prop)
    exact (densityReg jet member).comp _ (show ContDiffAt ℝ 2
      (fun pair : Jet dim × ℝ => (pair.1.1, pair.2, pair.1.2.2)) (jet, jet.2.1) by fun_prop)
  intro pair member
  apply ContDiffAt.contDiffWithinAt
  change ContDiffAt ℝ 1 (fun arg : ℝ × Jet dim =>
    heightTerm arg.2 - (1 - arg.1) * heightTerm (zeroJet arg.2)) pair
  have zeroReg : ContDiffAt ℝ 1 (fun arg : ℝ × Jet dim => zeroJet arg.2) pair := by
    unfold zeroJet
    fun_prop
  have zeroComp := (heightReg _ (zeroJet_mem member.2)).comp pair zeroReg
  exact ((heightReg _ member.2).comp pair contDiffAt_snd).sub
    ((contDiffAt_const.sub contDiffAt_fst).mul zeroComp)

theorem physical_schauder_flux_mixed_jet_regularity :
    Cartan.Spec.physical_schauder_flux_mixed_jet_regularity := by
  intro dim amb chart normal chartReg normalReg rank
  let jointFlux := fun pair : ℝ × Jet dim => flux chart normal pair.1 pair.2
  have reg := distFlux_regular chartReg normalReg rank
  have src := distSource_regular chartReg normalReg rank
  have jointAt (pair : ℝ × Jet dim) (member : pair ∈ univ ×ˢ openJets dim) :
      ContDiffAt ℝ 2 jointFlux pair :=
    reg.contDiffAt ((isOpen_univ.prod (openJets_open dim)).mem_nhds member)
  refine ⟨?_, ?_, ?_⟩
  · intro time jet member
    have regular : ContDiffAt ℝ 2 (flux chart normal time) jet :=
      (jointAt (time, jet) ⟨mem_univ _, member⟩).comp _
        (contDiffAt_const.prodMk contDiffAt_id)
    exact regular.differentiableAt (by decide)
  · intro pair member
    apply ContDiffAt.contDiffWithinAt
    unfold DivergenceJets.slopeDerivative
    apply ContDiffAt.fderiv_succ _ (g := fun arg : ℝ × Jet dim => arg.2.2.2) (by fun_prop)
    have composed := (jointAt pair member).comp (pair, pair.2.2.2) (show ContDiffAt ℝ 2
      (fun arg : (ℝ × Jet dim) × Vec dim => (arg.1.1, arg.1.2.1, arg.1.2.2.1, arg.2))
      (pair, pair.2.2.2) by fun_prop)
    exact composed
  · unfold forcing
    apply src.sub
    apply ContDiffOn.sum
    intro index _ pair member
    apply ContDiffAt.contDiffWithinAt
    let evalIndex := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin dim => ℝ) index
    have evalReg : ContDiffAt ℝ 2
        (fun arg : (ℝ × Jet dim) × Jet dim => flux chart normal arg.1.1 arg.2 index)
        (pair, pair.2) := by
      exact ((jointAt pair member).comp _
        (show ContDiffAt ℝ 2 (fun arg : (ℝ × Jet dim) × Jet dim => (arg.1.1, arg.2))
          (pair, pair.2) by fun_prop)).continuousLinearMap_comp evalIndex
    exact (evalReg.fderiv_succ contDiffAt_snd).clm_apply (by
      change ContDiffAt ℝ 1 (fun arg : ℝ × Jet dim =>
        (EuclideanSpace.single index (1 : ℝ), evalIndex arg.2.2.2, (0 : Vec dim))) pair
      exact contDiffAt_const.prodMk
        ((evalIndex.contDiff.contDiffAt.comp pair
          (show ContDiffAt ℝ 1 (fun arg : ℝ × Jet dim => arg.2.2.2) pair by fun_prop)).prodMk contDiffAt_const))

end Cartan.Proof
