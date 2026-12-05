import Cartan.Lib.BindingTraceCofactorChange
import Cartan.Lib.PhysicalChamberJets
import Cartan.Lib.RoundPatchCurveTrace
import Cartan.Lib.RoundSecondDerivativeRules
import Cartan.Lib.RoundNormalPatchShell

noncomputable section

open Set Function Filter Topology Submodule
open scoped ContDiff InnerProductSpace

namespace Cartan.FoldedEndpointMeridianTrace

open Round

def planeCoords : Vec 2 →L[ℝ] ℝ × ℝ := (EuclideanSpace.proj 0).prod (EuclideanSpace.proj 1)

private theorem coords_axis (index : Fin 2) : planeCoords (axis index) = PhysicalChamberJets.axis index := by
  fin_cases index <;> ext <;> simp [planeCoords,axis,PhysicalChamberJets.axis]

private theorem coords_injective : Injective planeCoords := fun left right same => by
  have first : left 0 = right 0 := congrArg Prod.fst same
  have last : left 1 = right 1 := congrArg Prod.snd same
  ext slot; fin_cases slot <;> assumption

def chart (physical : Field (Vec 4)) := uncurry physical ∘ planeCoords

private theorem first_chart {physical : Field (Vec 4)} (base : Vec 2)
    (smooth : ContDiffAt ℝ ∞ (uncurry physical) (planeCoords base)) (index : Fin 2) :
    first (chart physical) base index = derivAxis index physical (planeCoords base).1 (planeCoords base).2 := by
  rw [PhysicalChamberJets.axis_eq_fderiv (pair := planeCoords base) (smooth.differentiableAt (by simp))]
  rw [first,chart,(smooth.differentiableAt (by simp)).hasFDerivAt.comp base planeCoords.hasFDerivAt |>.fderiv]
  exact congrArg (fderiv ℝ (uncurry physical) (planeCoords base)) (coords_axis index)

private theorem second_chart {physical : Field (Vec 4)} (base : Vec 2)
    (smooth : ContDiffAt ℝ ∞ (uncurry physical) (planeCoords base)) (row col : Fin 2) :
    second (chart physical) base row col =
      derivAxis row (derivAxis col physical) (planeCoords base).1 (planeCoords base).2 := by
  have linearFirst (arg : Vec 2) (index : Fin 2) : first planeCoords arg index = PhysicalChamberJets.axis index := by
    rw [first,planeCoords.fderiv]; exact coords_axis index
  have linearSecond : second planeCoords base row col = 0 := by simp [second,first]
  rw [chart,PatchJets.second_comp planeCoords.contDiff.contDiffAt smooth,linearSecond,map_zero,zero_add,
    linearFirst,linearFirst,PhysicalChamberJets.second_axis_eq (pair := planeCoords base) (smooth.of_le (by simp))]

def shapeTrace (physical : Field (Vec 4)) (site : ℝ × ℝ) :=
  let tangent := fun index => derivAxis index physical site.1 site.2
  let normal := compactNormal physical site.1 site.2
  let form := Matrix.of fun row col => ⟪derivAxis row (derivAxis col physical) site.1 site.2, normal⟫_ℝ
  ((Matrix.gram ℝ tangent)⁻¹ * form).trace

private theorem chart_mean {physical : Field (Vec 4)} (base : Vec 2)
    (smooth : ContDiffAt ℝ ∞ (uncurry physical) (planeCoords base)) :
    mean (chart physical) base (compactNormal physical (planeCoords base).1 (planeCoords base).2) = shapeTrace physical (planeCoords base) := by
  unfold mean shape metric secondForm shapeTrace
  simp only [first_chart base smooth, second_chart base smooth]; rfl

def positiveImage (physical : Field (Vec 4)) := uncurry physical '' (Ioo (0 : ℝ) (Real.pi/2) ×ˢ Ioo (0 : ℝ) (Real.pi/6))

theorem orthonormal_jets (physical : Field (Vec 4)) {site : ℝ × ℝ} (interiorSite : interior site.1 site.2)
    (smooth : ContDiffAt ℝ ∞ (uncurry physical) site) (injective : Injective (fderiv ℝ (uncurry physical) site))
    (unit : ∀ᶠ arg in 𝓝 site, ‖uncurry physical arg‖ = 1) :
    let point := physical site.1 site.2
    let normal := compactNormal physical site.1 site.2
    ‖normal‖ = 1 ∧ ⟪point,normal⟫_ℝ = 0 ∧ ∃ speed bend : Fin 2 → Vec 4, Orthonormal ℝ speed ∧
      (∀ index, SurfaceCurveJet (positiveImage physical) point (speed index) (bend index)) ∧
      (∀ index, ⟪speed index,normal⟫_ℝ = 0) ∧ (∑ index, ⟪bend index,normal⟫_ℝ) = shapeTrace physical site := by
  let base : Vec 2 := !₂[site.1,site.2]
  have baseEq : planeCoords base = site := Prod.ext rfl rfl
  have hs : ContDiffAt ℝ ∞ (uncurry physical) (planeCoords base) := baseEq.symm ▸ smooth
  let field := chart physical
  let tangent := fderiv ℝ field base
  have cs : ContDiffAt ℝ ∞ field base := hs.comp base planeCoords.contDiff.contDiffAt
  have tj : Injective tangent := by
    dsimp only [tangent,field,chart]
    rw [fderiv_comp base (hs.differentiableAt (by simp)) planeCoords.differentiableAt,planeCoords.fderiv,baseEq]
    exact injective.comp coords_injective
  have limit : Tendsto planeCoords (𝓝 base) (𝓝 site) := baseEq ▸ planeCoords.continuous.continuousAt.tendsto
  have unitChart : ∀ᶠ arg in 𝓝 base, ‖field arg‖ = 1 := limit.eventually unit
  have twist : LinearIndependent ℝ (first field base) := by
    change LinearIndependent ℝ (fun index => tangent (EuclideanSpace.single index 1))
    simpa only [Function.comp_def,OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply,ContinuousLinearMap.coe_coe]
      using (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.linearIndependent.map' tangent.toLinearMap (LinearMap.ker_eq_bot_of_injective tj)
  let allRows := Fin.cons (α := fun _ : Fin 3 => Vec 4) (field base) (first field base)
  have independent : LinearIndependent ℝ allRows := by
    apply twist.finCons
    have orth : span ℝ (range (first field base)) ≤ (ℝ ∙ field base)ᗮ := by
      apply span_le.mpr; rintro _ ⟨index,rfl⟩
      exact mem_orthogonal_singleton_iff_inner_left.mpr (tangent_orthogonal_to_radius (cs.differentiableAt (by simp)) unitChart (axis index))
    intro member
    have bad := mem_orthogonal_singleton_iff_inner_left.mp (orth member)
    rw [real_inner_self_eq_norm_sq,unitChart.self_of_nhds] at bad
    norm_num at bad
  have rowEq : allRows = ![field base,tangent (axis 0),tangent (axis 1)] := by funext index; fin_cases index <;> rfl
  have rawEq : BindingTraceCofactorChange.raw (field base) (tangent (axis 0)) (tangent (axis 1)) =
      -RoundPatchNormalLine.cofactor allRows := by rw [rowEq]; exact BindingTraceCofactorChange.raw_eq_neg ..
  let normal := compactNormal physical site.1 site.2
  have columns (index : Fin 2) : tangent (axis index) = derivAxis index physical site.1 site.2 := by
    have eqn := first_chart base hs index; rwa [baseEq] at eqn
  have atBase : field base = uncurry physical site := congrArg (uncurry physical) baseEq
  have normalEq : normal = direction (BindingTraceCofactorChange.raw (field base) (tangent (axis 0)) (tangent (axis 1))) := by
    rw [atBase,columns,columns]; rfl
  have nu : ‖normal‖ = 1 := by
    rw [normalEq,rawEq]; exact norm_smul_inv_norm (𝕜 := ℝ) (neg_ne_zero.mpr (RoundPatchNormalLine.cofactor_ne_zero independent))
  have perp : ⟪field base,normal⟫_ℝ = 0 := by
    rw [normalEq,rawEq,direction,real_inner_smul_right,inner_neg_right]
    have oth := RoundPatchNormalLine.cofactor_perp allRows 0
    change ⟪field base,_⟫_ℝ = 0 at oth
    rw [oth]; ring
  obtain ⟨basis,hbasis⟩ := exists_orthonormal_chart_frame tj
  let acc := fun index => fderiv ℝ (fderiv ℝ field) base (basis index) (basis index)
  rw [atBase] at perp
  refine ⟨nu,perp,fun index => tangent (basis index),acc,hbasis,?_,?_,?_⟩
  · intro index
    let line := fun step : ℝ => base + step • basis index
    have jet := (CurveJet.line base (basis index)).comp cs
    have seen : ∀ᶠ arg in 𝓝 base, planeCoords arg ∈ Ioo (0 : ℝ) (Real.pi/2) ×ˢ Ioo (0 : ℝ) (Real.pi/6) :=
      limit.eventually ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds interiorSite)
    have lineAt : Tendsto line (𝓝 0) (𝓝 base) := by
      have cont : Continuous line := by unfold line; fun_prop
      simpa [line] using cont.tendsto 0
    refine ⟨field ∘ line,?_,(lineAt.eventually seen).mono fun step good => ⟨_,good,rfl⟩⟩
    simpa only [map_zero,add_zero,atBase,uncurry,line,tangent,acc] using jet
  · intro index
    change ⟪tangent (basis index),normal⟫_ℝ = 0
    rw [normalEq]; exact BindingTraceCofactorChange.tangent_perp _ _ _
  · have equality := mean_eq_sum_hessian_frame cs normal basis (Fintype.card_fin 2) hbasis
    have meanEq := chart_mean base hs
    rw [baseEq] at meanEq
    exact equality.symm.trans meanEq

end Cartan.FoldedEndpointMeridianTrace
