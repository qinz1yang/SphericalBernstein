import Cartan.Lib.FoldedChamberAreaWindow
import Cartan.Lib.PhysicalWeightedMeridianIntegral
import Cartan.Lib.CylinderInteriorPartialJets
import Cartan.Lib.FoldedLogOrbitPatches
import Cartan.Lib.FoldedLogGraphContactGram
import Cartan.Lib.FoldedEndpointPrincipalMeridian
import Cartan.Lib.PhysicalAreaVariationData

noncomputable section

open Set MeasureTheory Real Function Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace Cartan.FoldedWindowOrbitArea

open Folded SharpContinuation FoldedCenterPreparation FoldedLogMeridianWeights FoldedLogMeridianModel
open FoldedChamberAreaWindow FoldedEndpointOrbits PhysicalChamberForms FoldedLogOrbitPatches
open FoldedLogGraphContactGram

def density (dim : ℕ) (field : Field (Vec 4)) (site : ℝ × ℝ) := (physicalGeometry dim field site.1 site.2).density

theorem density_continuousAt (dim : ℕ) {field : Field (Vec 4)} {site : ℝ × ℝ} (smooth : ContDiffAt ℝ ∞ (uncurry field) site) :
    ContinuousAt (density dim field) site := by
  have vel (idx : Fin 2) : ContinuousAt (uncurry (derivAxis idx field)) site :=
    (CylinderInteriorPartialJets.axis_regular (order := 1) idx (smooth.of_le (by simp))).continuousAt
  let metric := fun site : ℝ × ℝ => Matrix.of fun row col : Fin 2 => ⟪uncurry (derivAxis row field) site,uncurry (derivAxis col field) site⟫_ℝ
  have detc : ContinuousAt (fun site => (metric site).det) site := by
    simp only [metric,Matrix.det_fin_two,Matrix.of_apply]; exact (((vel 0).inner (vel 0)).mul ((vel 1).inner (vel 1))).sub
      (((vel 0).inner (vel 1)).mul ((vel 1).inner (vel 0)))
  have gaps (idx : Fin 3) : ContinuousAt (fun arg => gap (uncurry field arg).ofLp idx) site :=
    (PhysicalChamberOrbitSigns.gap_continuous idx).continuousAt.comp smooth.continuousAt
  have product : ContinuousAt (fun arg => ∏ idx, gap (uncurry field arg).ofLp idx) site := by
    simp only [Fin.prod_univ_three]; exact ((gaps 0).mul (gaps 1)).mul (gaps 2)
  exact (detc.sqrt.mul product).mul
    ((((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous.continuousAt.comp smooth.continuousAt)).pow (dim-1))

def reparam (box : Window) (field : Field (Vec 4)) : Field (Vec 4) := fun beta label => uncurry field (box.chart (beta,label))

private theorem axes (box : Window) {field : Field (Vec 4)} {site : ℝ × ℝ} (diff : DifferentiableAt ℝ (uncurry field) (box.chart site)) :
    let actual := box.chart site
    derivAxis 0 (reparam box field) site.1 site.2 = box.scaleX • derivAxis 0 field actual.1 actual.2 ∧
    derivAxis 1 (reparam box field) site.1 site.2 = box.scaleZ • derivAxis 1 field actual.1 actual.2 := by
  let actual := box.chart site
  have dx : DifferentiableAt ℝ (fun time => field time actual.2) actual.1 :=
    diff.comp (f := fun time => (time,actual.2)) actual.1 (differentiableAt_id.prodMk (differentiableAt_const _))
  have dz : DifferentiableAt ℝ (field actual.1) actual.2 :=
    diff.comp (f := fun label => (actual.1,label)) actual.2 ((differentiableAt_const _).prodMk differentiableAt_id)
  have xline : HasDerivAt (fun beta : ℝ => box.scaleX * beta + box.left) box.scaleX site.1 := by
    simpa using (((hasDerivAt_id site.1).const_mul box.scaleX).add_const box.left)
  have zline : HasDerivAt (fun label : ℝ => box.scaleZ * label + box.bottom) box.scaleZ site.2 := by
    simpa using (((hasDerivAt_id site.2).const_mul box.scaleZ).add_const box.bottom)
  exact ⟨(dx.hasDerivAt.scomp_of_eq site.1 xline rfl).deriv,(dz.hasDerivAt.scomp_of_eq site.2 zline rfl).deriv⟩

private theorem det_reparam (box : Window) {field : Field (Vec 4)} {site : ℝ × ℝ} (diff : DifferentiableAt ℝ (uncurry field) (box.chart site)) :
    let actual := box.chart site
    (Matrix.gram ℝ (fun idx : Fin 2 => derivAxis idx (reparam box field) site.1 site.2)).det =
      (box.scaleX*box.scaleZ)^2 * (Matrix.gram ℝ (fun idx : Fin 2 => derivAxis idx field actual.1 actual.2)).det := by
  obtain ⟨dx,dz⟩ := axes box diff
  dsimp only
  simp only [Matrix.det_fin_two,Matrix.gram_apply,dx,dz,real_inner_smul_left,real_inner_smul_right]; ring

theorem density_reparam (box : Window) (dim : ℕ) {field : Field (Vec 4)} {site : ℝ × ℝ} (diff : DifferentiableAt ℝ (uncurry field) (box.chart site)) :
    density dim (reparam box field) site = (box.scaleX*box.scaleZ) * density dim field (box.chart site) := by
  let actual := box.chart site
  let vel := fun idx => derivAxis idx (reparam box field) site.1 site.2
  change √(Matrix.gram ℝ vel).det * _ * _ = _
  rw [det_reparam box diff,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (mul_pos box.scale_pos.1 box.scale_pos.2).le]
  dsimp only [density,physicalGeometry,reparam,uncurry,Matrix.gram]; ring

theorem partition_mass {dim : ℕ} (hd : 0 < dim) (box : Window) {field : Field (Vec 4)}
    (smooth : ∀ site ∈ box.closed, ContDiffAt ℝ ∞ (uncurry field) site)
    (regular : ∀ site ∈ box.region, ‖uncurry field site‖ = 1 ∧
      LinearIndependent ℝ (fun idx : Fin 2 => derivAxis idx field site.1 site.2) ∧ 0 < uncurry field site 2 ∧ ∀ idx, 0 < gap (uncurry field site).ofLp idx)
    (separate : box.region.PairwiseDisjoint (fun site => meridianOrbit dim (uncurry field site))) :
    area (orbits dim field box.region) < ⊤ ∧ (area (orbits dim field box.region)).toReal = MeridianAngularMass.factor dim * box.integral (density dim field) := by
  let sampled := reparam box field
  have includeOpen : chamber ⊆ Icc (0:ℝ) (π/2) ×ˢ Icc (0:ℝ) (π/6) := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have openMaps : MapsTo box.chart chamber box.region := fun site h => box.chart_image ▸ mem_image_of_mem _ h
  have sampledReg : RegularMeridian sampled := by
    intro beta label inside
    let site := (beta,label)
    have member : site ∈ chamber := inside
    have sm := smooth (box.chart site) (box.chart_closed (includeOpen member))
    obtain ⟨unit,indep,axial,gaps⟩ := regular _ (openMaps member)
    refine ⟨(sm.comp site box.chart_smooth.contDiffAt).of_le (by simp),unit,?_,axial,gaps⟩
    apply Matrix.linearIndependent_of_det_gram_ne_zero
    exact (det_reparam box (sm.differentiableAt (by simp))).trans_ne (mul_ne_zero (pow_ne_zero _ (mul_pos box.scale_pos.1 box.scale_pos.2).ne')
      (Matrix.posDef_gram_of_linearIndependent indep).det_pos.ne')
  have distinct : chamber.PairwiseDisjoint (fun site => meridianOrbit dim (uncurry sampled site)) :=
    fun _ ha _ hb ne => separate (openMaps ha) (openMaps hb) (box.chart_inj.ne ne)
  have finite : IntegrableOn (density dim sampled) chamber := by
    apply IntegrableOn.mono_set _ includeOpen
    apply ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    intro site hs
    exact (density_continuousAt dim (field := sampled) ((smooth _ (box.chart_closed hs)).comp site box.chart_smooth.contDiffAt)).continuousWithinAt
  have setEq : positiveSamples dim sampled = orbits dim field box.region := by
    ext point; constructor
    · rintro ⟨beta,label,inside,mem⟩; exact ⟨_,openMaps (show (beta,label) ∈ chamber from inside),mem⟩
    · rintro ⟨site,member,mem⟩; rw [← box.chart_image] at member
      obtain ⟨⟨beta,label⟩,inside,rfl⟩ := member; exact ⟨beta,label,inside,mem⟩
  have form : chamberIntegral (fun beta label => density dim sampled (beta,label)) = box.integral (density dim field) := by
    apply Eq.trans _ (box.change_variables (density dim field))
    apply PhysicalAreaVariationData.chamberIntegral_congr
    intro beta label inside
    exact density_reparam box dim ((smooth _ (box.chart_closed (includeOpen inside))).differentiableAt (by simp))
  rw [← setEq,← form]
  cases dim with
  | zero => omega
  | succ count =>
    let size := count+1
    have mass := PhysicalWeightedMeridianIntegral.slice_mass sampledReg distinct finite PhysicalAreaChamberMeasure.chamber_measurable Subset.rfl
    rw [MeridianAngularSampling.sweep_image sampledReg] at mass
    have nonneg : ∀ᵐ site ∂volume.restrict chamber, 0 ≤ density size sampled site :=
      (ae_restrict_mem PhysicalAreaChamberMeasure.chamber_measurable).mono (fun site h => (MeridianAngularMass.density_positive sampledReg h).le)
    have fin := (hasFiniteIntegral_iff_ofReal nonneg).mp finite.hasFiniteIntegral
    have asc : PhysicalWeightedMeridianIntegral.angularScale size < ⊤ := by
      unfold PhysicalWeightedMeridianIntegral.angularScale
      apply ENNReal.mul_lt_top _ (EquatorLatitudeArea.finite_regular_compact_mass (MeridianAngularFiber.angles_compact size) (MeridianAngularFiber.angles_regular size))
      exact ENNReal.div_lt_top ENNReal.coe_ne_top (ENNReal.coe_ne_zero.mpr (PatchHausdorffArea.normalization_pos _).ne')
    constructor
    · rw [EquatorLatitudeArea.area_inSpace]
      convert (mass.trans_lt (ENNReal.mul_lt_top asc fin)) using 2 <;> push_cast <;> rfl
    · apply MeridianAngularMass.area_of_chart_jacobian sampledReg distinct finite
      exact fun param pos hmem valid => MeridianAngularJacobian.chart_jacobian count sampledReg param pos hmem valid

end Cartan.FoldedWindowOrbitArea
