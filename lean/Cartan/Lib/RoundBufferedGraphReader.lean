import Cartan.Lib.FoldedSheetTubeReaders
import Cartan.Lib.FoldedGateNormalChart
import Cartan.Proof.round_normal_graph_tube_and_operator

noncomputable section

open Set Filter Function Topology
open scoped ContDiff InnerProductSpace

namespace Cartan.RoundBufferedGraphReader

open Round FoldedGateNormalChart FoldedSheetTubeReaders

variable {dim : ℕ} {base : Set (Sphere (dim+5))} {normal : Vec (dim+6) → Vec (dim+6)}

theorem level_differential {width : ℝ} (positive : 0 < width)
    (closed : ClosedSurface (dim+4) base) (unit : UnitNormal (dim+4) (inSpace base) normal)
    (reader : Readers base normal width 0) {point : Vec (dim+6)} (member : point ∈ inSpace base)
    (vector : Vec (dim+6)) : fderiv ℝ reader.level point vector = inner ℝ (normal point) vector := by
  obtain ⟨patch,valid⟩ := closed.2.2 point member
  obtain ⟨domain,inside,parametrizes⟩ := valid.2
  have chart : NormalTube.IsNormalChart (inSpace base) normal patch.chart domain :=
    ⟨parametrizes, by rintro _ ⟨pos,_,rfl⟩; exact mem_sphere_zero_iff_norm.mp pos.property, unit⟩
  let pos := patch.base
  have zeroSmall : |(0:ℝ)| < width := by simpa using positive
  have smooth : ContDiffAt ℝ ∞ reader.level point := by
    simpa only [ray, normalPoint, Real.cos_zero, Real.sin_zero,one_smul,zero_smul,add_zero] using (reader.smooth point member 0 zeroSmall).2
  have reg := chart.hasFDerivAt_tubeMap inside
  let start : Vec (dim+4) × ℝ × ℝ := (pos,0,1)
  have beginEq : NormalTube.tubeMap normal patch.chart start = point := by
    simpa [start,pos,NormalTube.tubeMap,normalPoint] using valid.1
  have composed := (beginEq.symm ▸ smooth.differentiableAt (by simp)).hasFDerivAt.comp start reg
  let proj : Vec (dim+4) × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ _ _)
  have near : (reader.level ∘ NormalTube.tubeMap normal patch.chart) =ᶠ[𝓝 start] proj := by
    have inDom : ∀ᶠ z : Vec (dim+4) × ℝ × ℝ in 𝓝 start, z.1 ∈ domain :=
      continuous_fst.continuousAt.eventually (parametrizes.1.mem_nhds inside)
    have small : ∀ᶠ z : Vec (dim+4) × ℝ × ℝ in 𝓝 start, |z.2.1| < width :=
      ((continuous_fst.comp continuous_snd).abs.continuousAt.eventually_lt continuousAt_const zeroSmall)
    have posScale : ∀ᶠ z : Vec (dim+4) × ℝ × ℝ in 𝓝 start, 0 < z.2.2 :=
      continuousAt_const.eventually_lt (continuous_snd.comp continuous_snd).continuousAt zero_lt_one
    filter_upwards [inDom,small,posScale] with z hz hs hp
    change reader.level (z.2.2 • ray normal (patch.chart z.1) z.2.1) = z.2.1
    simpa only [comp_apply, NormalTube.tubeMap, Pi.zero_apply,sub_zero] using
      (reader.read _ (chart.mem hz) _ hs _ hp).2
  have eqn := composed.unique (proj.hasFDerivAt.congr_of_eventuallyEq near)
  obtain ⟨arg,rfl⟩ := chart.frameMap_surjective inside vector
  have eqv := DFunLike.congr_fun eqn arg
  change fderiv ℝ reader.level (NormalTube.tubeMap normal patch.chart start)
    (NormalTube.IsNormalChart.frameMap normal patch.chart pos arg) = arg.2.1 at eqv
  rw [beginEq] at eqv
  rw [eqv, NormalTube.IsNormalChart.frameMap_apply, ← valid.1,real_inner_comm]
  simp only [inner_add_left, real_inner_smul_left, chart.inner_dX_N inside,
    chart.inner_N_N inside,chart.inner_X_N inside, mul_one,mul_zero,zero_add,add_zero]

structure Data (base : Set (Sphere (dim+5))) (normal : Vec (dim+6) → Vec (dim+6)) where
  region : Set (Vec (dim+6))
  opened : IsOpen region
  contains : inSpace base ⊆ region
  width : ℝ
  positive : 0 < width
  foot : Vec (dim+6) → Vec (dim+6)
  level : Vec (dim+6) → ℝ
  regular : ∀ point ∈ region, ‖point‖ = 1 → ContDiffAt ℝ ∞ level point ∧ ContDiffAt ℝ ∞ foot point ∧ foot point ∈ inSpace base
  zero : ∀ point ∈ inSpace base, level point = 0
  differential : ∀ point ∈ inSpace base, ∀ vector, fderiv ℝ level point vector = inner ℝ (normal point) vector
  detects : ∀ point ∈ region, ‖point‖ = 1 → ∀ offset : Vec (dim+6) → ℝ,
    (∀ x ∈ inSpace base, |offset x| < width) →
    (point ∈ inSpace (graph base normal offset) ↔ level point = offset (foot point))

theorem exists_data (signed : SignedHypersurface dim base normal) : Nonempty (Data base normal) := by
  obtain ⟨width,hwidth,tube,_,_⟩ := Proof.round_normal_graph_tube_and_operator (dim+4) (by omega) base normal signed.closed signed.unit
  obtain ⟨reader⟩ := exists_readers signed.closed signed.unit tube (contDiff_const (c := (0:ℝ)))
  obtain ⟨region,opened,eqRegion⟩ := isOpen_induced_iff.mp tube.1
  have zeroSmall : |(0:ℝ)| < width := by simpa using hwidth
  have inside {point : Vec (dim+6)} (here : point ∈ region) (one : ‖point‖ = 1) :
      ∃ x ∈ inSpace base, ∃ a : ℝ, |a| < width ∧ point = ray normal x a := by
    let target : Sphere (dim+5) := ⟨point,mem_sphere_zero_iff_norm.mpr one⟩
    exact (show target ∈ tubeRegion base normal width from eqRegion ▸ here)
  refine ⟨⟨region,opened,?_,width,hwidth,reader.foot,reader.level,?_,?_,?_,?_⟩⟩
  · rintro _ ⟨point,hp,rfl⟩
    have mem : point ∈ tubeRegion base normal width := ⟨point.val,⟨point,hp,rfl⟩,0,zeroSmall,by simp [normalPoint]⟩
    exact (show point ∈ Subtype.val ⁻¹' region from eqRegion.symm ▸ mem)
  · intro point hp hu
    obtain ⟨x,hx,a,ha,rfl⟩ := inside hp hu
    exact ⟨(reader.smooth x hx a ha).2,(reader.smooth x hx a ha).1,(reader.identities hx ha).1.symm ▸ hx⟩
  · intro point hp
    simpa [ray,normalPoint] using (reader.identities hp zeroSmall).2
  · exact fun _ mem => level_differential hwidth signed.closed signed.unit reader mem
  · intro point hp hu offset short
    obtain ⟨x,hx,a,ha,eqn⟩ := inside hp hu
    obtain ⟨foot,level⟩ := reader.identities hx ha
    constructor
    · rintro ⟨spherePoint,⟨y,hy,placed⟩,equal⟩
      have member := reader.identities hy (short y hy)
      rw [← equal,← placed]
      simpa only [member.1, Pi.zero_apply, sub_zero] using member.2
    · intro reads
      rw [eqn,level,foot] at reads
      change a - 0 = offset x at reads
      rw [sub_zero] at reads
      refine ⟨⟨point,mem_sphere_zero_iff_norm.mpr hu⟩,⟨x,hx,?_⟩,rfl⟩
      change ray normal x (offset x) = point
      rw [← reads,eqn]

theorem jet_bounds {order : ℕ} {radius : ℝ} {offset : Vec (dim+6) → ℝ}
    (jet : SmallJet dim base (order+1) radius offset) {point : Vec (dim+6)} (member : point ∈ inSpace base) :
    |offset point| < radius ∧ ‖fderiv ℝ offset point‖ < radius := by
  constructor
  · simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using jet 0 (by omega) point member
  · simpa only [norm_iteratedFDeriv_one] using jet 1 (by omega) point member

end Cartan.RoundBufferedGraphReader
