import Cartan.Lib.EquatorLatitudeSymmetry
import Cartan.Lib.EquatorRotationDensity
import Cartan.Lib.RoundNormalPatchShell

noncomputable section

open Set Metric MeasureTheory Filter Topology NormedSpace
open scoped ENNReal InnerProductSpace ContDiff

namespace Cartan.EquatorLatitudeArea

open Cartan.Round Cartan.Polar Cartan.Polar.Latitude

def latitudeMap {dim : ℕ} (height : Vec (dim + 6) → ℝ) (point : Vec (dim + 6)) :=
  normalPoint point (equatorUnitNormal dim point) (height point)

theorem latitude_image {dim : ℕ} (height : Vec (dim + 6) → ℝ) :
    inSpace (graph (equator dim) (equatorUnitNormal dim) height) =
      latitudeMap height '' inSpace (equator dim) := by
  apply Subset.antisymm
  · rintro _ ⟨point, hp, rfl⟩; exact hp
  · rintro _ ⟨point, hp, rfl⟩; exact normal_mem_graph height hp

theorem latitude_injOn {dim : ℕ} {height : Vec (dim + 6) → ℝ}
    (hcos : ∀ pt ∈ inSpace (equator dim), 0 < Real.cos (height pt)) :
    InjOn (latitudeMap height) (inSpace (equator dim)) := by
  intro left hl right hr heq
  have horiz := congrArg (fun pt => normalize (front pt)) heq
  simp only [latitudeMap, normalPoint_front, normalize_smul_of_pos (hcos _ hl),
    normalize_smul_of_pos (hcos _ hr), normalize_eq_self_of_norm_eq_one (norm_front hl),
    normalize_eq_self_of_norm_eq_one (norm_front hr)] at horiz
  exact Latitude.ext horiz ((mem_base.mp hl).2.trans (mem_base.mp hr).2.symm)

theorem eventually_regular_slices {dim : ℕ} {height : ℝ × Vec (dim + 6) → ℝ}
    (hzero : ∀ pt ∈ inSpace (equator dim), height (0, pt) = 0)
    (hsmooth : ∀ pt ∈ inSpace (equator dim), ContDiffAt ℝ smoothOrder height (0, pt)) :
    ∀ᶠ time in 𝓝 (0 : ℝ), ∀ pt ∈ inSpace (equator dim),
      ContDiffAt ℝ 1 (fun x => height (time, x)) pt ∧ 0 < Real.cos (height (time, pt)) := by
  apply (compact_base dim).eventually_forall_of_forall_eventually
  intro pt hp
  have hc := (hsmooth pt hp).of_le (show (1 : ℕ∞ω) ≤ smoothOrder by simp [smoothOrder])
  have hpos : 0 < Real.cos (height (0, pt)) := by simp [hzero pt hp]
  have hcos := Real.continuous_cos.continuousAt.comp hc.continuousAt
  filter_upwards [hc.eventually (by simp), hcos.eventually_const_lt hpos] with z hz hpz
  exact ⟨hz.comp _ (contDiffAt_const.prodMk contDiffAt_id), hpz⟩

theorem slope_nonneg {dim : ℕ} (height : Vec (dim + 6) → ℝ) (pt : Vec (dim + 6)) :
    0 ≤ equatorSlopeSq dim height pt := by unfold equatorSlopeSq; positivity

theorem density_pos {dim : ℕ} {height : Vec (dim + 6) → ℝ} {pt : Vec (dim + 6)}
    (hcos : 0 < Real.cos (height pt)) : 0 < equatorGraphDensity dim height pt :=
  mul_pos (pow_pos hcos _) (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos hcos) (slope_nonneg height pt)))

theorem density_continuousAt {dim : ℕ} {height : Vec (dim + 6) → ℝ} {pt : Vec (dim + 6)}
    (hs : ContDiffAt ℝ 1 height pt) : ContinuousAt (equatorGraphDensity dim height) pt := by
  have hd : ContinuousAt (fderiv ℝ height) pt := hs.continuousAt_fderiv (by simp)
  have hrot (row col : Fin (dim + 5)) : ContinuousAt (equatorRotationDeriv row col height) pt := by
    unfold equatorRotationDeriv
    apply hd.clm_apply
    exact (((EuclideanSpace.proj row.castSucc).continuous.continuousAt).smul continuousAt_const).sub
      (((EuclideanSpace.proj col.castSucc).continuous.continuousAt).smul continuousAt_const)
  have hsum : ContinuousAt (equatorSlopeSq dim height) pt := by
    unfold equatorSlopeSq
    fun_prop (disch := assumption)
  have hcos := Real.continuous_cos.continuousAt.comp hs.continuousAt
  exact (hcos.pow _).mul (Real.continuous_sqrt.continuousAt.comp ((hcos.pow 2).add hsum))

theorem latitude_differentiableAt {dim : ℕ} {height : Vec (dim + 6) → ℝ} {point : Vec (dim + 6)}
    (hh : DifferentiableAt ℝ height point) : DifferentiableAt ℝ (latitudeMap height) point :=
  (hh.cos.smul differentiableAt_id).add (hh.sin.smul (differentiableAt_const _))

theorem latitude_derivative {dim : ℕ} {height : Vec (dim + 6) → ℝ} {point : Vec (dim + 6)}
    (hh : DifferentiableAt ℝ height point) (vector : Vec (dim + 6)) :
    fderiv ℝ (latitudeMap height) point vector = Real.cos (height point) • vector +
      (fderiv ℝ height point vector) • normalDirection point (equatorUnitNormal dim point) (height point) := by
  have deriv := ((hh.hasFDerivAt.cos.smul (hasFDerivAt_id point)).add
    (hh.hasFDerivAt.sin.smul (hasFDerivAt_const (equatorUnitNormal dim point) point))).fderiv
  change fderiv ℝ (latitudeMap height) point = _ at deriv
  rw [deriv]
  simp [normalDirection, smul_add, smul_smul]
  all_goals module

theorem tangent_orthogonal_to_equator_axis {dim dom : ℕ} {chart : Vec dom → Vec (dim + 6)}
    {base : Vec dom} (hc : DifferentiableAt ℝ chart base)
    (hs : ∀ᶠ coord in 𝓝 base, chart coord ∈ inSpace (equator dim)) (vec : Vec dom) :
    ⟪fderiv ℝ chart base vec, equatorUnitNormal dim (chart base)⟫_ℝ = 0 := by
  let coord : Vec (dim + 6) →L[ℝ] ℝ := EuclideanSpace.proj (Fin.last (dim + 5))
  have hzero : coord ∘ chart =ᶠ[𝓝 base] fun _ => (0 : ℝ) := hs.mono fun x hx => (mem_base.mp hx).2
  have hd := (coord.hasFDerivAt.comp base hc.hasFDerivAt).fderiv
  rw [hzero.fderiv_eq, fderiv_fun_const] at hd
  have hv := DFunLike.congr_fun hd vec
  rw [real_inner_comm]
  simpa [equatorUnitNormal, axis, EuclideanSpace.inner_single_left, coord] using hv.symm

end Cartan.EquatorLatitudeArea
