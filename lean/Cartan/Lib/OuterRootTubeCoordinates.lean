import Cartan.Lib.NormalTubeAmbient
import Cartan.Lib.PhysicalTubeDefiningFunction

noncomputable section

open Set Filter Function Topology Manifold
open scoped ContDiff InnerProductSpace Manifold

namespace Cartan.OuterRootTubeCoordinates

open Round NormalTube NormalTube.IsNormalChart PhysicalTubeDefiningFunction

variable {dim : ℕ} {surface : Set (Sphere (dim + 5))}
  {normal : Vec (dim + 6) → Vec (dim + 6)}

structure Coordinates (surface : Set (Sphere (dim + 5))) (normal : Vec (dim + 6) → Vec (dim + 6))
    (width : ℝ) (foot : Vec (dim + 6) → Vec (dim + 6)) (distance : Vec (dim + 6) → ℝ) : Prop where
  reads : ∀ point ∈ inSpace surface, ∀ amount : ℝ, |amount| < width → ∀ scale : ℝ, 0 < scale →
    let target := scale • normalPoint point (normal point) amount
    foot target = point ∧ distance target = amount
  regular : ∀ point ∈ inSpace surface, ∀ amount : ℝ, |amount| < width →
    let target := normalPoint point (normal point) amount
    ContDiffAt ℝ ∞ foot target ∧ ContDiffAt ℝ ∞ distance target

theorem exists_coordinates (closed : ClosedSurface (dim + 4) surface)
    (unit : UnitNormal (dim + 4) (inSpace surface) normal) :
    ∃ width > 0, ∃ foot distance, Coordinates surface normal width foot distance := by
  classical
  obtain ⟨width, tube⟩ := exists_tubeData closed unit
  let project := @radialPoint dim
  let foot := TubeData.foot surface normal width
  let distance := TubeData.height surface normal width
  refine ⟨width, tube.pos, foot ∘ project, distance ∘ project, ?_, ?_⟩
  · intro point member amount small scale positive
    let target : Sphere (dim + 5) := ⟨_, mem_sphere_zero_iff_norm.mpr (tube.norm_normalPoint member amount)⟩
    change foot (radialPoint (scale • target.val)) = _ ∧ distance (radialPoint (scale • target.val)) = _
    rw [radialPoint_smul target positive]
    exact tube.foot_height le_rfl member small rfl
  · intro point member amount small
    let target : Sphere (dim + 5) := ⟨_, mem_sphere_zero_iff_norm.mpr (tube.norm_normalPoint member amount)⟩
    have inside : target ∈ tubeRegion surface normal width := ⟨point, member, amount, small, rfl⟩
    obtain ⟨chart, region, opened, here, smooth, valid, agree⟩ := tube.local_rep tube.pos le_rfl inside
    have nz : target.val ≠ 0 := norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp target.property]; norm_num)
    have placed : project target.val = target := by simpa [project] using radialPoint_smul target zero_lt_one
    let normalized := Subtype.val ∘ project
    have regular : ContDiffAt ℝ ∞ normalized target.val := by
      apply (((contDiffAt_id.norm ℝ nz).inv (norm_ne_zero_iff.mpr nz)).smul contDiffAt_id).congr_of_eventuallyEq
      filter_upwards [eventually_ne_nhds nz] with arg nonzero
      simp only [normalized, project, comp_apply, radialPoint, dite_eq_left nonzero]; rfl
    have original : normalized target.val = target.val := congrArg Subtype.val placed
    have near : ∀ᶠ vec in 𝓝 target.val, normalized vec ∈ region :=
      regular.continuousAt.eventually_mem (opened.mem_nhds (original.symm ▸ here))
    have invReg : ContDiffAt ℝ ∞ (chart.G ∘ normalized) target.val :=
      (smooth.contDiffAt (opened.mem_nhds (original.symm ▸ here))).comp _ regular
    have footReg := chart.chart.contDiffAt_X (chart.ball_sub (valid _ (original.symm ▸ here)))
    constructor
    · apply (footReg.comp target.val (contDiffAt_fst.comp target.val invReg)).congr_of_eventuallyEq
      exact near.mono fun vec hv => (agree (project vec) hv).2.1
    · apply (contDiffAt_fst.comp target.val (contDiffAt_snd.comp target.val invReg)).congr_of_eventuallyEq
      exact near.mono fun vec hv => (agree (project vec) hv).2.2

theorem Coordinates.differential {width : ℝ} {foot distance} (coords : Coordinates surface normal width foot distance)
    (positive : 0 < width) (closed : ClosedSurface (dim + 4) surface)
    (unit : UnitNormal (dim + 4) (inSpace surface) normal) {point : Vec (dim + 6)}
    (member : point ∈ inSpace surface) (velocity : Vec (dim + 6)) :
    fderiv ℝ distance point velocity = inner ℝ (normal point) velocity := by
  obtain ⟨patch, valid⟩ := closed.2.2 point member
  obtain ⟨region, here, parametrizes⟩ := valid.2
  let chart : IsNormalChart (inSpace surface) normal patch.chart region := ⟨parametrizes, fun _ => sphere_of_mem, unit⟩
  let origin : Vec (dim + 4) × ℝ × ℝ := (patch.base, 0, 1)
  have image : tubeMap normal patch.chart origin = point := by simp [tubeMap, origin, normalPoint, valid.1]
  have small : |(0 : ℝ)| < width := by simpa using positive
  have reg : ContDiffAt ℝ ∞ distance point := by simpa [normalPoint] using (coords.regular point member 0 small).2
  have near : ∀ᶠ arg in 𝓝 origin, arg.1 ∈ region ∧ |arg.2.1| < width ∧ 0 < arg.2.2 := by
    apply ((parametrizes.1.preimage continuous_fst).inter ((isOpen_lt (continuous_fst.comp continuous_snd).abs
      continuous_const).inter (isOpen_lt continuous_const (continuous_snd.comp continuous_snd)))).mem_nhds
    exact ⟨here, small, (zero_lt_one : (0 : ℝ) < 1)⟩
  have eqn : distance ∘ tubeMap normal patch.chart =ᶠ[𝓝 origin] fun arg => arg.2.1 := by
    filter_upwards [near] with arg hv
    exact (coords.reads _ (chart.mem hv.1) _ hv.2.1 _ hv.2.2).2
  have chain := ((image.symm ▸ reg.differentiableAt (by simp)).hasFDerivAt.comp origin (chart.hasFDerivAt_tubeMap here))
  have proj : HasFDerivAt (fun arg : Vec (dim + 4) × ℝ × ℝ => arg.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ (Vec (dim + 4)) (ℝ × ℝ))) origin :=
    hasFDerivAt_fst.comp origin hasFDerivAt_snd
  obtain ⟨vector, rfl⟩ := chart.frameMap_surjective here velocity
  have coord := congrArg (fun linear : (Vec (dim + 4) × ℝ × ℝ) →L[ℝ] ℝ => linear vector)
    (chain.unique (proj.congr_of_eventuallyEq eqn))
  change fderiv ℝ distance (tubeMap normal patch.chart origin) (frameMap normal patch.chart patch.base vector) = vector.2.1 at coord
  rw [image] at coord
  rw [coord, ← valid.1, real_inner_comm, frameMap_apply, inner_add_left, inner_add_left,
    chart.inner_dX_N here, real_inner_smul_left, real_inner_smul_left, chart.inner_N_N here, chart.inner_X_N here]
  ring

end Cartan.OuterRootTubeCoordinates
