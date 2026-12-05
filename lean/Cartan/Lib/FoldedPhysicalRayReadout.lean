import Cartan.Lib.FoldedDoubledRayAtlas
import Cartan.Lib.AxialMeridianStretch
import Cartan.Lib.CylinderLiftCoordinates

noncomputable section

open Set Filter Function Topology
open scoped ContDiff NNReal

namespace Cartan.FoldedPhysicalRayReadout

open AngularCylinder FoldedDoubledRayAtlas Cylinder AxialMeridianStretch

def LipschitzGerm {Source Target : Type*} [PseudoMetricSpace Source] [PseudoMetricSpace Target]
    (field : Source → Target) (point : Source) : Prop :=
  ∃ bound, ∃ region ∈ 𝓝 point, LipschitzOnWith bound field region

theorem LipschitzGerm.continuousAt {Source Target : Type*} [PseudoMetricSpace Source] [PseudoMetricSpace Target]
    {field : Source → Target} {point} (regular : LipschitzGerm field point) : ContinuousAt field point := by
  obtain ⟨_, _, near, bound⟩ := regular
  exact bound.continuousOn.continuousAt near

theorem LipschitzGerm.comp {Source Middle Target : Type*} [PseudoMetricSpace Source] [PseudoMetricSpace Middle]
    [PseudoMetricSpace Target] {outer : Middle → Target} {inner : Source → Middle} {point}
    (outerLip : LipschitzGerm outer (inner point)) (innerLip : LipschitzGerm inner point) :
    LipschitzGerm (outer ∘ inner) point := by
  obtain ⟨outerK, outerSet, outerNear, outerBound⟩ := outerLip
  have pre := innerLip.continuousAt.preimage_mem_nhds outerNear
  obtain ⟨innerK, innerSet, innerNear, innerBound⟩ := innerLip
  exact ⟨_, innerSet ∩ inner ⁻¹' outerSet, inter_mem innerNear pre,
    outerBound.comp (innerBound.mono inter_subset_left) (fun _ member => member.2)⟩

def raw (dim : ℕ) (point : Vec (dim+6)) : Point 6 :=
  (‖(blocks dim 6 point).1‖, (blocks dim 6 point).2)

def decode (rawPoint : Point 6) : Point 6 :=
  (Real.artanh rawPoint.1, Real.cosh (Real.artanh rawPoint.1) • rawPoint.2)

def projection (dim : ℕ) := decode ∘ raw dim

def readout (dim : ℕ) {ray : RayMap} (coords : Coordinates ray) (lift : Point 5 → ℝ)
    (point : Vec (dim+6)) :=
  coords.distance (projection dim point) - lift (coords.foot (projection dim point))

theorem raw_location {dim : ℕ} {axis : Vec dim} (unit : ‖axis‖ = 1) (time : ℝ) (angle : Vec 6) :
    raw dim (location time angle axis) = (|Real.tanh time|, warp time • angle) := by
  change (‖((split dim 6) (Round.join _ _)).fst‖, ((split dim 6) (Round.join _ _)).snd) = _
  rw [Polar.split_join_blocks]
  change (‖Real.tanh time • axis‖, warp time • angle) = _
  rw [norm_smul, Real.norm_eq_abs, unit, mul_one]

theorem projection_location {dim : ℕ} {axis : Vec dim} (unit : ‖axis‖ = 1) (time : ℝ) (angle : Vec 6) :
    projection dim (location time angle axis) = (|time|, angle) := by
  have sign (value : ℝ) (pos : 0 ≤ value) : 0 ≤ Real.tanh value := by
    rw [Real.tanh_eq_sinh_div_cosh]; exact div_nonneg (Real.sinh_nonneg_iff.mpr pos) (Real.cosh_pos _).le
  have reflect : |Real.tanh time| = Real.tanh |time| := by
    rcases le_total 0 time with pos | neg
    · rw [abs_of_nonneg pos, abs_of_nonneg (sign _ pos)]
    · have h := sign (-time) (neg_nonneg.mpr neg)
      rw [Real.tanh_neg] at h
      rw [abs_of_nonpos neg, Real.tanh_neg, abs_of_nonpos (neg_nonneg.mp h)]
  have coshEq : Real.cosh |time| = Real.cosh time := by rcases abs_choice time with h | h <;> simp [h]
  simp only [projection, comp_apply, raw_location unit, decode, reflect, Real.artanh_tanh,
    coshEq, warp, smul_smul, mul_inv_cancel₀ (Real.cosh_pos _).ne', one_smul]

theorem projection_lipschitz {dim : ℕ} {point : Vec (dim+6)} (inside : (raw dim point).1 < 1) :
    LipschitzGerm (projection dim) point := by
  let front := (ContinuousLinearMap.fst ℝ (Vec dim) (Vec 6)).comp (blocks dim 6).toContinuousLinearMap
  let back := (ContinuousLinearMap.snd ℝ (Vec dim) (Vec 6)).comp (blocks dim 6).toContinuousLinearMap
  have rawLip : LipschitzGerm (raw dim) point :=
    ⟨_, univ, univ_mem, ((lipschitzWith_one_norm.comp front.lipschitzWith).prodMk back.lipschitzWith).lipschitzOnWith⟩
  have num : 0 < 1 + (raw dim point).1 := by change 0 < 1 + ‖_‖; positivity
  have denom := sub_pos.mpr inside
  have pos := div_pos num denom
  have clock : ContDiffAt ℝ 1 (fun pos : Point 6 => Real.artanh pos.1) (raw dim point) := by
    unfold Real.artanh
    fun_prop (disch := first | exact (Real.sqrt_pos.mpr pos).ne' | exact pos.ne' | exact denom.ne')
  have smooth : ContDiffAt ℝ 1 decode (raw dim point) := clock.prodMk
    ((Real.contDiff_cosh.contDiffAt.comp _ clock).smul contDiffAt_snd)
  exact LipschitzGerm.comp smooth.exists_lipschitzOnWith rawLip

theorem readout_lipschitz {dim : ℕ} {ray : RayMap} (coords : Coordinates ray) {lift : Point 5 → ℝ}
    (lip : LocallyLipschitzOn puncturedBase lift) {point : Vec (dim+6)} (inside : (raw dim point).1 < 1)
    (member : projection dim point ∈ coords.tube) : LipschitzGerm (readout dim coords lift) point := by
  let projected := projection dim point
  have near := coords.tube_open.mem_nhds member
  have foot : LipschitzGerm coords.foot projected :=
    ((coords.smooth_foot.contDiffAt near).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).exists_lipschitzOnWith
  have distance : LipschitzGerm coords.distance projected :=
    ((coords.smooth_distance.contDiffAt near).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).exists_lipschitzOnWith
  have lifted := lip (coords.foot_mem member)
  have opened : IsOpen puncturedBase := isOpen_ne_fun continuous_snd continuous_const
  rw [opened.nhdsWithin_eq (coords.foot_mem member)] at lifted
  obtain ⟨footK,footSet,footNear,footBound⟩ := LipschitzGerm.comp (show LipschitzGerm lift (coords.foot projected) from lifted) foot
  obtain ⟨distK,distSet,distNear,distBound⟩ := distance
  have angular : LipschitzGerm (fun pos => coords.distance pos - lift (coords.foot pos)) projected :=
    ⟨_, distSet ∩ footSet, inter_mem distNear footNear, (distBound.mono inter_subset_left).sub (footBound.mono inter_subset_right)⟩
  exact angular.comp (inner := projection dim) (projection_lipschitz inside)

end Cartan.FoldedPhysicalRayReadout
