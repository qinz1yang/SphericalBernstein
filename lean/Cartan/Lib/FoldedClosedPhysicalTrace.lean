import Cartan.Lib.FoldedTraceMotion

noncomputable section

open Set Filter Function
open scoped ContDiff InnerProductSpace Topology

namespace Cartan.FoldedClosedPhysicalTrace

open Folded FoldedCenterPreparation FoldedMeridianCofactor FoldedPhysicalTraceFrame FoldedTraceMotion
open FoldedSignedAxialSlice FoldedPhysicalCenterFrame FoldedPhysicalParallelCoordinates FoldedClosedAngularGaps
open FoldedAffineWallQuotient FoldedRoundSectionRegularity FoldedCompactAxialInverse

abbrev Site := ℝ × ℝ

theorem normal_regular_near {data : MovingData} {param : ℝ} (positive : 0 < param) (tube : BufferedTube data param)
    (rows : BandRows) (cap : SmoothCapRows (fittedRows data param) rows) (buffer : SectionBuffer (roundSection data rows))
    {point : Site} (bound : point.1 ^ 2 < 1) (label : point.2 ∈ FoldedSquareTube.labels) :
    ∀ᶠ p in 𝓝 point, ContDiffAt ℝ ∞ (normalField data rows param) p := by
  let points := physical data rows param
  let src := sourcePoint data rows
  let raw := fun q : Site => areaNormal (points q.1 q.2) (derivAxis 0 points q.1 q.2) (derivAxis 1 points q.1 q.2)
  have sourceReg {p : Site} (inside : p.1 ^ 2 < 1) : ContDiffAt ℝ ∞ src p := sourcePoint_smooth tube rows cap buffer inside
  have regular {p : Site} (inside : p.1 ^ 2 < 1) : ContDiffAt ℝ ∞ (uncurry points) (src p) :=
    physical_smooth positive tube rows cap ((sourceBetaSigned_sine tube rows cap buffer inside p.2).trans_gt
      (Real.sqrt_pos.mpr (source_facts buffer inside p.2).1.1)).ne'
  have rawReg {p : Site} (inside : p.1 ^ 2 < 1) : ContDiffAt ℝ ∞ (raw ∘ src) p :=
    (area_smooth (regular inside) (partial_smooth (regular inside) 0) (partial_smooth (regular inside) 1)).comp p (sourceReg inside)
  have nz := (frame_data points (src point) (regular bound) (physical_unit positive tube rows)
    (FoldedPhysicalMeridianRank.physical_rank positive tube rows cap buffer bound label)).2
  have near := (rawReg bound).continuousAt.eventually_ne (show (raw ∘ src) point ≠ 0 from nz)
  filter_upwards [near, (isOpen_lt (continuous_fst.pow 2) continuous_const).mem_nhds bound] with p hn hp
  exact direction_smooth (rawReg hp) hn

theorem normal_zero_axis (data : MovingData) (rows : BandRows) (param label : ℝ) :
    normalField data rows param (0, label) 2 = 0 := by
  let points := physical data rows param
  have fixed := Mirror.axial.physical_normal data rows param (Real.pi / 2) label
  change compactNormal points (Real.pi - Real.pi / 2) label = (1 : ℝ) • flipAxis (compactNormal points (Real.pi / 2) label) at fixed
  rw [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring, one_smul] at fixed
  have component : compactNormal points (Real.pi / 2) label 2 = -(compactNormal points (Real.pi / 2) label 2) :=
    congrArg (fun v : Vec 4 => v 2) fixed
  change compactNormal points (sourceBetaSigned data rows 0 label) label 2 = 0
  simp only [sourceBetaSigned, sourceCos, zero_div, Real.arccos_zero]
  linarith

theorem normal_zero_wall (data : MovingData) (rows : BandRows) (param axis : ℝ) :
    gap (normalField data rows param (axis, wallLabel)).ofLp 2 = 0 := by
  let beta := sourceBetaSigned data rows axis wallLabel
  let normal := compactNormal (physical data rows param) beta wallLabel
  have fixed := Mirror.wall.physical_normal data rows param beta wallLabel
  change compactNormal (physical data rows param) beta (2 * wallLabel - wallLabel) = (1 : ℝ) • Mirror.wall.apply normal at fixed
  rw [show 2 * wallLabel - wallLabel = wallLabel by ring, one_smul] at fixed
  have component : normal 0 = (normal 0 + √3 * normal 1) / 2 := congrArg (fun v : Vec 4 => v 0) fixed
  change normal 0 - √3 * normal 1 = 0
  linarith

def dividedAxis (data : MovingData) (rows : BandRows) (param : ℝ) : Site → ℝ :=
  divide (ContinuousLinearMap.fst ℝ ℝ ℝ) 0 (1, 0) (fun p => normalField data rows param p 2)

def dividedNormalGap (data : MovingData) (rows : BandRows) (param : ℝ) (i : Fin 3) : Site → ℝ :=
  let field := fun p => gap (normalField data rows param p).ofLp i
  if i = 2 then divide (-(ContinuousLinearMap.snd ℝ ℝ ℝ)) (-wallLabel) (0, -1) field else field

def radial (param axis : ℝ) := √(1 - coordinate param axis ^ 2)

def closedTrace (data : MovingData) (rows : BandRows) (param : ℝ) (dim : ℕ) (p : Site) :=
  meridianTrace (physical data rows param) (sourcePoint data rows p) +
    (∑ i : Fin 3, -(dividedNormalGap data rows param i p / (radial param p.1 * dividedGap data rows i (p.1, p.2, 0)))) +
    (dim - 1 : ℕ) * (-(dividedAxis data rows param p) * denominator param p.1)

theorem closedTrace_smooth {data : MovingData} {param : ℝ} (positive : 0 < param) (tube : BufferedTube data param)
    (rows : BandRows) (cap : SmoothCapRows (fittedRows data param) rows) (buffer : SectionBuffer (roundSection data rows))
    (dim : ℕ) {point : Site} (bound : point.1 ^ 2 < 1) (inside : point.2 ∈ Icc (0 : ℝ) wallLabel) :
    ContDiffAt ℝ ∞ (closedTrace data rows param dim) point := by
  have label : point.2 ∈ FoldedSquareTube.labels := ⟨by linarith [Real.pi_pos, inside.1], inside.2⟩
  have near := normal_regular_near positive tube rows cap buffer bound label
  have gapNear (index : Fin 3) : ∀ᶠ p in 𝓝 point, ContDiffAt ℝ ∞ (fun q => gap (normalField data rows param q).ofLp index) p := by
    filter_upwards [near] with p hp
    have slots := (contDiffAt_piLp 2).mp hp
    fin_cases index
    · exact slots 0
    · exact (slots 0).add (contDiffAt_const.mul (slots 1))
    · exact (slots 0).sub (contDiffAt_const.mul (slots 1))
  have gapReg (i : Fin 3) : ContDiffAt ℝ ∞ (dividedNormalGap data rows param i) point := by
    by_cases eq : i = 2
    · subst i
      apply divide_smooth _ _ _ (by change -(-1 : ℝ) = 1; simp) (gapNear 2)
      exact .of_forall (fun ⟨v,z⟩ hz => by change -z = -wallLabel at hz; rw [neg_inj] at hz; subst z; exact normal_zero_wall _ _ _ _)
    · simpa only [dividedNormalGap, eq, ite_false] using (gapNear i).self_of_nhds
  have axReg : ContDiffAt ℝ ∞ (dividedAxis data rows param) point := by
    apply divide_smooth _ _ _ (by rfl) (near.mono fun p hp => (contDiffAt_piLp 2).mp hp 2)
    exact .of_forall (fun ⟨v,z⟩ hz => by change v = 0 at hz; subst v; exact normal_zero_axis _ _ _ _)
  have pos := sub_pos.mpr (coordinate_sq_lt positive bound)
  have radReg : ContDiffAt ℝ ∞ (fun p : Site => radial param p.1) point :=
    (contDiffAt_const.sub (((coordinate_smooth positive bound).comp (f := Prod.fst) point contDiffAt_fst).pow 2)).sqrt pos.ne'
  have denReg : ContDiffAt ℝ ∞ (fun p : Site => denominator param p.1) point := by
    unfold denominator
    exact ((contDiffAt_const.mul (contDiffAt_const.sub (contDiffAt_fst.pow 2))).add (contDiffAt_fst.pow 2)).sqrt
      (add_pos_of_pos_of_nonneg (mul_pos positive (sub_pos.mpr bound)) (sq_nonneg _)).ne'
  apply ((signed_frame_regular positive tube rows cap buffer bound label).2.add (ContDiffAt.sum ?_)).add
    (contDiffAt_const.mul (axReg.neg.mul denReg))
  intro i _
  have ds := gap_smooth tube rows cap buffer (p := (point.1, point.2, 0)) bound label (by norm_num) i
  have dg := ds.comp (f := fun p : Site => (p.1, p.2, (0 : ℝ))) point (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk contDiffAt_const))
  exact ((gapReg i).div (radReg.mul dg) (mul_pos (Real.sqrt_pos.mpr pos)
    (dividedGap_positive tube rows cap buffer bound inside (height := 0) (by norm_num) i)).ne').neg

theorem physical_trace_decomp (points : Field (Vec 4)) (dim : ℕ) (site : Site) :
    (physicalGeometry dim points site.1 site.2).trace = meridianTrace points site +
      (∑ i : Fin 3, -(gap (compactNormal points site.1 site.2).ofLp i / gap (points site.1 site.2).ofLp i)) +
      (dim - 1 : ℕ) * (-(compactNormal points site.1 site.2 2) / points site.1 site.2 2) := rfl

private theorem axial_fraction (value axis denom : ℝ) : -(value / axis) * denom = -value / (axis / denom) := by
  rw [div_div_eq_mul_div]
  ring

set_option maxHeartbeats 3000000 in
theorem closedTrace_eq {data : MovingData} {param : ℝ} (positive : 0 < param) (tube : BufferedTube data param)
    (rows : BandRows) (cap : SmoothCapRows (fittedRows data param) rows) (buffer : SectionBuffer (roundSection data rows))
    (dim : ℕ) {axis label : ℝ} (bound : axis ^ 2 < 1) (nonzero : axis ≠ 0) (offWall : label ≠ wallLabel) :
    closedTrace data rows param dim (axis,label) =
      (physicalGeometry dim (physical data rows param) (sourceBetaSigned data rows axis label) label).trace := by
  let p : Site := (axis, label)
  let foot := physicalFoot param data rows axis label
  let normal := normalField data rows param p
  let radius := radial param axis
  have footEq := foot_is_packed positive tube rows cap buffer bound label
  have axial : foot 2 = axis / denominator param axis := congrArg (fun v : Vec 4 => v 2) footEq
  have footGap (i : Fin 3) : gap foot.ofLp i = radius * rawGap data rows i (axis,label,0) := by
    dsimp only [foot]
    rw [footEq]
    simp only [rawGap, parallelSlice, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero]
    fin_cases i <;> simp [pack, gap, sliceGap, radius, radial] <;> ring
  have gaps (i : Fin 3) : dividedNormalGap data rows param i p / (radius * dividedGap data rows i (axis,label,0)) = gap normal.ofLp i / gap foot.ofLp i := by
    rw [footGap]
    by_cases collapsed : i = 2
    · subst i
      rw [dividedGap_interior _ _ offWall]
      change (if -label = -wallLabel then _ else _ / (-label - -wallLabel)) / _ = _
      rw [if_neg (mt neg_inj.mp offWall), sub_neg_eq_add, neg_add_eq_sub, ← mul_div_assoc]
      exact div_div_div_cancel_right₀ (sub_ne_zero.mpr offWall.symm) _ _
    · simp [dividedNormalGap, dividedGap, collapsed, normal]
  have axisEq : dividedAxis data rows param p = normal 2 / axis := by
    change (if axis = 0 then _ else normal 2 / (axis - 0)) = _
    rw [if_neg nonzero, sub_zero]
  have ax : -(dividedAxis data rows param p) * denominator param axis = -(normal 2) / foot 2 :=
    (congrArg (fun arg => -arg * denominator param axis) axisEq).trans
      ((axial_fraction (normal 2) axis (denominator param axis)).trans (congrArg (fun arg => -(normal 2) / arg) axial.symm))
  have total : closedTrace data rows param dim p = meridianTrace (physical data rows param) (sourcePoint data rows p) +
      (∑ i : Fin 3, -(gap normal.ofLp i / gap foot.ofLp i)) + (dim - 1 : ℕ) * (-(normal 2) / foot 2) := by
    unfold closedTrace
    exact congrArg₂ (fun gapSum axPart : ℝ => meridianTrace (physical data rows param) (sourcePoint data rows p) + gapSum + (dim - 1 : ℕ) * axPart)
      (Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => congrArg Neg.neg (gaps i))) ax
  exact total.trans (physical_trace_decomp (physical data rows param) dim (sourcePoint data rows p)).symm

end Cartan.FoldedClosedPhysicalTrace
