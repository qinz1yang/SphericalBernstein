import Cartan.Lib.FoldedSignedTraceQuotient

noncomputable section

open Set Filter Function
open scoped ContDiff Topology InnerProductSpace

namespace Cartan.FoldedSpliceSmoothNeighborhood

open Folded FoldedCenterPreparation FoldedClosedPhysicalTrace FoldedSignedTraceQuotient FoldedSignedParallelCoordinates
open FoldedClosedAngularGaps FoldedClosedVolumeRatio FoldedPhysicalTraceFrame FoldedPhysicalCenterFrame FoldedCompactChartRecovery
open FoldedSignedAxialSlice FoldedMeridianCofactor FoldedAffineWallQuotient FoldedRoundSectionRegularity FoldedPhysicalParallelCoordinates

abbrev SmoothNear {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : X → Y) (x : X) :=
  ∀ᶠ q in 𝓝 x, ContDiffAt ℝ ∞ f q

private theorem gap_near {data : MovingData} {param : ℝ} (tube : BufferedTube data param) (rows : BandRows)
    (cap : SmoothCapRows (fittedRows data param) rows) (buffer : SectionBuffer (roundSection data rows))
    {p : Parameter} (bound : p.1 ^ 2 < 1) (label : p.2.1 ∈ FoldedSquareTube.labels) (height : |p.2.2| ≤ 1 / 2 ^ 18) (i : Fin 3) :
    SmoothNear (dividedGap data rows i) p := by
  have near := (signed_chart_regular tube rows cap buffer p bound label height).1
  have raw (i : Fin 3) : SmoothNear (rawGap data rows i) p := by
    filter_upwards [near] with q hq
    have slots := (contDiffAt_piLp 2).mp hq.snd
    fin_cases i
    · exact slots 0
    · exact (slots 0).add (contDiffAt_const.mul (slots 1))
    · exact (slots 0).sub (contDiffAt_const.mul (slots 1))
  by_cases eq : i = 2
  · subst i
    filter_upwards [eventually_eventually_nhds.mpr (raw 2)] with q hq
    apply divide_smooth _ _ _ (show wallForm (0,-1,0) = 1 by change -(-1 : ℝ) = 1; simp) hq
    exact .of_forall (fun ⟨a,z,h⟩ eq => by change -z = -wallLabel at eq; rw [neg_inj] at eq; subst z; exact gap_at_wall _ _ _ _)
  · simpa only [dividedGap, eq, ite_false] using raw i

theorem trace_near {data : MovingData} {param : ℝ} (hp : 0 < param) (tube : BufferedTube data param) (rows : BandRows)
    (cap : SmoothCapRows (fittedRows data param) rows) (buffer : SectionBuffer (roundSection data rows))
    {p : Site} (bound : p.1 ^ 2 < 1) (inside : p.2 ∈ Icc (0 : ℝ) wallLabel) (dim : ℕ) : SmoothNear (closedTrace data rows param dim) p := by
  have label : p.2 ∈ FoldedSquareTube.labels := ⟨by linarith [Real.pi_pos, inside.1], inside.2⟩
  have axial : ∀ᶠ x : Site in 𝓝 p, x.1 ^ 2 < 1 := (isOpen_lt (continuous_fst.pow 2) continuous_const).mem_nhds bound
  have normal := normal_regular_near hp tube rows cap buffer bound label
  let src := sourcePoint data rows
  let points := physical data rows param
  have regular {x : Site} (hb : x.1 ^ 2 < 1) : ContDiffAt ℝ ∞ (uncurry points) (src x) :=
    physical_smooth hp tube rows cap ((sourceBetaSigned_sine tube rows cap buffer hb x.2).trans_gt
      (Real.sqrt_pos.mpr (FoldedCompactAxialInverse.source_facts buffer hb x.2).1.1)).ne'
  have metricReg {x : Site} (hb : x.1 ^ 2 < 1) (i j : Fin 2) : ContDiffAt ℝ ∞ (fun q => metric points (src q) i j) x :=
    ((partial_smooth (regular hb) i).inner ℝ (partial_smooth (regular hb) j)).comp (f := src) x (sourcePoint_smooth tube rows cap buffer hb)
  have detNz := (frame_data points (src p) (regular bound) (physical_unit hp tube rows)
    (FoldedPhysicalMeridianRank.physical_rank hp tube rows cap buffer bound label)).1
  have den := (Angular.contDiffAt_coordinateDet (metricReg bound)).continuousAt.eventually_ne detNz
  have mer : SmoothNear (meridianTrace points ∘ src) p := by
    filter_upwards [axial,den,normal] with x hx hd hn
    unfold meridianTrace Function.comp Matrix.trace Matrix.diag
    apply ContDiffAt.sum; intro i _
    simp only [Matrix.mul_apply]; apply ContDiffAt.sum; intro j _
    apply (Angular.contDiffAt_coordinateInv (metricReg hx) hd i j).mul
    exact (((partial_smooth (partial_smooth (regular hx) i) j).comp (f := src) x (sourcePoint_smooth tube rows cap buffer hx)).inner ℝ hn)
  have nGap (i : Fin 3) : SmoothNear (fun q => gap (normalField data rows param q).ofLp i) p := by
    filter_upwards [normal] with x hx
    have slots := (contDiffAt_piLp 2).mp hx
    fin_cases i
    · exact slots 0
    · exact (slots 0).add (contDiffAt_const.mul (slots 1))
    · exact (slots 0).sub (contDiffAt_const.mul (slots 1))
  have divN (i : Fin 3) : SmoothNear (dividedNormalGap data rows param i) p := by
    by_cases eq : i = 2
    · subst i; filter_upwards [eventually_eventually_nhds.mpr (nGap 2)] with x hx
      apply divide_smooth _ _ _ (by change -(-1 : ℝ) = 1; simp) hx
      exact .of_forall (fun ⟨v,z⟩ eq => by change -z = -wallLabel at eq; rw [neg_inj] at eq; subst z; exact normal_zero_wall _ _ _ _)
    · simpa only [dividedNormalGap, eq, ite_false] using nGap i
  have divA : SmoothNear (dividedAxis data rows param) p := by
    filter_upwards [eventually_eventually_nhds.mpr normal] with x hx
    apply divide_smooth _ _ _ (by rfl) (hx.mono fun q hq => (contDiffAt_piLp 2).mp hq 2)
    exact .of_forall (fun ⟨v,z⟩ eq => by change v = 0 at eq; subst v; exact normal_zero_axis _ _ _ _)
  have embedding : ContDiff ℝ ∞ (fun q : Site => (q.1,q.2,(0 : ℝ))) := by fun_prop
  have ds (i : Fin 3) : SmoothNear (fun q : Site => dividedGap data rows i (q.1,q.2,0)) p := by
    filter_upwards [(embedding.continuous.continuousAt (x := p)).tendsto.eventually (gap_near tube rows cap buffer bound label (by norm_num) i)] with x hx
    exact hx.comp x embedding.contDiffAt
  have dp (i : Fin 3) := (ds i).self_of_nhds.continuousAt.eventually_ne (dividedGap_positive tube rows cap buffer bound inside (height := 0) (by norm_num) i).ne'
  filter_upwards [axial,mer,divA,Filter.eventually_all.mpr ds,Filter.eventually_all.mpr dp,Filter.eventually_all.mpr divN] with x hx hm ha hg hgp hn
  have pos := sub_pos.mpr (coordinate_sq_lt hp hx)
  have rad : ContDiffAt ℝ ∞ (fun q : Site => radial param q.1) x :=
    (contDiffAt_const.sub (((coordinate_smooth hp hx).comp (f := Prod.fst) x contDiffAt_fst).pow 2)).sqrt pos.ne'
  have denominatorReg : ContDiffAt ℝ ∞ (fun q : Site => denominator param q.1) x :=
    ((contDiffAt_const.mul (contDiffAt_const.sub (contDiffAt_fst.pow 2))).add (contDiffAt_fst.pow 2)).sqrt
      (add_pos_of_pos_of_nonneg (mul_pos hp (sub_pos.mpr hx)) (sq_nonneg _)).ne'
  apply (hm.add (ContDiffAt.sum ?_)).add (contDiffAt_const.mul (ha.neg.mul denominatorReg))
  intro i _
  exact ((hn i).div (rad.mul (hg i)) (mul_ne_zero (Real.sqrt_pos.mpr pos).ne' (hgp i))).neg

theorem value_near {data : MovingData} {param : ℝ} (hp : 0 < param) (tube : BufferedTube data param) (rows : BandRows)
    (cap : SmoothCapRows (fittedRows data param) rows) (buffer : SectionBuffer (roundSection data rows))
    {p : Parameter} (bound : p.1 ^ 2 < 1) (inside : p.2.1 ∈ Icc (0 : ℝ) wallLabel) (height : |p.2.2| ≤ 1 / 2 ^ 18) (dim : ℕ) :
    SmoothNear (extendedValue data rows param dim) p := by
  let center := fun q : Parameter => (q.1,q.2.1)
  let zero := fun q : Parameter => (q.1,q.2.1,(0 : ℝ))
  let pts := signedAngular data rows
  have ctr : ContDiff ℝ ∞ center := contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have zr : ContDiff ℝ ∞ zero := contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk contDiff_const)
  have label : p.2.1 ∈ FoldedSquareTube.labels := ⟨by linarith [Real.pi_pos, inside.1], inside.2⟩
  have jac := closedRatio_facts tube rows cap buffer bound inside height
  have speed := speed_signed buffer bound label
  have tangent := (partial_smooth (signedAngular_smooth tube rows cap buffer bound p.2.1) 1).comp (f := center) p ctr.contDiffAt
  have nz := tangent.continuousAt.eventually_ne speed
  have axial : ∀ᶠ q : Parameter in 𝓝 p, q.1 ^ 2 < 1 := (isOpen_lt (continuous_fst.pow 2) continuous_const).mem_nhds bound
  have atZero (i : Fin 3) := (zr.continuous.continuousAt (x := p)).tendsto.eventually (gap_near tube rows cap buffer (p := zero p) bound label (by norm_num) i)
  have nzZero (i : Fin 3) := ((gap_near tube rows cap buffer (p := zero p) bound label (by norm_num) i).self_of_nhds.comp (f := zero) p zr.contDiffAt).continuousAt.eventually_ne
      (dividedGap_positive tube rows cap buffer bound inside (height := 0) (by norm_num) i).ne'
  have traced := (ctr.continuous.continuousAt (x := p)).tendsto.eventually (trace_near hp tube rows cap buffer (p := center p) bound inside dim)
  filter_upwards [traced,axial,nz,Filter.eventually_all.mpr (gap_near tube rows cap buffer bound label height),
    Filter.eventually_all.mpr atZero,Filter.eventually_all.mpr nzZero,jac.2.continuousAt.eventually_ne jac.1.ne'] with q ht hb hspeed hg hz hden hj
  apply (ht.comp q ctr.contDiffAt).div _ hj
  apply (stretch_smooth (signedAngular_smooth tube rows cap buffer hb q.2.1) (.of_forall (angular_unit tube rows cap buffer hb)) hspeed).mul
  apply contDiffAt_prod; intro i _
  exact (hg i).div ((hz i).comp (f := zero) q zr.contDiffAt) (hden i)

end Cartan.FoldedSpliceSmoothNeighborhood
