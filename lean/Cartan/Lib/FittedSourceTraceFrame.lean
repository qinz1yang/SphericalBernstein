import Cartan.Lib.FoldedSourceTraceJets
import Cartan.Lib.FoldedRadialRowSection
import Cartan.Lib.FoldedEndpointRadialChartRank
import Cartan.Proof.buffered_meridian_signed_axial_slope
import Cartan.Proof.folded_square_reference_chart
import Cartan.Proof.folded_square_parallel_gaps

noncomputable section

open Set Function Filter
open scoped ContDiff Topology InnerProductSpace

namespace Cartan.FittedSourceTraceFrame

open Folded FoldedSourceTraceJets FoldedRowBanachParameter FoldedSquareTube FoldedMeridianCofactor
open FoldedPhysicalParallelCoordinates FoldedPhysicalCenterFrame FoldedBufferRadialRecovery

set_option maxHeartbeats 1200000

abbrev sectionAt (data : MovingData) (param : ℝ) := roundSection data (fittedRows data param)

def entry (data : MovingData) (param : ℝ) (site : Site) := sectionAt data param site.1 site.2 2

def factor (param value : ℝ) := √(1 - coordinate param value ^ 2)

theorem entry_bounds {data : MovingData} {param : ℝ} (tube : BufferedTube data param) {site : Site}
    (hb : site.1 ∈ band) : 0 < entry data param site ∧ entry data param site ^ 2 < 1 := by
  have hr := radial_mem hb
  have valid := Ioo_subset_Icc_self hr
  have sine := Real.sin_pos_of_pos_of_lt_pi hb.1 (by linarith [hb.2, Real.pi_pos])
  have cosine := Real.cos_pos_of_mem_Ioo (show site.1 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) from
    ⟨by linarith [hb.1, Real.pi_pos], hb.2⟩)
  have desc := FoldedRadialRowSection.fitted_descent tube
  refine ⟨?_, ?_⟩
  · rw [entry, sectionAt, FittedSquareLevels.fitted_compact, FoldedSlice.compactPoint_axial _ _ _ _ sine.le]
    exact mul_pos cosine (FittedSquareLevels.radial_facts tube site.2 valid).2.1
  · have decreasing := SquareRadialSelector.strictAnti desc site.2 (left_mem_Icc.mpr zero_le_one) valid hr.1
    dsimp only at decreasing
    rw [(SquareRadialSelector.level_data desc site.2).1] at decreasing
    simpa only [SquareRadialSelector.level, SquareRadialSelector.beta, beta_of_radius (Ioo_subset_Icc_self hb), entry, sectionAt] using decreasing

theorem entry_regular {data : MovingData} {param : ℝ} (tube : BufferedTube data param) {site : Site}
    (hb : site.1 ∈ band) : ContDiffAt ℝ 2 (uncurry (sectionAt data param)) site := by
  let lift := fun arg : Site => (((0 : Parameter),arg.1),arg.2)
  have hs := (compact_regular (point := lift site) tube hb).comp (f := lift) site (by dsimp [lift]; fun_prop)
  simpa only [lift, joined, rowsAt, model_zero, Function.comp_def, uncurry_def, sectionAt] using hs

theorem fitted_recovery {data : MovingData} {param : ℝ} (tube : BufferedTube data param) {site : Site}
    (hb : site.1 ∈ band) : fittedPoints data param (entry data param site ^ 2) site.2 =
      direction (FoldedSlice.nonaxial (sectionAt data param site.1 site.2)) := by
  have upper := (entry_bounds tube hb).2
  have betaEq := beta_of_radius (Ioo_subset_Icc_self hb)
  have eqn : SquareRadialSelector.level (sectionAt data param) (Real.sin site.1 ^ 2) site.2 = entry data param site ^ 2 := by
    simp only [SquareRadialSelector.level, SquareRadialSelector.beta, betaEq, entry]
  have rootEq := SquareRadialSelector.eq_root (FoldedRadialRowSection.fitted_descent tube)
    ⟨sq_nonneg _, upper.le⟩ (radius_mem _) eqn
  rw [fittedPoints, SquareRadialSelector.slice_eq, ← rootEq, SquareRadialSelector.beta, betaEq]

def lift (data : MovingData) (param : ℝ) (site : Site) : ℝ × Vec 3 :=
  (site.1, fittedPoints data param (site.1 ^ 2) site.2)

theorem packed {data : MovingData} {param : ℝ} (hp : 0 < param) (tube : BufferedTube data param) {site : Site}
    (hb : site.1 ∈ band) : dilatedSection param (sectionAt data param) site.1 site.2 =
      pack param (lift data param (entry data param site, site.2)) := by
  change _ = pack param (entry data param site, fittedPoints data param (entry data param site ^ 2) site.2)
  rw [fitted_recovery tube hb]
  exact dilate_as_pack hp (sectionAt data param) site.1 site.2 (compact_unit tube _ _ _) (entry_bounds tube hb).2

theorem lift_regular_rank {data : MovingData} {param : ℝ} (tube : BufferedTube data param)
    {value label : ℝ} (hv : value ^ 2 ∈ Ioo (0 : ℝ) 1) (hl : label ∈ labels) :
    DifferentiableAt ℝ (lift data param) (value,label) ∧ Injective (fderiv ℝ (lift data param) (value,label)) := by
  have hco : value ^ 2 ∈ Ico (0 : ℝ) 1 := ⟨hv.1.le,hv.2⟩
  obtain ⟨chart, smooth, agrees⟩ := FittedSquareInverse.local_chart tube hco label
  let sq := fun arg : Site => (arg.1 ^ 2,arg.2)
  have hs : ContDiffAt ℝ 2 sq (value,label) := by dsimp [sq]; fun_prop
  have rayReg : ContDiffAt ℝ 2 (fun arg : Site => fittedPoints data param (arg.1 ^ 2) arg.2) (value,label) := by
    apply (smooth.comp (f := sq) (value,label) hs).congr_of_eventuallyEq
    filter_upwards [hs.continuousAt.tendsto agrees] with arg eqn using eqn (sq_nonneg _)
  have hd : DifferentiableAt ℝ (lift data param) (value,label) :=
    differentiableAt_fst.prodMk (rayReg.differentiableAt (by decide))
  refine ⟨hd, FoldedEndpointRadialChartRank.cylindrical_rank hd (ContinuousLinearMap.fst ℝ ℝ (Vec 3))
    (hasDerivAt_id value) one_ne_zero (EventuallyEq.rfl) ?_⟩
  have dl := ((FittedSquareInverse.label_regular tube hco label).differentiableAt (by decide)).hasDerivAt
  have along : HasDerivAt (fun angle => lift data param (value,angle))
      (0,deriv (fittedPoints data param (value ^ 2)) label) label := (hasDerivAt_const _ value).prodMk dl
  rw [along.deriv]
  exact fun eqn => FittedSquareMeridians.immersed tube hco hl (congrArg Prod.snd eqn)

theorem physical_rank {data : MovingData} {param : ℝ} (hp : 0 < param) (tube : BufferedTube data param)
    {site : Site} (hb : site.1 ∈ band) (hl : site.2 ∈ labels) :
    Injective (fderiv ℝ (uncurry (dilatedSection param (sectionAt data param))) site) := by
  let key := fun arg : Site => (entry data param arg,arg.2)
  have reg := entry_regular tube hb
  have ent : ContDiffAt ℝ 2 (entry data param) site := (contDiffAt_piLp 2).mp reg 2
  have ks : DifferentiableAt ℝ key site := (ent.differentiableAt (by decide)).prodMk differentiableAt_snd
  have neg := Proof.buffered_meridian_signed_axial_slope _ (FoldedRadialRowSection.fitted_descent tube)
    site ⟨⟨hb.1,hb.2.le⟩,hl⟩ (reg.of_le (by decide))
  have kr : Injective (fderiv ℝ key site) :=
    FoldedEndpointRadialChartRank.radial_coordinates_rank (scalar := entry data param) (ent.differentiableAt (by decide)) neg
  have bounds := entry_bounds tube hb
  obtain ⟨ls,lr⟩ := lift_regular_rank tube (value := entry data param site) ⟨sq_pos_of_pos bounds.1,bounds.2⟩ hl
  let sectionMap := uncurry (dilatedSection param (sectionAt data param))
  have germ : sectionMap =ᶠ[𝓝 site] pack param ∘ (lift data param ∘ key) := by
    have near : ∀ᶠ arg : Site in 𝓝 site, arg.1 ∈ band := continuousAt_fst.eventually_mem (Ioo_mem_nhds hb.1 hb.2)
    filter_upwards [near] with arg inside
    simpa only [sectionMap, uncurry_def, key, comp_apply] using packed hp tube (site := arg) inside
  change Injective (fderiv ℝ sectionMap site)
  rw [germ.fderiv_eq, fderiv_comp site ((pack_smooth hp (p := lift data param (key site)) bounds.2).differentiableAt (by simp))
    (ls.comp site ks), fderiv_comp site ls ks]
  exact (pack_injective_deriv hp (p := lift data param (key site)) bounds.2).comp (lr.comp kr)

theorem physical_gap {data : MovingData} {param : ℝ} (hp : 0 < param) (tube : BufferedTube data param)
    {site : Site} (hb : site.1 ∈ band) (index : Fin 3) :
    gap (dilatedSection param (sectionAt data param) site.1 site.2).ofLp index =
      factor param (entry data param site) * sliceGap (fittedPoints data param (entry data param site ^ 2) site.2) index := by
  rw [packed hp tube hb]
  fin_cases index <;> simp [lift, factor, pack, sliceGap, gap] <;> ring

theorem gap_control {data : MovingData} {param : ℝ} (hp : 0 < param) (tube : BufferedTube data param) :
    ∃ lower : ℝ, 0 < lower ∧ ∀ site : Site, site.1 ∈ band → site.2 ∈ labels → ∀ index : Fin 3,
      factor param (entry data param site) * lower * sourceGap site.2 index ≤
        gap (dilatedSection param (sectionAt data param) site.1 site.2).ofLp index := by
  have chart := Proof.folded_square_reference_chart data param tube (FoldedRadialRowSection.fitted_descent tube)
  obtain ⟨lower, pos, bounds⟩ := Proof.folded_square_parallel_gaps data param tube chart
  refine ⟨lower,pos,fun site hb hl index => ?_⟩
  have g := bounds _ ⟨sq_nonneg _,(entry_bounds tube hb).2⟩ (site.2,0) ⟨hl, by constructor <;> norm_num⟩ index
  rw [physical_gap hp tube hb, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  simpa only [strip, parallelSlice, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero] using g

end Cartan.FittedSourceTraceFrame
