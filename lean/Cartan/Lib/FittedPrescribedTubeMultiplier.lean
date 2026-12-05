import Cartan.Lib.FittedPrescribedSourceRegularity
import Cartan.Lib.FoldedSlabSourceChart
import Cartan.Lib.FoldedSixJetInverseChart
import Cartan.Lib.FoldedBarrierFittedRegularity

noncomputable section

namespace Cartan.FittedPrescribedTubeMultiplier

open Function Filter Topology Set Folded FoldedFittedForceSampling FittedTraceSourceCoordinates
open FoldedSlabSourceChart FoldedRowBanachParameter FittedPrescribedSourceIdentity
open scoped ContDiff

theorem source_regular {data : MovingData} {param : ℝ} (tube : BufferedTube data param) (site : ℝ × ℝ) :
    ContDiffAt ℝ 2 (uncurry (sourceBeta data param)) site := by
  let axis := fun pos : ℝ × ℝ => √(FoldedSlice.targetLevel pos.1)
  let lift := fun pos : ℝ × ℝ => ((0 : Parameter), (axis pos, pos.2))
  have descent := FoldedRadialRowSection.fitted_descent tube
  have positive (pos : ℝ × ℝ) := (FoldedSlice.targetLevel_mem pos.1).1
  have sq (pos : ℝ × ℝ) : axis pos ^ 2 = FoldedSlice.targetLevel pos.1 := Real.sq_sqrt (positive pos).le
  have interiorAxis : axis site ∈ Ioo (0 : ℝ) 1 :=
    ⟨Real.sqrt_pos.mpr (positive site), (Real.sqrt_lt' one_pos).2 (by simpa using (FoldedSlice.targetLevel_mem site.1).2)⟩
  have ls : ContDiffAt ℝ 2 lift site := by
    apply contDiffAt_const.prodMk (_root_.ContDiffAt.prodMk _ contDiffAt_snd)
    unfold axis
    have level : ContDiffAt ℝ 2 (fun pos : ℝ × ℝ => FoldedSlice.targetLevel pos.1) site := by
      unfold FoldedSlice.targetLevel
      fun_prop (disch := positivity)
    exact level.sqrt (positive site).ne'
  obtain ⟨branch, smooth, _, agree⟩ := latitude_chart tube descent (site := (axis site,site.2)) interiorAxis
  have descZero : FoldedSquareTube.RadialDescent (modelSection data param 0) := by
    simpa only [modelSection,SquarePerturbedInverseChart.Section,model_zero] using descent
  apply (smooth.comp (f := lift) site ls).congr_of_eventuallyEq
  filter_upwards [ls.continuousAt.tendsto agree] with pos eqn
  have here := eqn descZero
  change branch (lift pos) = latitude (modelSection data param 0) (axis pos) pos.2 at here
  rw [modelSection, SquarePerturbedInverseChart.Section, model_zero, latitude, sq] at here
  change sourceBeta data param pos.1 pos.2 = branch (lift pos)
  rw [← fitted_beta]
  exact here.symm

private theorem slice_regular {data : MovingData} {param : ℝ} (tube : BufferedTube data param)
    {site : ℝ × ℝ} (label : site.2 ∈ FoldedSquareTube.labels) :
    ContDiffAt ℝ 3 (uncurry (angularSlice data param)) site := by
  have descent := FoldedRadialRowSection.fitted_descent tube
  obtain ⟨field, smooth, germ⟩ := FoldedSixJetInverseChart.local_chart tube descent label
  have descZero : FoldedSquareTube.RadialDescent (FoldedSixJetRowChart.sectionAt data param 0) := by
    simpa only [FoldedSixJetRowChart.sectionAt, FoldedSixJetRowChart.rowsAt_zero] using descent
  have eqn := germ.self_of_nhds descZero
  rw [FoldedSixJetInverseChart.points_zero] at eqn
  have freeze : ContDiffAt ℝ 6 (fun pos : ℝ × ℝ => ((0 : Parameter),pos)) site := contDiffAt_const.prodMk contDiffAt_id
  exact ((smooth.comp site freeze).of_le (by decide)).congr_of_eventuallyEq eqn.symm

private theorem gap_regular {field : (ℝ × ℝ) → Vec 3} {site : ℝ × ℝ} (reg : ContDiffAt ℝ 1 field site)
    (idx : Fin 3) : ContDiffAt ℝ 1 (fun pos => sliceGap (field pos) idx) site := by
  have slots := (contDiffAt_piLp 2).mp reg
  fin_cases idx
  · exact slots 0
  · exact (slots 0).add (contDiffAt_const.mul (slots 1))
  · exact (slots 0).sub (contDiffAt_const.mul (slots 1))

theorem curvature_regular {data : MovingData} {param : ℝ} (tube : BufferedTube data param)
    {site : ℝ × ℝ} (chamber : site.2 ∈ Ioo (0 : ℝ) (Real.pi / 6)) (idx : Fin 4) :
    ContDiffAt ℝ 1 (fun pos : ℝ × ℝ => (measureSlice (angularSlice data param) param pos.1 pos.2).curv idx) site := by
  let points := angularSlice data param
  have label : site.2 ∈ FoldedSquareTube.labels := ⟨by linarith [chamber.1, Real.pi_pos], chamber.2.le⟩
  have chart := Proof.folded_square_reference_chart data param tube (FoldedRadialRowSection.fitted_descent tube)
  have pts : ContDiffAt ℝ 3 (uncurry points) site := slice_regular tube label
  have tangent : ContDiffAt ℝ 2 (uncurry (derivAxis 1 points)) site :=
    FoldedCofactorSpatialCalculus.derivAxis_contDiffAt (order := 2) 1 pts
  have accel := FoldedCofactorSpatialCalculus.derivAxis_contDiffAt (order := 1) 1 tangent
  have normal : ContDiffAt ℝ 1 (uncurry (sliceNormal points)) site :=
    SquareRoundSpatialModel.direction_regular (SquarePerturbedInverseChart.cross_regular (pts.of_le (by decide))
      (tangent.of_le (by decide))) (FoldedBarrierFittedRegularity.cross_ne tube chart site.1 label)
  have sheet := (tube.regular site.1 site.2 0 chamber (by norm_num)).1
  have len : 0 < ‖derivAxis 1 points site.1 site.2‖ := sheet.1
  refine Fin.cases ?_ (fun index => ?_) idx
  · exact (accel.inner ℝ normal).div (((tangent.of_le (by decide)).norm ℝ (norm_pos_iff.mp len)).pow 2) (pow_ne_zero 2 len.ne')
  · exact (gap_regular normal index).neg.div (gap_regular (pts.of_le (by decide)) index) (sheet.2.2.1 index).ne'

theorem conversion_regular {data : MovingData} {param : ℝ} (hp : 0 < param) (tube : BufferedTube data param)
    {coord : Coords 6} (chamber : coord 1 ∈ Ioo (0 : ℝ) (Real.pi / 6)) (small : |coord 2| ≤ 1 / 2 ^ 15) :
    DifferentiableAt ℝ (conversion data param true) coord := by
  let site := (coord 0,coord 1)
  let beta := sourceBeta data param site.1 site.2
  let select := fun pos : Coords 6 => (pos 0,pos 1)
  let foot := fun pos : Coords 6 => (sourceBeta data param (pos 0) (pos 1), pos 1)
  let field := compactPoint data param
  have sel : ContDiffAt ℝ 1 select coord := by dsimp only [select]; fun_prop
  have betaReg := ((source_regular tube site).of_le (by decide : (1 : ℕ∞ω) ≤ 2)).comp (f := select) coord sel
  have feet : ContDiffAt ℝ 1 foot coord := betaReg.prodMk (by fun_prop)
  have inside : interior beta site.2 := ⟨source_interior tube _ _,chamber⟩
  have compact : ContDiffAt ℝ 4 (uncurry field) (beta,site.2) := compact_regular tube inside.1
  have nReg := FittedPrescribedSourceRegularity.cone_regular compact (sine_data inside.1).1.ne'
  have facts := source_factors hp tube inside
  have normReg := SquareRoundSpatialModel.direction_regular nReg (norm_ne_zero_iff.mp facts.2.1)
  have compactN : ContDiffAt ℝ 1 (uncurry (compactNormal field)) (beta,site.2) := by
    apply normReg.congr_of_eventuallyEq
    have near : ∀ᶠ pos : ℝ × ℝ in 𝓝 (beta,site.2), 0 < Real.sin pos.1 :=
      (Real.continuous_sin.comp continuous_fst).continuousAt.eventually (lt_mem_nhds (sine_data inside.1).1)
    filter_upwards [near] with pos hs using FittedTraceSphericalFrame.normal_direction hs
  have yReg := (((contDiffAt_piLp 2).mp (compact.of_le (by decide : (1 : ℕ∞ω) ≤ 4))) 2).comp (f := foot) coord feet
  have nyReg := ((contDiffAt_piLp 2).mp compactN 2).comp (f := foot) coord feet
  have ySq : field beta site.2 2 ^ 2 < 1 := (FoldedFittedZeroHeight.selected_level tube site.1 site.2).trans_lt
    (FoldedSlice.targetLevel_mem site.1).2
  have num := (contDiffAt_const.sub (yReg.pow 2)).sqrt (sub_pos.mpr ySq).ne'
  have den := (contDiffAt_const.sub (contDiffAt_const.mul (nyReg.pow 2))).sqrt (Real.sqrt_pos.mp facts.2.2).ne'
  have angle : ContDiffAt ℝ 1 (fun pos : Coords 6 => pos 2) coord := by fun_prop
  let stretch := fun (idx : Fin 4) (pos : Coords 6) => Real.cos (pos 2) -
    (measureSlice (angularSlice data param) param (pos 0) (pos 1)).curv idx * Real.sin (pos 2)
  have each (idx : Fin 4) : ContDiffAt ℝ 1 (stretch idx) coord :=
    angle.cos.sub (((curvature_regular tube (site := site) chamber idx).comp (f := select) coord sel).mul angle.sin)
  have vol : ContDiffAt ℝ 1 (fun pos => ∏ idx, stretch idx pos) coord := by
    simp only [Fin.prod_univ_four]
    exact (((each 0).mul (each 1)).mul (each 2)).mul (each 3)
  have stretches := (tube.regular (coord 0) (coord 1) (coord 2) chamber small).1.2.2.2.2.2
  exact (((num.div den facts.2.2.ne').div vol (Finset.prod_ne_zero_iff.mpr fun idx _ => (stretches idx).ne')).differentiableAt (by decide))

end Cartan.FittedPrescribedTubeMultiplier
