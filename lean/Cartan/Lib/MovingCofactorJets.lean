import Cartan.Lib.MovingBaseFrameRegularity

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace Cartan.MovingCofactorJets

open SpatialHolomorphicDerivatives MovingRayControls MovingBaseFrameRegularity

abbrev SectionVec := Fin 4 → ℂ
abbrev Columns := Fin 3 → SectionVec
abbrev Second := Fin 2 → Fin 2 → SectionVec
abbrev Inputs := ℂ × SectionVec × Columns × Second × (Fin 4 → ℂ)

def cleared (args : Inputs) : ℂ :=
  let param := args.1
  let point := args.2.1
  let cols := args.2.2.1
  let jets := args.2.2.2.1
  let weights := args.2.2.2.2
  let normal := exteriorNormal cols
  let weighted := ∑ slot : Fin 4, (if slot = 2 then param else 1) * normal slot ^ 2
  let cubic := (∏ index : Fin 3, gap point index) * weights 0
  let orbit := (∑ index : Fin 3, gap normal index * ∏ other ∈ Finset.univ.erase index, gap point other) * weights 0
  let axialFactor := point 2 * weights 1
  let contraction := ∑ first : Fin 2, ∑ second : Fin 2, weightedCofactor cols param first second *
    (∑ slot : Fin 4, normal slot * jets first second slot) * (if first = 0 then 1 else weights 2) *
    (if second = 0 then 1 else weights 2)
  (axialFactor * (cubic * contraction - weighted * orbit) - 3 * cubic * weighted * normal 2 * weights 1) * weights 3

private theorem smooth_ite {domain : Type*} [NormedAddCommGroup domain] [NormedSpace ℂ domain]
    {choice : Prop} [Decidable choice] {first second : domain → ℂ} (hf : ContDiff ℂ 4 first) (hs : ContDiff ℂ 4 second) :
    ContDiff ℂ 4 (fun arg => if choice then first arg else second arg) := by by_cases condition : choice <;> simp [condition, *]

attribute [local fun_prop] smooth_ite

theorem cleared_smooth : ContDiff ℂ 4 cleared := by
  have nr (slot : Fin 4) : ContDiff ℂ 4 (fun args : Inputs => exteriorNormal args.2.2.1 slot) := by
    simp only [exteriorNormal, Matrix.det_fin_three, Matrix.of_apply]
    fun_prop
  have gpr (index : Fin 3) : ContDiff ℂ 4 (fun args : Inputs => gap args.2.1 index) := by
    fin_cases index <;> simp [gap] <;> fun_prop
  have gnr (index : Fin 3) : ContDiff ℂ 4 (fun args : Inputs => gap (exteriorNormal args.2.2.1) index) := by
    fin_cases index <;> simp [gap] <;> fun_prop
  have cw (first second : Fin 2) : ContDiff ℂ 4 (fun args : Inputs => weightedCofactor args.2.2.1 args.1 first second) := by
    simp only [weightedCofactor]
    fun_prop
  change ContDiff ℂ 4 (fun args => cleared args)
  simp only [cleared]
  fun_prop

def coordinatesAt (pair : ℝ × ℝ) : ℝ × ℝ := (Real.arcsin (√pair.1), Real.arcsin (√pair.2) / 3)

theorem coordinates_mem {pair : ℝ × ℝ} (inside : unitSquare pair.1 pair.2) : coordinatesAt pair ∈ chamber := by
  have sqlo {val : ℝ} (h : val ∈ Ioo 0 1) : √val ∈ Ioo (0 : ℝ) 1 :=
    ⟨Real.sqrt_pos.mpr h.1, by nlinarith [Real.sq_sqrt h.1.le, Real.sqrt_nonneg val, h.2]⟩
  have angle {val : ℝ} (h : val ∈ Ioo 0 1) : Real.arcsin (√val) ∈ Ioo 0 (Real.pi / 2) :=
    ⟨Real.arcsin_pos.mpr (sqlo h).1, Real.arcsin_lt_pi_div_two.mpr (sqlo h).2⟩
  exact ⟨angle inside.1, div_pos (angle inside.2).1 (by norm_num), by change Real.arcsin (√pair.2) / 3 < Real.pi / 6; linarith [(angle inside.2).2]⟩

theorem coordinates_smooth {pair : ℝ × ℝ} (inside : unitSquare pair.1 pair.2) : ContDiffAt ℝ 4 coordinatesAt pair := by
  have entry {val : ℝ} (h : val ∈ Ioo 0 1) : ContDiffAt ℝ 4 (fun arg : ℝ => Real.arcsin (√arg)) val := by
    apply (Real.contDiffAt_arcsin (by nlinarith [Real.sqrt_nonneg val]) (by nlinarith [Real.sq_sqrt h.1.le, h.2])).comp val (Real.contDiffAt_sqrt h.1.ne')
  exact ((entry inside.1).comp pair contDiffAt_fst).prodMk (((entry inside.2).comp pair contDiffAt_snd).div_const 3)

def ray (data : MovingData) := rawRay data.base data.seed data.profile

def inputs (data : MovingData) (arg : State) : Inputs :=
  let param := arg.1
  let beta := arg.2.1
  let label := arg.2.2
  let radius := Real.sin beta
  let axial := Real.cos beta
  let odd := radius * Real.sin (3 * label)
  let strip := radius ^ 3 * Real.cos (3 * label)
  (param, ray data param beta label, rawColumns (ray data param) beta label,
    (fun first second => derivAxis first (derivAxis second (ray data param)) beta label),
    ![(strip : ℂ)⁻¹, (axial : ℂ)⁻¹, (radius : ℂ)⁻¹, (odd : ℂ)⁻¹])

theorem numerator_eq (data : MovingData) (param : ℂ) (pair : ℝ × ℝ) :
    (cofactorFields data param pair.1 pair.2).numerator = cleared (inputs data (param, coordinatesAt pair)) := by
  simp only [cleared, inputs, coordinatesAt, cofactorFields, ray, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_succ, Nat.reduceAdd, Fin.reduceFinMk, Matrix.head_cons, Matrix.tail_cons, div_eq_mul_inv, apply_ite, inv_one]
  congr 1 <;> congr 1 <;> try rfl

private theorem chamber_near {point : State} (inside : point.2 ∈ chamber) : ∀ᶠ arg in 𝓝 point, arg.2 ∈ chamber :=
  continuous_snd.continuousAt.eventually (chamber_open.mem_nhds inside)

theorem first_smooth {data : MovingData} (chart : closedChart data) {point : State} (inside : point.2 ∈ chamber) (axis : Fin 2) :
    ContDiffAt ℝ 5 (uncurried (fun param => derivAxis axis (ray data param))) point :=
  contDiffAt_derivAxis (order := 5) (rawRay_smooth chart inside) axis

theorem second_smooth {data : MovingData} (chart : closedChart data) {point : State} (inside : point.2 ∈ chamber) (first second : Fin 2) :
    ContDiffAt ℝ 4 (uncurried (fun param => derivAxis first (derivAxis second (ray data param)))) point :=
  contDiffAt_derivAxis (order := 4) (first_smooth chart inside second) first

theorem first_entire {data : MovingData} (chart : closedChart data) {pair : ℝ × ℝ} (inside : pair ∈ chamber) (axis : Fin 2) :
    Differentiable ℂ (fun param => derivAxis axis (ray data param) pair.1 pair.2) := by
  intro param
  exact differentiableAt_derivAxis (point := (param, pair)) ((rawRay_smooth chart inside).of_le (by norm_num))
    (.of_forall fun arg => rawRay_entire data arg.2.1 arg.2.2 arg.1) axis

theorem second_entire {data : MovingData} (chart : closedChart data) {pair : ℝ × ℝ} (inside : pair ∈ chamber) (first second : Fin 2) :
    Differentiable ℂ (fun param => derivAxis first (derivAxis second (ray data param)) pair.1 pair.2) := by
  intro param
  exact differentiableAt_derivAxis (point := (param, pair)) ((first_smooth chart inside second).of_le (by norm_num))
    ((chamber_near (point := (param, pair)) inside).mono fun arg ha => first_entire chart ha second arg.1) first

private theorem first_coordinate {data : MovingData} (chart : closedChart data) {point : State} (inside : point.2 ∈ chamber) (axis : Fin 2) (slot : Fin 4) :
    ContDiffAt ℝ 4 (fun arg : State => derivAxis axis (ray data arg.1) arg.2.1 arg.2.2 slot) point :=
  contDiffAt_pi.mp ((first_smooth chart inside axis).of_le (m := 4) (by norm_num)) slot

theorem inputs_smooth {data : MovingData} (chart : closedChart data) {point : State} (inside : point.2 ∈ chamber) : ContDiffAt ℝ 4 (inputs data) point := by
  have sn := Real.sin_pos_of_pos_of_lt_pi inside.1.1 (by linarith [inside.1.2, Real.pi_pos])
  have cs := Real.cos_pos_of_mem_Ioo (x := point.2.1) ⟨by linarith [inside.1.1, Real.pi_pos], inside.1.2⟩
  have cs3 := Real.cos_pos_of_mem_Ioo (x := 3 * point.2.2) ⟨by linarith [inside.2.1, Real.pi_pos], by linarith [inside.2.2]⟩
  have sn3 := Real.sin_pos_of_pos_of_lt_pi (x := 3 * point.2.2) (by linarith [inside.2.1]) (by linarith [inside.2.2, Real.pi_pos])
  have lift (val : ℝ) : ContDiffAt ℝ 4 Complex.ofReal val := Complex.ofRealCLM.contDiff.contDiffAt
  have invReg (scalar : State → ℝ) (smooth : ContDiffAt ℝ 4 scalar point) (nonzero : scalar point ≠ 0) :
      ContDiffAt ℝ 4 (fun arg => ((scalar arg : ℂ)⁻¹)) point := by
    simp only [← Complex.ofReal_inv]
    exact (lift _).comp point (smooth.inv nonzero)
  have hr : ContDiffAt ℝ 4 (uncurried (ray data)) point := (rawRay_smooth chart inside).of_le (by norm_num)
  have rc := contDiffAt_pi.mp hr
  have fc := first_coordinate chart inside
  refine contDiffAt_fst.prodMk (hr.prodMk ((contDiffAt_pi.mpr ?_).prodMk ((contDiffAt_pi.mpr ?_).prodMk (contDiffAt_pi.mpr ?_))))
  · intro row
    fin_cases row
    · exact hr
    · exact (first_smooth chart inside 0).of_le (by norm_num)
    · apply contDiffAt_pi.mpr
      intro slot
      change ContDiffAt ℝ 4 (fun arg : State => derivAxis 1 (ray data arg.1) arg.2.1 arg.2.2 slot / (Real.sin arg.2.1 : ℂ)) point
      have reg : ContDiffAt ℝ 4 (fun arg : State => Real.sin arg.2.1) point := by fun_prop
      simpa only [div_eq_mul_inv] using (fc 1 slot).mul (invReg _ reg sn.ne')
  · intro first
    exact contDiffAt_pi.mpr (fun second => second_smooth chart inside first second)
  · intro index
    fin_cases index <;> dsimp only [inputs, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_one] <;>
      apply invReg <;> first | positivity | fun_prop

set_option maxHeartbeats 1200000 in
theorem inputs_entire {data : MovingData} (chart : closedChart data) {pair : ℝ × ℝ} (inside : pair ∈ chamber) :
    Differentiable ℂ (fun param => inputs data (param, pair)) := by
  have hr := rawRay_entire data pair.1 pair.2
  have fc := first_entire chart inside
  have weightReg : Differentiable ℂ (fun _ : ℂ => (inputs data (0, pair)).2.2.2.2) := differentiable_const _
  refine differentiable_id.prodMk ((show Differentiable ℂ (fun param => ray data param pair.1 pair.2) from hr).prodMk ((differentiable_pi.mpr ?_).prodMk ((differentiable_pi.mpr ?_).prodMk weightReg)))
  · intro row
    fin_cases row
    · exact hr
    · exact fc 0
    · change Differentiable ℂ (fun param slot => derivAxis 1 (ray data param) pair.1 pair.2 slot / (Real.sin pair.1 : ℂ))
      exact differentiable_pi.mpr fun slot => (differentiable_pi.mp (fc 1) slot).div_const _
  · exact fun first => differentiable_pi.mpr (fun second => second_entire chart inside first second)

def numerator (data : MovingData) (param : ℂ) : Field ℂ := fun radial angular => (cofactorFields data param radial angular).numerator

theorem numerator_smooth {data : MovingData} (chart : closedChart data) {point : State} (inside : unitSquare point.2.1 point.2.2) :
    ContDiffAt ℝ 4 (uncurried (numerator data)) point := by
  have coord : ContDiffAt ℝ 4 (fun arg : State => (arg.1, coordinatesAt arg.2)) point := contDiffAt_fst.prodMk ((coordinates_smooth inside).comp point contDiffAt_snd)
  have smooth := cleared_smooth.restrict_scalars ℝ
  have innerReg : ContDiffAt ℝ 4 (inputs data) (point.1, coordinatesAt point.2) := inputs_smooth chart (coordinates_mem inside)
  have composition := smooth.contDiffAt.comp (f := inputs data) (point.1, coordinatesAt point.2) innerReg
  apply (composition.comp (f := fun arg : State => (arg.1, coordinatesAt arg.2)) point coord).congr_of_eventuallyEq
  exact .of_forall fun arg => numerator_eq data arg.1 arg.2

theorem numerator_entire {data : MovingData} (chart : closedChart data) {pair : ℝ × ℝ} (inside : unitSquare pair.1 pair.2) :
    Differentiable ℂ (fun param => numerator data param pair.1 pair.2) := by
  intro param
  apply ((cleared_smooth.differentiable (by norm_num)).comp (inputs_entire chart (coordinates_mem inside)) param).congr_of_eventuallyEq
  exact .of_forall fun par => numerator_eq data par pair

theorem numerator_deriv_entire {data : MovingData} (chart : closedChart data) {pair : ℝ × ℝ}
    (inside : unitSquare pair.1 pair.2) (axis : Fin 2) : Differentiable ℂ (fun param => derivAxis axis (numerator data param) pair.1 pair.2) := by
  intro param
  have near : ∀ᶠ arg : State in 𝓝 (param, pair), unitSquare arg.2.1 arg.2.2 :=
    (continuous_snd : Continuous (Prod.snd : State → ℝ × ℝ)).continuousAt.eventually
      ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds (show pair ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 from inside))
  exact differentiableAt_derivAxis ((numerator_smooth chart inside).of_le (by norm_num)) (near.mono fun arg ha => numerator_entire chart ha arg.1) axis

end Cartan.MovingCofactorJets
