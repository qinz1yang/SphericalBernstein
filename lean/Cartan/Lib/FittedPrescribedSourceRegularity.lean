import Cartan.Lib.FittedPrescribedSourceIdentity
import Cartan.Lib.FoldedCofactorSpatialCalculus

noncomputable section

namespace Cartan.FittedPrescribedSourceRegularity

open Function Filter Topology Set Folded FittedTraceCofactorFrame FittedTraceRealCofactors
open FittedTraceSourceCoordinates FittedPrescribedSourceIdentity FoldedCofactorSpatialCalculus
open scoped InnerProductSpace ContDiff

private theorem inv_scale {site : ℝ × ℝ} (hr : Real.sin site.1 ≠ 0) (index : Fin 2) :
    ContDiffAt ℝ 1 (fun pos : ℝ × ℝ => (axisScale (Real.sin pos.1) index)⁻¹) site := by
  by_cases eqn : index = 0
  · simp [axisScale, eqn, contDiffAt_const]
  · simp only [axisScale, ite_eq_right eqn]
    exact contDiffAt_fst.sin.inv hr

private theorem tangent_regular {field : Field (Vec 4)} {site : ℝ × ℝ}
    (reg : ContDiffAt ℝ 4 (uncurry field) site) (hr : Real.sin site.1 ≠ 0) (index : Fin 2) :
    ContDiffAt ℝ 1 (fun pos : ℝ × ℝ => tangent field pos.1 pos.2 index) site :=
  (inv_scale hr index).smul (derivAxis_contDiffAt (order := 1) index (reg.of_le (by decide)))

private theorem second_regular {field : Field (Vec 4)} {site : ℝ × ℝ}
    (reg : ContDiffAt ℝ 4 (uncurry field) site) (hr : Real.sin site.1 ≠ 0) (first second : Fin 2) :
    ContDiffAt ℝ 1 (fun pos : ℝ × ℝ => secondJet field pos.1 pos.2 first second) site :=
  ((inv_scale hr first).mul (inv_scale hr second)).smul (derivAxis_contDiffAt (order := 1) first
    (derivAxis_contDiffAt (order := 2) second (reg.of_le (by decide))))

theorem cone_regular {field : Field (Vec 4)} {site : ℝ × ℝ}
    (reg : ContDiffAt ℝ 4 (uncurry field) site) (hr : Real.sin site.1 ≠ 0) :
    ContDiffAt ℝ 1 (uncurry (coneNormal field)) site := by
  let assemble := fun args : Vec 4 × Vec 4 × Vec 4 => FoldedMeridianCofactor.areaNormal args.1 args.2.1 args.2.2
  have law : ContDiff ℝ ∞ assemble := contDiff_iff_contDiffAt.mpr fun _ =>
    FoldedMeridianCofactor.area_smooth (by fun_prop) (by fun_prop) (by fun_prop)
  let triple := fun pos : ℝ × ℝ => (field pos.1 pos.2, tangent field pos.1 pos.2 0, tangent field pos.1 pos.2 1)
  have jet : ContDiffAt ℝ 1 triple site := (reg.of_le (by decide)).prodMk
    ((tangent_regular reg hr 0).prodMk (tangent_regular reg hr 1))
  change ContDiffAt ℝ 1 (assemble ∘ triple) site
  exact ((law.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffAt).comp site jet

private theorem minor_regular {site : ℝ × ℝ} {base : ℝ × ℝ → Vec 4} {vel : (ℝ × ℝ) → Fin 2 → Vec 4}
    (baseReg : ContDiffAt ℝ 1 base site) (velReg : ∀ index, ContDiffAt ℝ 1 (fun pos => vel pos index) site)
    (param : ℝ) (first second : Fin 2) :
    ContDiffAt ℝ 1 (fun pos => minorWeight param (base pos) (vel pos) first second) site := by
  have entry (index : Fin 2) (row col : Fin 4) : ContDiffAt ℝ 1
      (fun pos => wedgeEntry (base pos) (vel pos index) row col) site :=
    (((contDiffAt_piLp 2).mp baseReg row).mul ((contDiffAt_piLp 2).mp (velReg index) col)).sub
      (((contDiffAt_piLp 2).mp baseReg col).mul ((contDiffAt_piLp 2).mp (velReg index) row))
  apply contDiffAt_const.mul
  apply ContDiffAt.sum
  intro row _
  apply ContDiffAt.sum
  intro col _
  by_cases lt : row < col
  · simpa only [ite_eq_left lt] using (contDiffAt_const.mul (entry (opposite first) row col)).mul (entry (opposite second) row col)
  · simp only [ite_eq_right lt]
    exact contDiffAt_const

theorem defect_regular {data : MovingData} {param : ℝ} (hp : 0 < param) (tube : BufferedTube data param)
    {site : ℝ × ℝ} (inside : interior site.1 site.2) :
    ContDiffAt ℝ 1 (uncurry (defect param (compactPoint data param))) site := by
  let field := compactPoint data param
  let pt := uncurry field
  let normal := uncurry (coneNormal field)
  have reg : ContDiffAt ℝ 4 pt site := FoldedFittedForceSampling.compact_regular tube inside.1
  have hr := (sine_data inside.1).1.ne'
  have normReg : ContDiffAt ℝ 1 normal site := cone_regular reg hr
  have factors := source_factors hp tube inside
  have ptData := point_data tube inside
  have wt : ContDiffAt ℝ 1 (fun pos => weightedNormalSq param (normal pos)) site :=
    ContDiffAt.sum fun slot _ => contDiffAt_const.mul (((contDiffAt_piLp 2).mp normReg slot).pow 2)
  have contract : ContDiffAt ℝ 1 (fun pos : ℝ × ℝ => contraction param (pt pos) (normal pos)
      (tangent field pos.1 pos.2) (secondJet field pos.1 pos.2)) site :=
    ContDiffAt.sum fun first _ => ContDiffAt.sum fun second _ =>
      (minor_regular (base := pt) (vel := fun pos : ℝ × ℝ => tangent field pos.1 pos.2) (reg.of_le (by decide))
        (tangent_regular reg hr) param first second).mul (normReg.inner ℝ (second_regular reg hr first second))
  have gaps := ContDiffAt.sum (s := Finset.univ) fun idx _ =>
    (FoldedSlabPhysicalJets.gap_joint normReg idx).div (FoldedSlabPhysicalJets.gap_joint (reg.of_le (by decide)) idx) (ptData.2 idx)
  exact (((contract.div wt factors.1.ne').sub gaps).sub
    ((contDiffAt_const.mul ((contDiffAt_piLp 2).mp normReg 2)).div (((contDiffAt_piLp 2).mp reg 2).of_le (by decide)) ptData.1.ne')).div
      (normReg.norm ℝ (norm_ne_zero_iff.mp factors.2.1)) factors.2.1

private def sourceAngles (square : ℝ × ℝ) : ℝ × ℝ := (Real.arcsin (√square.1), Real.arcsin (√square.2) / 3)

private theorem angle_data {val : ℝ} (bounds : val ∈ Ioo (0 : ℝ) 1) :
    let angle := Real.arcsin (√val)
    angle ∈ Ioo (0 : ℝ) (Real.pi / 2) ∧ Real.sin angle ^ 2 = val ∧
      ContDiffAt ℝ 1 (fun arg : ℝ => Real.arcsin (√arg)) val := by
  intro angle
  have pos := Real.sqrt_pos.mpr bounds.1
  have lt : √val < 1 := (Real.sqrt_lt' one_pos).2 (by simpa using bounds.2)
  refine ⟨⟨Real.arcsin_pos.mpr pos, Real.arcsin_lt_pi_div_two.mpr lt⟩, ?_, ?_⟩
  · rw [show Real.sin angle = √val from Real.sin_arcsin (by linarith) lt.le, Real.sq_sqrt bounds.1.le]
  · exact (Real.contDiffAt_arcsin (by linarith) lt.ne).comp val (Real.contDiffAt_sqrt bounds.1.ne')

private theorem angles_mem {square : ℝ × ℝ} (inside : unitSquare square.1 square.2) :
    interior (sourceAngles square).1 (sourceAngles square).2 := by
  have angular := (angle_data inside.2).1
  exact ⟨(angle_data inside.1).1, div_pos angular.1 (by norm_num), by change Real.arcsin (√square.2) / 3 < _; linarith [angular.2]⟩

theorem stripped_regular {data : MovingData} {param : ℝ} (hp : 0 < param) (tube : BufferedTube data param)
    {square : ℝ × ℝ} (inside : unitSquare square.1 square.2) :
    DifferentiableAt ℝ (uncurry (strippedTrace data param)) square := by
  have angles : ContDiffAt ℝ 1 sourceAngles square :=
    (((angle_data inside.1).2.2.comp square contDiffAt_fst).prodMk (((angle_data inside.2).2.2.comp square contDiffAt_snd).div_const 3))
  have den : 0 < √(square.1 * square.2) := Real.sqrt_pos.mpr (mul_pos inside.1.1 inside.2.1)
  have num := (defect_regular hp tube (angles_mem inside)).comp square angles
  apply ((num.div ((contDiffAt_fst.mul contDiffAt_snd).sqrt (mul_pos inside.1.1 inside.2.1).ne') den.ne').differentiableAt
    (by decide)).congr_of_eventuallyEq
  have near : ∀ᶠ pos : ℝ × ℝ in 𝓝 square, unitSquare pos.1 pos.2 :=
    (isOpen_Ioo.prod isOpen_Ioo).mem_nhds inside
  filter_upwards [near] with pos mem
  have here := angles_mem mem
  have identity := source_eq_defect hp tube here
  rw [sourceValue, ← sine_product here] at identity
  have rEq := (angle_data mem.1).2.1
  have aEq : Real.sin (3 * (sourceAngles pos).2) ^ 2 = pos.2 := by
    change Real.sin (3 * (Real.arcsin (√pos.2) / 3)) ^ 2 = _
    rw [show 3 * (Real.arcsin (√pos.2) / 3) = Real.arcsin (√pos.2) by ring]
    exact (angle_data mem.2).2.1
  change Real.sin (sourceAngles pos).1 ^ 2 = pos.1 at rEq
  rw [rEq, aEq] at identity
  exact (eq_div_iff (Real.sqrt_pos.mpr (mul_pos mem.1.1 mem.2.1)).ne').mpr ((mul_comm ..).trans identity)

end Cartan.FittedPrescribedSourceRegularity
