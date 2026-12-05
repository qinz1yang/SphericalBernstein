import Cartan.Spec.cartan_quarter_trace_divider_regular
import Cartan.Lib.FoldedRawRaySpatialRegularity
import Cartan.Lib.FoldedCofactorSpatialCalculus

noncomputable section

open Set

namespace Cartan.Proof

open FoldedRawRaySpatialRegularity FoldedCofactorSpatialCalculus

private theorem divider_angle_facts {value : ℝ} (hv : value ∈ Ioo (0 : ℝ) 1) :
    DifferentiableAt ℝ (fun arg : ℝ => Real.arcsin (√arg)) value ∧
    Real.sin (Real.arcsin (√value)) ^ 2 = value ∧
    0 < Real.sin (Real.arcsin (√value)) ∧ 0 < Real.cos (Real.arcsin (√value)) := by
  have hpos := Real.sqrt_pos.mpr hv.1
  have hsq := Real.sq_sqrt hv.1.le
  have hlt : √value < 1 := by nlinarith [hv.2]
  have hsin := Real.sin_arcsin (show -1 ≤ √value by linarith) hlt.le
  have hasin := Real.differentiableAt_arcsin.mpr ⟨(by linarith : √value ≠ -1), hlt.ne⟩
  refine ⟨hasin.comp value (differentiableAt_id.sqrt hv.1.ne'), ?_, ?_, ?_⟩
  · rwa [hsin]
  · rwa [hsin]
  · rw [Real.cos_arcsin, hsq]
    exact Real.sqrt_pos.mpr (sub_pos.mpr hv.2)

theorem cartan_quarter_trace_divider_regular : Cartan.Spec.cartan_quarter_trace_divider_regular := by
  intro moving _ chart envelope target ht radial angularSq square
  have positive := ((envelope target ht radial angularSq square).1 target ht).1
  refine ⟨positive, ?_⟩
  let start := (radial, angularSq)
  let angles := fun arg : ℝ × ℝ => (Real.arcsin (√arg.1), Real.arcsin (√arg.2) / 3)
  let site := angles start
  obtain ⟨hrad, hradsq, hradius, hax⟩ := divider_angle_facts square.1
  obtain ⟨hang, _, _, htrig⟩ := divider_angle_facts square.2
  have hAngles : DifferentiableAt ℝ angles start := by
    have hfirst := hrad.comp (f := Prod.fst) start differentiableAt_fst
    have hsecond := hang.comp (f := Prod.snd) start differentiableAt_snd
    dsimp only [angles]
    rw [show (fun arg : ℝ × ℝ => (Real.arcsin (√arg.1), Real.arcsin (√arg.2) / 3)) =
      (fun arg : ℝ × ℝ => (Real.arcsin (√arg.1), Real.arcsin (√arg.2) * (3 : ℝ)⁻¹)) by
        simp only [div_eq_mul_inv]]
    exact hfirst.prodMk (hsecond.mul_const (3 : ℝ)⁻¹)
  have hsin : Real.sin site.1 ≠ 0 := hradius.ne'
  have hcos : Real.cos site.1 ≠ 0 := hax.ne'
  have hcos3 : Real.cos (3 * site.2) ≠ 0 := by
    change Real.cos (3 * (Real.arcsin (√angularSq) / 3)) ≠ 0
    rw [show 3 * (Real.arcsin (√angularSq) / 3) = Real.arcsin (√angularSq) by ring]
    exact htrig.ne'
  let ray := rawRay moving.base moving.seed moving.profile (target : ℂ)
  let point := fun arg : ℝ × ℝ => ray arg.1 arg.2
  let cols := fun arg : ℝ × ℝ => rawColumns ray arg.1 arg.2
  let normal := fun arg => exteriorNormal (cols arg)
  let axial := fun arg : ℝ × ℝ => point arg 2 / (Real.cos arg.1 : ℂ)
  let jacSq := fun arg => ∑ slot : Fin 4, normal arg slot ^ 2
  let weighted := fun arg => ∑ slot : Fin 4, (if slot = 2 then (target : ℂ) else 1) * normal arg slot ^ 2
  let strip := fun arg : ℝ × ℝ => Real.sin arg.1 ^ 3 * Real.cos (3 * arg.2)
  let cubic := fun arg => (∏ index : Fin 3, gap (point arg) index) / (strip arg : ℂ)
  have hRay : ContDiffAt ℝ 2 point site := by
    apply rawRay_contDiffAt moving chart
    change Real.sin (Real.arcsin (√radial)) ^ 2 ∈ Ioo (0 : ℝ) 1
    rw [hradsq]
    exact square.1
  have hpoint := differentiableAt_pi.mp (hRay.differentiableAt (by decide))
  have hcols := rawColumns_differentiableAt (ray := ray) hRay hsin
  have hnormal := exteriorNormal_differentiableAt (cols := cols) hcols
  have hAxial : DifferentiableAt ℝ axial site := quotient_differentiableAt (hpoint 2)
    (Complex.ofRealCLM.differentiableAt.comp site differentiableAt_fst.cos) (Complex.ofReal_ne_zero.mpr hcos)
  have hJac : DifferentiableAt ℝ jacSq site :=
    DifferentiableAt.fun_sum (fun slot _ => (hnormal slot).pow 2)
  have hWeighted : DifferentiableAt ℝ weighted site :=
    DifferentiableAt.fun_sum (fun slot _ => ((hnormal slot).pow 2).const_mul _)
  have hStrip : DifferentiableAt ℝ strip site := by dsimp [strip]; fun_prop
  have hStripNe : strip site ≠ 0 := mul_ne_zero (pow_ne_zero 3 hsin) hcos3
  have hGap : DifferentiableAt ℝ (fun arg => ∏ index : Fin 3, gap (point arg) index) site := by
    simp only [Fin.prod_univ_three]
    exact ((gap_differentiableAt hpoint 0).mul (gap_differentiableAt hpoint 1)).mul
      (gap_differentiableAt hpoint 2)
  have hCubic : DifferentiableAt ℝ cubic site := quotient_differentiableAt hGap
    (Complex.ofRealCLM.differentiableAt.comp site hStrip) (Complex.ofReal_ne_zero.mpr hStripNe)
  change 0 < (axial site).re * √(jacSq site).re * (weighted site).re * (cubic site).re at positive
  have hRoot : 0 < (jacSq site).re := by
    by_contra! hn
    rw [Real.sqrt_eq_zero_of_nonpos hn, mul_zero, zero_mul, zero_mul] at positive
    exact lt_irrefl _ positive
  have hJacRe : DifferentiableAt ℝ (fun arg => (jacSq arg).re) site :=
    Complex.reCLM.differentiableAt.comp site hJac
  have result := (((Complex.reCLM.differentiableAt.comp site hAxial).mul
    (hJacRe.sqrt hRoot.ne')).mul (Complex.reCLM.differentiableAt.comp site hWeighted)).mul
    (Complex.reCLM.differentiableAt.comp site hCubic)
  have hfinal := result.comp (f := angles) start hAngles
  exact hfinal

end Cartan.Proof
