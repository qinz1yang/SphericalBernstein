import Cartan.Defs
import Cartan.Lib.PhysicalJetWeakEquation
import Cartan.Lib.ScalarElliptic.Moser.WeakFormulation.SmoothTests
import Mathlib.Analysis.InnerProductSpace.ProdL2

noncomputable section

open MeasureTheory Filter Set DeGiorgi
open scoped ContDiff InnerProductSpace Topology

namespace Cartan.BallDirichletTestEnergy

variable {dim : ℕ}

abbrev EnergyPair (domain : Set (Vec dim)) := WithLp 2
  (Lp ℝ 2 (volume.restrict domain) × Lp (Vec dim) 2 (volume.restrict domain))

variable {domain : Set (Vec dim)}

theorem smoothGradField_eq_gradient (test : Vec dim → ℝ) : smoothGradField test = gradient test := by
  ext point index
  change fderiv ℝ test point (EuclideanSpace.single index 1) = _
  rw [← inner_gradient_left, EuclideanSpace.inner_single_right]
  simp

def testPair (opened : IsOpen domain) {test : Vec dim → ℝ} (good : IsSmoothTestOn domain test) :
    EnergyPair domain := WithLp.toLp 2 (smoothFunToLp opened good, smoothGradToLp opened good)

theorem testPair_value (opened : IsOpen domain) {test : Vec dim → ℝ}
    (good : IsSmoothTestOn domain test) :
    (testPair opened good).fst =ᵐ[volume.restrict domain] test := (smoothTestWitness opened good).memLp.coeFn_toLp

theorem testPair_gradient (opened : IsOpen domain) {test : Vec dim → ℝ}
    (good : IsSmoothTestOn domain test) :
    (testPair opened good).snd =ᵐ[volume.restrict domain] gradient test := by
  rw [← smoothGradField_eq_gradient]
  exact (smoothTestWitness opened good).weakGrad_memLp.coeFn_toLp

variable [NeZero dim]

def smoothPairs (opened : IsOpen domain) : Submodule ℝ (EnergyPair domain) where
  carrier := {pair | ∃ test, ∃ good : IsSmoothTestOn domain test, testPair opened good = pair}
  zero_mem' := ⟨_, IsSmoothTestOn.zero, congrArg (WithLp.toLp 2) <| Prod.ext (smoothFunToLp_zero opened)
    (smoothGradToLp_zero opened)⟩
  add_mem' := by
    rintro _ _ ⟨_, first, rfl⟩ ⟨_, second, rfl⟩
    exact ⟨_, first.add second, congrArg (WithLp.toLp 2) <| Prod.ext (smoothFunToLp_add opened first second)
      (smoothGradToLp_add opened first second)⟩
  smul_mem' := by
    rintro scalar _ ⟨_, good, rfl⟩
    exact ⟨_, good.smul scalar, congrArg (WithLp.toLp 2) <| Prod.ext (smoothFunToLp_smul opened scalar good)
      (smoothGradToLp_smul opened scalar good)⟩

abbrev energySpace (opened : IsOpen domain) := (smoothPairs opened).topologicalClosure

theorem testPair_mem (opened : IsOpen domain) {test : Vec dim → ℝ} (good : IsSmoothTestOn domain test) :
    testPair opened good ∈ energySpace opened :=
  (smoothPairs opened).le_topologicalClosure ⟨_, good, rfl⟩

theorem testPair_poincare {center : Vec dim} {radius : ℝ} (positive : 0 < radius)
    {test : Vec dim → ℝ} (good : IsSmoothTestOn (Metric.ball center radius) test) :
    ‖(testPair Metric.isOpen_ball good).fst‖ ≤ 2 * radius * ‖(testPair Metric.isOpen_ball good).snd‖ := by
  let domain := Metric.ball center radius
  let μ := volume.restrict domain
  let pair := testPair Metric.isOpen_ball good
  let axis : Vec dim := EuclideanSpace.single (0 : Fin dim) 1
  let coord : Vec dim → ℝ := fun point => point 0 - center 0
  have coordReg : ContDiff ℝ 1 coord := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin dim)).contDiff.sub contDiff_const
  have coordDer (point : Vec dim) : fderiv ℝ coord point axis = 1 := by
    change fderiv ℝ (fun point : Vec dim => (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin dim)) point - center 0) point axis = 1
    rw [((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin dim)).hasFDerivAt.sub_const _).fderiv]
    simp [axis]
  have normAxis : ‖axis‖ = 1 := by simp [axis]
  have coordBound {point} (inside : point ∈ domain) : ‖coord point‖ ≤ radius := by
    calc
      ‖coord point‖ = ‖(point - center) (0 : Fin dim)‖ := rfl
      _ ≤ ‖point - center‖ := PiLp.norm_apply_le _ _
      _ ≤ radius := (show ‖point - center‖ < radius by simpa [domain, Metric.mem_ball, dist_eq_norm] using inside).le
  let weighted := fun point => coord point * fderiv ℝ test point axis
  have reg : ContDiff ℝ 1 test := good.1.of_le (by norm_cast)
  have weightedCont : Continuous weighted :=
    coordReg.continuous.mul ((reg.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have pointBound : ∀ᵐ point ∂μ, ‖weighted point‖ ≤ radius * ‖pair.snd point‖ := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet, testPair_gradient Metric.isOpen_ball good]
      with point inside gradEq
    dsimp only [weighted]
    rw [norm_mul, show pair.snd point = gradient test point from gradEq]
    apply mul_le_mul (coordBound inside) _ (norm_nonneg _) positive.le
    simpa [normAxis, DivergenceJets.norm_fderiv_eq_norm_gradient] using (fderiv ℝ test point).le_opNorm axis
  have memWeighted := (Lp.memLp pair.snd).of_le_mul weightedCont.aestronglyMeasurable pointBound
  let weightedLp := memWeighted.toLp weighted
  have weightedBound : ‖weightedLp‖ ≤ radius * ‖pair.snd‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [memWeighted.coeFn_toLp, pointBound] with point pointEq h using pointEq ▸ h
  have parts := DivergenceJets.integralByPartsOn (domain := domain) Metric.isOpen_ball coordReg.contDiffOn
    (reg.mul reg) good.2.1.mul_left ((tsupport_mul_subset_left (f := test) (g := test)).trans good.2.2) axis
  have identity : ‖pair.fst‖ ^ 2 = -(2 * inner ℝ pair.fst weightedLp) := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def, ← integral_const_mul]
    have left : (∫ point, inner ℝ (pair.fst point) (pair.fst point) ∂μ) =
        ∫ point in domain, fderiv ℝ coord point axis * (test point * test point) := by
      apply integral_congr_ae
      filter_upwards [testPair_value Metric.isOpen_ball good] with point pointEq
      simp [coordDer, show pair.fst point = test point from pointEq, pow_two]
    have right : (∫ point, 2 * inner ℝ (pair.fst point) (weightedLp point) ∂μ) =
        ∫ point in domain, coord point * fderiv ℝ (fun loc => test loc * test loc) point axis := by
      apply integral_congr_ae
      filter_upwards [testPair_value Metric.isOpen_ball good, memWeighted.coeFn_toLp] with point valEq weightEq
      rw [show pair.fst point = test point from valEq, show weightedLp point = weighted point from weightEq]
      change _ = coord point * (fderiv ℝ (test * test) point) axis
      rw [((reg.differentiable one_ne_zero point).hasFDerivAt.mul (reg.differentiable one_ne_zero point).hasFDerivAt).fderiv]
      simp [weighted, smul_eq_mul]
      ring
    rw [left, right, parts, neg_neg]
  by_cases vanish : ‖pair.fst‖ = 0
  · change ‖pair.fst‖ ≤ 2 * radius * ‖pair.snd‖
    rw [vanish]
    positivity
  have est := abs_real_inner_le_norm pair.fst weightedLp
  have est' := mul_le_mul_of_nonneg_left weightedBound (norm_nonneg pair.fst)
  change ‖pair.fst‖ ≤ 2 * radius * ‖pair.snd‖
  apply le_of_mul_le_mul_left (a := ‖pair.fst‖) _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm vanish))
  nlinarith [neg_le_abs (inner ℝ pair.fst weightedLp)]

theorem energySpace_poincare {center : Vec dim} {radius : ℝ} (positive : 0 < radius)
    (pair : energySpace (Metric.isOpen_ball (x := center) (ε := radius))) :
    ‖pair.val.fst‖ ≤ 2 * radius * ‖pair.val.snd‖ := by
  have belong : pair.val ∈ closure (smoothPairs (domain := Metric.ball center radius) Metric.isOpen_ball : Set _) := by
    rw [← Submodule.topologicalClosure_coe]
    exact pair.property
  apply closure_minimal (t := {pair : EnergyPair (Metric.ball center radius) | ‖pair.fst‖ ≤ 2 * radius * ‖pair.snd‖}) _ _ belong
  · rintro _ ⟨_, good, rfl⟩
    exact testPair_poincare positive good
  · exact isClosed_le (WithLp.continuous_fst 2 _ _).norm (continuous_const.mul (WithLp.continuous_snd 2 _ _).norm)

end Cartan.BallDirichletTestEnergy
