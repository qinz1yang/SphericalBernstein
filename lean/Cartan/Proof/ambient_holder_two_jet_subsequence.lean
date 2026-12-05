import Cartan.Spec.ambient_holder_two_jet_subsequence
import Cartan.Lib.ScalarElliptic.Calculus.Compactness.ArzelaAscoli
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

noncomputable section

open Filter Set Topology
open scoped NNReal

namespace Cartan.Proof

private def currySecond (dim : ℕ) :
    (ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Vec dim) ℝ) ≃ₗᵢ[ℝ]
      (Vec dim →L[ℝ] Vec dim →L[ℝ] ℝ) :=
  (continuousMultilinearCurryRightEquiv' ℝ 1 (Vec dim) ℝ).trans
    (continuousMultilinearCurryFin1 ℝ (Vec dim) (Vec dim →L[ℝ] ℝ))

private theorem currySecond_iterated {dim : ℕ} (height : Vec dim → ℝ) (point : Vec dim) :
    currySecond dim (iteratedFDeriv ℝ 2 height point) = fderiv ℝ (fderiv ℝ height) point := by
  ext direction other
  simp [currySecond, iteratedFDeriv_two_apply]

private theorem limitDerivative {dim : ℕ} {Value : Type*}
    [NormedAddCommGroup Value] [NormedSpace ℝ Value]
    {values : ℕ → Vec dim → Value} {limit : Vec dim → Value}
    {derivatives : ℕ → Vec dim → Vec dim →L[ℝ] Value}
    {limitDeriv : Vec dim → Vec dim →L[ℝ] Value}
    (valueConv : TendstoLocallyUniformly values limit atTop)
    (derivConv : TendstoLocallyUniformly derivatives limitDeriv atTop)
    (hasDeriv : ∀ index point, HasFDerivAt (values index) (derivatives index point) point)
    (point : Vec dim) : HasFDerivAt limit (limitDeriv point) point :=
  hasFDerivAt_of_tendstoLocallyUniformlyOn isOpen_univ derivConv.tendstoLocallyUniformlyOn
    (fun index place _ => hasDeriv index place)
    (fun place _ => valueConv.tendstoLocallyUniformlyOn.tendsto_at (mem_univ place))
    (mem_univ point)

theorem ambient_holder_two_jet_subsequence : Cartan.Spec.ambient_holder_two_jet_subsequence := by
  intro dim exponent bound exponentPos _ boundNonneg heights regular estimates
  let first := fun index => fderiv ℝ (heights index)
  let second := fun index => fderiv ℝ (first index)
  have firstRegular (index : ℕ) : ContDiff ℝ 1 (first index) :=
    (regular index).fderiv_right (by decide)
  have valueBound (index : ℕ) (point : Vec dim) : ‖heights index point‖ ≤ bound := by
    simpa only [norm_iteratedFDeriv_zero] using
      (estimates index).bounded 0 (by decide) point (mem_univ point)
  have firstBound (index : ℕ) (point : Vec dim) : ‖first index point‖ ≤ bound := by
    simpa only [norm_iteratedFDeriv_one] using
      (estimates index).bounded 1 (by decide) point (mem_univ point)
  have secondBound (index : ℕ) (point : Vec dim) : ‖second index point‖ ≤ bound := by
    change ‖fderiv ℝ (fderiv ℝ (heights index)) point‖ ≤ bound
    rw [← currySecond_iterated, LinearIsometryEquiv.norm_map]
    exact (estimates index).bounded 2 le_rfl point (mem_univ point)
  have secondMod (index : ℕ) (point other : Vec dim) :
      dist (second index point) (second index other) ≤ bound * dist point other ^ exponent := by
    change dist (fderiv ℝ (fderiv ℝ (heights index)) point)
      (fderiv ℝ (fderiv ℝ (heights index)) other) ≤ _
    rw [← currySecond_iterated (heights index) point, ← currySecond_iterated (heights index) other,
      (currySecond dim).isometry.dist_eq]
    simpa only [dist_eq_norm] using
      (estimates index).holder point (mem_univ point) other (mem_univ other)
  let constant : ℝ≥0 := ⟨bound, boundNonneg⟩
  have valueLip (index : ℕ) : LipschitzWith constant (heights index) :=
    lipschitzWith_of_nnnorm_fderiv_le ((regular index).differentiable (by decide))
      (fun point => firstBound index point)
  have firstLip (index : ℕ) : LipschitzWith constant (first index) :=
    lipschitzWith_of_nnnorm_fderiv_le ((firstRegular index).differentiable (by decide))
      (fun point => secondBound index point)
  let fields := fun index (point : Vec dim) =>
    ((heights index point, first index point), second index point)
  have equi : UniformEquicontinuous fields := by
    refine Metric.uniformEquicontinuous_of_continuity_modulus
      (fun radius : ℝ => max (bound * radius) (bound * radius ^ exponent)) ?_ fields ?_
    · have cont : ContinuousAt
          (fun radius : ℝ => max (bound * radius) (bound * radius ^ exponent)) 0 :=
        (continuousAt_const.mul continuousAt_id).max (continuousAt_const.mul
          (Real.continuousAt_rpow_const 0 exponent (.inr exponentPos.le)))
      simpa [Real.zero_rpow exponentPos.ne'] using cont.tendsto
    · intro point other index
      exact max_le_max (max_le ((valueLip index).dist_le_mul point other)
        ((firstLip index).dist_le_mul point other)) (secondMod index point other)
  let maps : ℕ → C(Vec dim, (ℝ × (Vec dim →L[ℝ] ℝ)) × (Vec dim →L[ℝ] Vec dim →L[ℝ] ℝ)) :=
    fun index => ⟨fields index, equi.equicontinuous.continuous index⟩
  have bounded (point : Vec dim) : ∃ cap : ℝ, ∀ index, ‖maps index point‖ ≤ cap :=
    ⟨bound, fun index => max_le (max_le (valueBound index point) (firstBound index point))
      (secondBound index point)⟩
  obtain ⟨subseq, limit, strict, compactConv⟩ :=
    DifferentialGeometry.CheegerGromovCompactness.arzelaAscoli_subseq_vec
      (X := Vec dim) (V := (ℝ × (Vec dim →L[ℝ] ℝ)) × (Vec dim →L[ℝ] Vec dim →L[ℝ] ℝ))
      maps equi.equicontinuous bounded
  have allConv : TendstoLocallyUniformly (fun index => fields (subseq index)) limit atTop :=
    tendstoLocallyUniformly_iff_forall_isCompact.mpr compactConv
  have jetConv : TendstoLocallyUniformly
      (fun index point => (heights (subseq index) point, first (subseq index) point))
      (fun point => (limit point).1) atTop :=
    uniformContinuous_fst.comp_tendstoLocallyUniformly allConv
  have valueConv : TendstoLocallyUniformly (fun index => heights (subseq index))
      (fun point => (limit point).1.1) atTop :=
    uniformContinuous_fst.comp_tendstoLocallyUniformly jetConv
  have firstConv : TendstoLocallyUniformly (fun index => first (subseq index))
      (fun point => (limit point).1.2) atTop :=
    uniformContinuous_snd.comp_tendstoLocallyUniformly jetConv
  have secondConv : TendstoLocallyUniformly (fun index => second (subseq index))
      (fun point => (limit point).2) atTop :=
    uniformContinuous_snd.comp_tendstoLocallyUniformly allConv
  have hasFirst := limitDerivative valueConv firstConv (fun index point =>
    ((regular (subseq index)).differentiable (by decide) point).hasFDerivAt)
  have hasSecond := limitDerivative firstConv secondConv (fun index point =>
    ((firstRegular (subseq index)).differentiable (by decide) point).hasFDerivAt)
  have limitRegular : ContDiff ℝ 2 (fun point => (limit point).1.1) :=
    (contDiff_succ_iff_hasFDerivAt (n := 1)).2 ⟨_,
      (contDiff_succ_iff_hasFDerivAt (n := 0)).2 ⟨_,
        contDiff_zero.mpr (continuous_snd.comp limit.continuous), hasSecond⟩, hasFirst⟩
  refine ⟨subseq, _, limitRegular, strict, ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mpr ?_⟩
  change TendstoLocallyUniformly _ (fun point => ((limit point).1.1,
    fderiv ℝ (fun place => (limit place).1.1) point)) atTop
  simp_rw [fun point => (hasFirst point).fderiv]
  exact jetConv

end Cartan.Proof
