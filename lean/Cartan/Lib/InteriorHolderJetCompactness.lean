import Cartan.Defs
import Cartan.Lib.EllipticInteriorRegularity
import Cartan.Lib.ScalarElliptic.Calculus.Compactness.ArzelaAscoli

noncomputable section

open Filter Set Metric Topology

namespace Cartan.InteriorHolderJetCompactness

open EllipticRegularity

abbrev SecondJet (dim : ℕ) :=
  (ℝ × (Vec dim →L[ℝ] ℝ)) × (Vec dim →L[ℝ] Vec dim →L[ℝ] ℝ)

def secondJet {dim : ℕ} (field : Vec dim → ℝ) (point : Vec dim) : SecondJet dim :=
  ((field point, fderiv ℝ field point), fderiv ℝ (fderiv ℝ field) point)

private def curryHessian (dim : ℕ) :=
  (continuousMultilinearCurryRightEquiv' ℝ 1 (Vec dim) ℝ).trans
    (continuousMultilinearCurryFin1 ℝ (Vec dim) (Vec dim →L[ℝ] ℝ))

private theorem curry_hessian {dim : ℕ} (field : Vec dim → ℝ) (point : Vec dim) :
    curryHessian dim (iteratedFDeriv ℝ 2 field point) = fderiv ℝ (fderiv ℝ field) point := by
  ext direction other
  simp [curryHessian, iteratedFDeriv_two_apply]

theorem exists_uniform_jet_subsequence {dim : ℕ} {domain carrier : Set (Vec dim)}
    {fields : ℕ → Vec dim → ℝ} {exponent bound : ℝ} (positive : 0 < exponent)
    (nonnegative : 0 ≤ bound) (opened : IsOpen domain) (convex : Convex ℝ domain)
    (compact : IsCompact carrier) (inside : carrier ⊆ domain)
    (control : ∀ index, HolderJetBound domain 2 exponent bound (fields index)) :
    ∃ (subseq : ℕ → ℕ) (limit : Vec dim → SecondJet dim), StrictMono subseq ∧
      ContinuousOn limit carrier ∧
      TendstoUniformlyOn (fun index => secondJet (fields (subseq index))) limit atTop carrier := by
  classical
  let _ : CompactSpace carrier := isCompact_iff_compactSpace.mp compact
  let jets := fun index (point : carrier) => secondJet (fields index) point
  have valueBound index point (member : point ∈ domain) : ‖fields index point‖ ≤ bound := by
    simpa only [norm_iteratedFDeriv_zero] using (control index).bounded 0 (by decide) point member
  have firstBound index point (member : point ∈ domain) : ‖fderiv ℝ (fields index) point‖ ≤ bound := by
    simpa only [norm_iteratedFDeriv_one] using (control index).bounded 1 (by decide) point member
  have secondBound index point (member : point ∈ domain) :
      ‖fderiv ℝ (fderiv ℝ (fields index)) point‖ ≤ bound := by
    rw [← curry_hessian, LinearIsometryEquiv.norm_map]
    exact (control index).bounded 2 le_rfl point member
  have firstRegular index : ContDiffOn ℝ 1 (fderiv ℝ (fields index)) domain :=
    (control index).regular.fderiv_of_isOpen opened (by decide)
  let constant : NNReal := ⟨bound, nonnegative⟩
  have valueLip index : LipschitzOnWith constant (fields index) domain :=
    convex.lipschitzOnWith_of_nnnorm_fderiv_le (fun point member =>
      ((control index).regular.contDiffAt (opened.mem_nhds member)).differentiableAt (by decide))
      (fun point member => firstBound index point member)
  have firstLip index : LipschitzOnWith constant (fderiv ℝ (fields index)) domain :=
    convex.lipschitzOnWith_of_nnnorm_fderiv_le (fun point member =>
      ((firstRegular index).contDiffAt (opened.mem_nhds member)).differentiableAt (by decide))
      (fun point member => secondBound index point member)
  have equi : UniformEquicontinuous jets := by
    refine Metric.uniformEquicontinuous_of_continuity_modulus
      (fun radius : ℝ => max (bound * radius) (bound * radius ^ exponent)) ?_ jets ?_
    · have cont : ContinuousAt
          (fun radius : ℝ => max (bound * radius) (bound * radius ^ exponent)) 0 :=
        (continuousAt_const.mul continuousAt_id).max (continuousAt_const.mul
          (Real.continuousAt_rpow_const 0 exponent (.inr positive.le)))
      simpa [Real.zero_rpow positive.ne'] using cont.tendsto
    · intro left right index
      have leftIn := inside left.property
      have rightIn := inside right.property
      refine max_le_max (max_le ((valueLip index).dist_le_mul _ leftIn _ rightIn)
        ((firstLip index).dist_le_mul _ leftIn _ rightIn)) ?_
      change dist (fderiv ℝ (fderiv ℝ (fields index)) left)
        (fderiv ℝ (fderiv ℝ (fields index)) right) ≤ bound * dist (left : Vec dim) right ^ exponent
      rw [← curry_hessian, ← curry_hessian, (curryHessian dim).isometry.dist_eq]
      simpa only [dist_eq_norm] using (control index).holder left leftIn right rightIn
  let maps : ℕ → C(carrier, SecondJet dim) := fun index =>
    ⟨jets index, equi.equicontinuous.continuous index⟩
  have bounded (point : carrier) : ∃ cap : ℝ, ∀ index, ‖maps index point‖ ≤ cap := by
    refine ⟨bound, fun index => ?_⟩
    have member := inside point.property
    exact max_le (max_le (valueBound index point member) (firstBound index point member))
      (secondBound index point member)
  obtain ⟨subseq, compactLimit, strict, compactConv⟩ :=
    DifferentialGeometry.CheegerGromovCompactness.arzelaAscoli_subseq_vec
      (X := carrier) (V := (ℝ × (Vec dim →L[ℝ] ℝ)) × (Vec dim →L[ℝ] Vec dim →L[ℝ] ℝ))
      maps equi.equicontinuous bounded
  have conv := tendstoUniformlyOn_univ.mp (compactConv univ isCompact_univ)
  let limit := fun point : Vec dim => if member : point ∈ carrier then compactLimit ⟨point, member⟩ else 0
  refine ⟨subseq, limit, strict, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    simpa [Set.domRestrict, limit] using compactLimit.continuous
  · apply tendstoUniformlyOn_iff_restrict.mpr
    have agree (point : carrier) : limit point = compactLimit point := by simp [limit]
    have equal : carrier.domRestrict limit = compactLimit := funext agree
    rw [equal]
    exact conv

theorem holder_bound_of_uniform_jets {dim : ℕ} {domain : Set (Vec dim)}
    {fields : ℕ → Vec dim → ℝ} {limit : Vec dim → SecondJet dim} {exponent bound : ℝ}
    (opened : IsOpen domain) (control : ∀ index, HolderJetBound domain 2 exponent bound (fields index))
    (continuous : ContinuousOn limit domain)
    (uniform : TendstoUniformlyOn (fun index => secondJet (fields index)) limit atTop domain) :
    HolderJetBound domain 2 exponent bound (fun point => (limit point).1.1) ∧
      EqOn (fderiv ℝ (fun point => (limit point).1.1)) (fun point => (limit point).1.2) domain := by
  let field := fun point => (limit point).1.1
  let slope := fun point => (limit point).1.2
  let hessian := fun point => (limit point).2
  have firstPair : TendstoUniformlyOn (fun index point => (fields index point, fderiv ℝ (fields index) point))
      (fun point => (limit point).1) atTop domain := uniformContinuous_fst.comp_tendstoUniformlyOn uniform
  have valueConv : TendstoUniformlyOn fields field atTop domain :=
    uniformContinuous_fst.comp_tendstoUniformlyOn firstPair
  have slopeConv : TendstoUniformlyOn (fun index => fderiv ℝ (fields index)) slope atTop domain :=
    uniformContinuous_snd.comp_tendstoUniformlyOn firstPair
  have hessConv : TendstoUniformlyOn (fun index => fderiv ℝ (fderiv ℝ (fields index))) hessian atTop domain :=
    uniformContinuous_snd.comp_tendstoUniformlyOn uniform
  have hasSlope point (member : point ∈ domain) : HasFDerivAt field (slope point) point :=
    hasFDerivAt_of_tendstoUniformlyOn opened slopeConv (fun index place here =>
      (((control index).regular.contDiffAt (opened.mem_nhds here)).differentiableAt (by decide)).hasFDerivAt)
      (fun _ here => valueConv.tendsto_at here) member
  have hasHessian point (member : point ∈ domain) : HasFDerivAt slope (hessian point) point :=
    hasFDerivAt_of_tendstoUniformlyOn opened hessConv (fun index place here =>
      ((((control index).regular.fderiv_of_isOpen opened (m := 1) (by decide)).contDiffAt
        (opened.mem_nhds here)).differentiableAt (by decide)).hasFDerivAt)
      (fun _ here => slopeConv.tendsto_at here) member
  have slopeEq : EqOn (fderiv ℝ field) slope domain := fun point member => (hasSlope point member).fderiv
  have hessEq : EqOn (fderiv ℝ (fderiv ℝ field)) hessian domain := fun point member =>
    ((hasHessian point member).congr_of_eventuallyEq
      (slopeEq.eventuallyEq_of_mem (opened.mem_nhds member))).fderiv
  have secondConv point (member : point ∈ domain) :
      Tendsto (fun index => iteratedFDeriv ℝ 2 (fields index) point) atTop
        (𝓝 (iteratedFDeriv ℝ 2 field point)) := by
    have curried := ((curryHessian dim).symm.continuous.tendsto (hessian point)).comp
      (hessConv.tendsto_at member)
    rw [← hessEq member, ← curry_hessian] at curried
    simpa only [Function.comp_def, ← curry_hessian, LinearIsometryEquiv.symm_apply_apply] using curried
  refine ⟨⟨?_, ?_, ?_⟩, slopeEq⟩
  · apply (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn (n := 1) opened.uniqueDiffOn).2
    refine ⟨by simp, slope, ?_, fun point member => (hasSlope point member).hasFDerivWithinAt⟩
    apply (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn (n := 0) opened.uniqueDiffOn).2
    exact ⟨by simp, hessian, contDiffOn_zero.mpr (continuous_snd.comp_continuousOn continuous),
      fun point member => (hasHessian point member).hasFDerivWithinAt⟩
  · intro order leTwo point member
    interval_cases order
    · change ‖iteratedFDeriv ℝ 0 field point‖ ≤ bound
      rw [norm_iteratedFDeriv_zero]
      apply le_of_tendsto (valueConv.tendsto_at member).norm
      exact Eventually.of_forall fun index => by
        simpa only [norm_iteratedFDeriv_zero] using (control index).bounded 0 (by decide) point member
    · change ‖iteratedFDeriv ℝ 1 field point‖ ≤ bound
      rw [norm_iteratedFDeriv_one, slopeEq member]
      apply le_of_tendsto (slopeConv.tendsto_at member).norm
      exact Eventually.of_forall fun index => by
        simpa only [norm_iteratedFDeriv_one] using (control index).bounded 1 (by decide) point member
    · exact le_of_tendsto (secondConv point member).norm
        (Eventually.of_forall fun index => (control index).bounded 2 le_rfl point member)
  · intro left leftIn right rightIn
    exact le_of_tendsto (((secondConv left leftIn).sub (secondConv right rightIn)).norm)
      (Eventually.of_forall fun index => (control index).holder left leftIn right rightIn)

end Cartan.InteriorHolderJetCompactness
