import Cartan.Lib.AngularFrameDifferential

noncomputable section

open Set Filter Topology Matrix Cartan.Round
open scoped ContDiff InnerProductSpace Matrix

namespace Cartan.Angular

variable {dim : ℕ}

theorem regularFamily_frameIdentities {domain : Set (Parameter dim)} {pos nor : Family dim}
    (ho : IsOpen domain) (hr : RegularFamily domain pos nor) {p : Parameter dim} (hp : p ∈ domain) :
    MovingFrameIdentities pos nor p := by
  let frame := sliceFrame pos p
  let metricM := gram ℝ frame
  let form := secondForm (slice pos p.1) p.2 (nor p)
  let rateGrad := first (slice (normalRate pos nor) p.1) p.2
  let shift := sliceShift pos p
  have hx {y} (hy : y ∈ domain) := hr.1.contDiffAt (ho.mem_nhds hy)
  have hn {y} (hy : y ∈ domain) := hr.2.1.contDiffAt (ho.mem_nhds hy)
  have hxd {y} (hy : y ∈ domain) := (hx hy).differentiableAt (by simp)
  have hnd {y} (hy : y ∈ domain) := (hn hy).differentiableAt (by simp)
  obtain ⟨xnorm,inj,nnorm,xn,en⟩ := hr.2.2 p hp
  change ⟪pos p,nor p⟫_ℝ = 0 at xn
  change ∀ i, ⟪frame i,nor p⟫_ℝ = 0 at en
  have hdet : 0 < metricM.det := metric_det_pos inj
  have hunit {field : Family dim} (hd : DifferentiableAt ℝ field p) (hu : ∀ y ∈ domain, ‖field y‖ = 1)
      (v : Parameter dim) : ⟪field p,dAlong field v p⟫_ℝ = 0 := by
    have hz := dAlong_of_const (c := (1 : ℝ)) (f := fun y => ⟪field y,field y⟫_ℝ) (p := p) (by
      filter_upwards [ho.mem_nhds hp] with y hy; simp [hu y hy]) v
    rw [dAlong_inner hd hd, ← real_inner_comm (dAlong field v p) (field p)] at hz
    linarith
  have hxdot := hunit (hxd hp) (fun y hy => (hr.2.2 y hy).1)
  have hndot := hunit (hnd hp) (fun y hy => (hr.2.2 y hy).2.2.1)
  have hxndot (v : Parameter dim) : ⟪pos p,dAlong nor v p⟫_ℝ = -⟪dAlong pos v p,nor p⟫_ℝ := by
    have hz := dAlong_of_const (c := (0 : ℝ)) (f := fun y => ⟪pos y,nor y⟫_ℝ) (p := p) (by
      filter_upwards [ho.mem_nhds hp] with y hy; exact (hr.2.2 y hy).2.2.2.1) v
    rw [dAlong_inner (hxd hp) (hnd hp)] at hz; linarith
  have hf (i : Fin dim) : frame i = dAlong pos (spaceAxis i) p := first_eq_dAlong (hxd hp) i
  have hex (i : Fin dim) : ⟪pos p,frame i⟫_ℝ = 0 := hf i ▸ hxdot _
  have hen (i : Fin dim) : ⟪nor p,frame i⟫_ℝ = 0 := (real_inner_comm _ _).trans (en i)
  have hfx : pairings frame (pos p) = 0 := funext fun i => (real_inner_comm _ _).trans (hex i)
  have hfn : pairings frame (nor p) = 0 := funext en
  have pairs (w : Space (dim+2)) : w = synth frame (metricM⁻¹ *ᵥ pairings frame w) +
      ⟪pos p,w⟫_ℝ • pos p + ⟪nor p,w⟫_ℝ • nor p := by
    apply sphereFrame_ext hdet xnorm nnorm xn hex hen
    · have hh : ⟪pos p,synth frame (metricM⁻¹ *ᵥ pairings frame w)⟫_ℝ = 0 :=
        (real_inner_comm _ _).trans (by simp [synth_inner, hfx])
      simp [inner_add_right, real_inner_smul_right, hh, xn, xnorm]
    · have hh : ⟪nor p,synth frame (metricM⁻¹ *ᵥ pairings frame w)⟫_ℝ = 0 :=
        (real_inner_comm _ _).trans (by simp [synth_inner, hfn])
      simp [inner_add_right, real_inner_smul_right, hh, show ⟪nor p,pos p⟫_ℝ = 0 from (real_inner_comm _ _).trans xn, nnorm]
    · simp only [pairings_add, pairings_smul, hfx, hfn, smul_zero, add_zero, pairings_synth, mulVec_mulVec]
      change _ = (metricM * metricM⁻¹) *ᵥ _
      rw [mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet.ne'), one_mulVec]
  have hxt := velocity_eq_dAlong (hxd hp)
  have hnt := velocity_eq_dAlong (hnd hp)
  have positionRate : velocity pos p = synth frame shift + normalRate pos nor p • nor p := by
    have he := pairs (velocity pos p)
    rw [show ⟪pos p,velocity pos p⟫_ℝ = 0 by rw [hxt]; exact hxdot _, zero_smul, add_zero,
      real_inner_comm (velocity pos p) (nor p)] at he
    exact he
  have orthD (i : Fin dim) (v : Parameter dim) :
      ⟪frame i,dAlong nor v p⟫_ℝ = -⟪dAlong (dAlong pos (spaceAxis i)) v p,nor p⟫_ℝ := by
    have hz := dAlong_of_const (c := (0 : ℝ)) (f := fun y => ⟪dAlong pos (spaceAxis i) y,nor y⟫_ℝ) (p := p) (by
      filter_upwards [ho.mem_nhds hp] with y hy
      rw [← first_eq_dAlong (hxd hy)]; exact (hr.2.2 y hy).2.2.2.2 i) v
    rw [dAlong_inner ((contDiffAt_dAlong (hx hp) _).differentiableAt (by simp)) (hnd hp), ← hf] at hz
    linarith
  have hb (i j : Fin dim) : form i j = ⟪dAlong (dAlong pos (spaceAxis j)) (spaceAxis i) p,nor p⟫_ℝ :=
    congrArg (⟪·,nor p⟫_ℝ) (second_eq_dAlong (hx hp) i j)
  have hspace (i : Fin dim) : pairings frame (dAlong nor (spaceAxis i) p) = -form.col i := by
    funext j; change ⟪_,_⟫_ℝ = -form j i
    rw [orthD, hb, dAlong_symm (hx hp)]
  have normalFirst (i : Fin dim) : first (slice nor p.1) p.2 i = -reframe frame (sliceShape pos nor p) i := by
    rw [first_eq_dAlong (hnd hp)]
    have he := pairs (dAlong nor (spaceAxis i) p)
    rw [hxndot, ← hf, en i, neg_zero, hndot, zero_smul, add_zero, zero_smul, add_zero, hspace, mulVec_neg] at he
    exact he.trans (by change synth frame (-(metricM⁻¹ *ᵥ form.col i)) = -synth frame ((metricM⁻¹ * form).col i)
                       rw [col_mul_eq_mulVec_col]; simp [synth, Finset.sum_neg_distrib])
  have hdb (i : Fin dim) : rateGrad i = ⟪velocity pos p,dAlong nor (spaceAxis i) p⟫_ℝ +
      ⟪dAlong (dAlong pos (timeAxis dim)) (spaceAxis i) p,nor p⟫_ℝ := by
    let field := fun y => ⟪dAlong pos (timeAxis dim) y,nor y⟫_ℝ
    have he : normalRate pos nor =ᶠ[𝓝 p] field := by
      filter_upwards [ho.mem_nhds hp] with y hy; simp [normalRate, field, velocity_eq_dAlong (hxd hy)]
    have hdiff : DifferentiableAt ℝ field p := ((contDiffAt_dAlong (hx hp) _).inner ℝ (hn hp)).differentiableAt (by simp)
    change first (slice (normalRate pos nor) p.1) p.2 i = _
    rw [first_eq_dAlong (hdiff.congr_of_eventuallyEq he), dAlong, he.fderiv_eq]
    change dAlong field _ _ = _
    rw [show dAlong field (spaceAxis i) p = _ from dAlong_inner ((contDiffAt_dAlong (hx hp) _).differentiableAt (by simp)) (hnd hp) _ , ← hxt]
  have normalTimePairs : pairings frame (velocity nor p) = -(form *ᵥ shift + rateGrad) := by
    funext i; change ⟪frame i,velocity nor p⟫_ℝ = -((form *ᵥ shift) i + rateGrad i)
    have htsp : ⟪velocity pos p,dAlong nor (spaceAxis i) p⟫_ℝ = -((form *ᵥ shift) i) := by
      rw [positionRate, inner_add_left, synth_inner, hspace, real_inner_smul_left, hndot, mul_zero, add_zero,
        dotProduct_neg, dotProduct_comm]
      congr 1; apply Finset.sum_congr rfl; intro j _
      change form j i * shift j = form i j * shift j
      rw [hb, hb i j, dAlong_symm (hx hp)]
    rw [hnt, orthD, hdb, htsp, dAlong_symm (hx hp) (timeAxis dim) (spaceAxis i)]; ring
  refine ⟨hdet,xnorm,nnorm,xn,hfx,hfn,positionRate,normalFirst,?_⟩
  have he := pairs (velocity nor p)
  rw [show ⟪nor p,velocity nor p⟫_ℝ = 0 by rw [hnt]; exact hndot _, zero_smul, add_zero,
    show ⟪pos p,velocity nor p⟫_ℝ = -normalRate pos nor p by rw [hnt,hxndot,← hxt]; rfl,
    normalTimePairs, mulVec_neg, mulVec_add, mulVec_mulVec] at he
  apply he.trans; change synth frame (-((metricM⁻¹ * form) *ᵥ shift + metricM⁻¹ *ᵥ rateGrad)) + _ = _
  have hsneg (c : Fin dim → ℝ) : synth frame (-c) = -synth frame c := by simp [synth, Finset.sum_neg_distrib]
  rw [hsneg]; change -synth frame _ + _ = _ - synth frame ((metricM⁻¹ * form) *ᵥ shift + metricM⁻¹ *ᵥ rateGrad); abel

end Cartan.Angular
