import Cartan.Lib.RegularLevelTangentCurves
import Cartan.Lib.CylinderOrthogonalTrace
import Cartan.Lib.AngularCylinderGradientCalculus
import Cartan.Lib.SignedStripBarrierCalculus

noncomputable section

open Filter Set Real
open scoped Topology ContDiff

namespace Cartan.AngularCylinder

variable {size : ℕ} {point : Point size} {graph : LevelGraph size}

private def sphereEquation (pos : Point size) : ℝ := inner ℝ pos.2 pos.2

theorem carrier_curve {velocity : Point size} (hp : point ∈ graph.carrier) (hn : graph.positivePairing point)
    (hv : IsCylTangent point velocity) (orth : pairing velocity (unitNormal graph.defining point) = 0) :
    ∃ curve : ℝ → Point size, curve 0 = point ∧ HasDerivAt curve velocity 0 ∧ ContDiffAt ℝ 2 curve 0 ∧
      ∀ᶠ time in 𝓝 0, curve time ∈ graph.carrier := by
  let constraint := fun pos : Point size => (sphereEquation pos, graph.defining pos)
  have g := (graph.smooth_defining.contDiffAt (graph.tube_open.mem_nhds hp.1)).of_le (show (2 : WithTop ℕ∞) ≤ ∞ by decide)
  have dg := g.differentiableAt (by norm_num)
  have cd : ContDiffAt ℝ 2 constraint point := (contDiffAt_snd.inner ℝ contDiffAt_snd).prodMk g
  have der (vec : Point size) : fderiv ℝ constraint point vec = (2 * inner ℝ point.2 vec.2, fderiv ℝ graph.defining point vec) := by
    have sder := ((hasFDerivAt_snd (𝕜 := ℝ) (p := point)).inner ℝ hasFDerivAt_snd).prodMk dg.hasFDerivAt
    rw [show fderiv ℝ constraint point = _ from sder.fderiv]
    simp [fderivInnerCLM_apply, real_inner_comm vec.2 point.2, two_mul]
  let normal := unitNormal graph.defining point
  have len := pairing_pos_regular hn
  have nunit := normal_length_one len
  have nt : IsCylTangent point normal := normal_mem hp.2.1 _
  have ng : fderiv ℝ graph.defining point normal = length (grad graph.defining point) := by
    rw [← dot_grad dg nt]
    conv_lhs => rw [grad_eq_length_normal len, dot_smul_left, nunit, mul_one]
  have onto : Function.Surjective (fderiv ℝ constraint point) := by
    rintro ⟨radial,level⟩
    let base : Point size := (0, (radial / 2) • point.2)
    let adj := (level - fderiv ℝ graph.defining point base) / length (grad graph.defining point)
    refine ⟨base + adj • normal, ?_⟩
    rw [der]; apply Prod.ext
    · simp [base, inner_add_right, real_inner_smul_right, show inner ℝ point.2 normal.2 = 0 from nt, hp.2.1]; ring
    · change fderiv ℝ graph.defining point (base + adj • normal) = level
      rw [map_add, map_smul, ng, smul_eq_mul, show adj * _ = _ from div_mul_cancel₀ _ len.ne']; ring
  have ker : fderiv ℝ constraint point velocity = 0 := by
    rw [der, ← dot_grad dg hv, grad_eq_length_normal len, dot_smul_left, dot_comm _ velocity, orth]
    simp [show inner ℝ point.2 velocity.2 = 0 from hv]
  obtain ⟨curve,hbase,hd,hsmooth,hlevel⟩ := RegularLevel.exists_tangent_curve cd onto ker
  have htend : Tendsto curve (𝓝 0) (𝓝 point) := hbase ▸ hd.continuousAt
  refine ⟨curve,hbase,hd,hsmooth,?_⟩
  filter_upwards [hlevel, htend (graph.tube_open.mem_nhds hp.1)] with time he ht
  have hn : ‖(curve time).2‖ ^ 2 = 1 := by
    simpa [constraint, sphereEquation, hp.2.1] using congrArg Prod.fst he
  exact ⟨ht, by nlinarith [norm_nonneg (curve time).2], (congrArg Prod.snd he).trans hp.2.2⟩

private theorem grad_one {field : Point size → ℝ} (hf : ContDiffAt ℝ 2 field point) : ContDiffAt ℝ 1 (grad field) point := by
  have ht := (hf.fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := ((1,0) : Point size)))
  have hs : ContDiffAt ℝ 1 (fun pos : Point size => fderiv ℝ (fun vec => field (pos.1, vec)) pos.2) point := by
    apply ContDiffAt.fderiv (g := Prod.snd) (n := 2) _ contDiffAt_snd (by norm_num)
    exact hf.comp _ (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  have hg := (InnerProductSpace.toDual ℝ (Vector size)).symm.contDiff.contDiffAt.comp _ hs
  exact ht.prodMk (hg.sub ((contDiffAt_snd.inner ℝ hg).smul contDiffAt_snd))

private theorem pair_deriv {first second : ℝ → Point size} {dFirst dSecond : Point size} {time : ℝ}
    (hf : HasDerivAt first dFirst time) (hs : HasDerivAt second dSecond time) :
    HasDerivAt (fun value => pairing (first value) (second value))
      (pairing dFirst (second time) + pairing (first time) dSecond) time := by
  have hf1 := (ContinuousLinearMap.fst ℝ ℝ (Vector size)).hasFDerivAt.comp_hasDerivAt time hf
  have hf2 := (ContinuousLinearMap.snd ℝ ℝ (Vector size)).hasFDerivAt.comp_hasDerivAt time hf
  have hs1 := (ContinuousLinearMap.fst ℝ ℝ (Vector size)).hasFDerivAt.comp_hasDerivAt time hs
  have hs2 := (ContinuousLinearMap.snd ℝ ℝ (Vector size)).hasFDerivAt.comp_hasDerivAt time hs
  convert (hf1.mul hs1).add (hf2.inner ℝ hs2) using 1
  · rfl
  · simp [pairing]; ring

private theorem curve_derivatives {curve : ℝ → Point size} {velocity : Point size} {field : Point size → ℝ}
    (hbase : curve 0 = point) (hd : HasDerivAt curve velocity 0) (cd : ContDiffAt ℝ 2 curve 0)
    (sphere : ∀ᶠ time in 𝓝 0, ‖(curve time).2‖ = 1) (hf : ContDiffAt ℝ 2 field point) :
    deriv (field ∘ curve) 0 = pairing (grad field point) velocity ∧
    deriv (deriv (field ∘ curve)) 0 = hessian field point velocity velocity + pairing (grad field point) (deriv (deriv curve) 0) := by
  subst point
  have hnorm : (fun time => inner ℝ (curve time).2 (curve time).2) =ᶠ[𝓝 0] fun _ => 1 := by
    filter_upwards [sphere] with time ht; simp [ht]
  have regular := cd.eventually (by norm_num)
  have tan : ∀ᶠ time in 𝓝 0, IsCylTangent (curve time) (deriv curve time) := by
    filter_upwards [regular, hnorm.deriv] with time ht he
    have hs := (ContinuousLinearMap.snd ℝ ℝ (Vector size)).hasFDerivAt.comp_hasDerivAt time (ht.differentiableAt (by norm_num)).hasDerivAt
    have heq := (hs.inner ℝ hs).deriv
    change deriv (fun time => inner ℝ (curve time).2 (curve time).2) time = _ at heq
    simp only [deriv_const] at he
    change _ = inner ℝ (curve time).2 (deriv curve time).2 + inner ℝ (deriv curve time).2 (curve time).2 at heq
    rw [real_inner_comm (deriv curve time).2] at heq
    unfold IsCylTangent
    rw [real_inner_comm (deriv curve time).2 (curve time).2]
    linarith
  have tangent : IsCylTangent (curve 0) velocity := hd.deriv ▸ tan.self_of_nhds
  have regF := cd.continuousAt.tendsto.eventually (hf.eventually (by norm_num))
  have first : deriv (field ∘ curve) =ᶠ[𝓝 0] fun time => pairing (grad field (curve time)) (deriv curve time) := by
    filter_upwards [tan, regular, regF] with time ht hc hg
    rw [dot_grad (hg.differentiableAt (by norm_num)) ht]
    exact ((hg.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt time (hc.differentiableAt (by norm_num)).hasDerivAt).deriv
  refine ⟨by simpa only [hd.deriv] using first.self_of_nhds, ?_⟩
  have hdg := ((grad_one hf).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt 0 hd
  have hdc := ((cd.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
  rw [first.deriv_eq, hessian, tangent_fixed tangent]
  simpa only [Function.comp_apply, hd.deriv] using (pair_deriv hdg hdc).deriv

theorem level_maximum_trace {field : Point size → ℝ} {drift : ℝ → ℝ} (hp : point ∈ graph.carrier)
    (hn : graph.positivePairing point) (smooth : ContDiffAt ℝ 2 field point)
    (maximum : IsLocalMaxOn field graph.carrier point) :
    levelProjection graph.defining point (grad field point) = 0 ∧ levelDriftOperator drift graph.defining field point ≤ 0 := by
  let normal := unitNormal graph.defining point
  let mag := length (grad graph.defining point)
  let coeff := pairing (grad field point) normal
  let proj := cutNormal normal (grad field point)
  have len : 0 < mag := pairing_pos_regular hn
  have hu : pairing normal normal = 1 := normal_length_one len
  have nt : IsCylTangent point normal := normal_mem hp.2.1 _
  have pt : IsCylTangent point proj := (grad_mem hp.2.1 field).sub (nt.smul _)
  have crit : proj = 0 := by
    obtain ⟨curve,base,hd,cd,hc⟩ := carrier_curve hp hn pt (cut_dot hu)
    have ht : Tendsto curve (𝓝 0) (𝓝 point) := base ▸ hd.continuousAt
    have hm : IsLocalMax (field ∘ curve) 0 := by
      filter_upwards [ht.eventually (eventually_nhdsWithin_iff.mp maximum), hc] with time hyp hmem
      simpa [base] using hyp hmem
    have result := (curve_derivatives base hd cd (hc.mono (fun _ h => h.2.1)) smooth).1
    rw [hm.deriv_eq_zero] at result
    apply eq_zero_of_dot_self
    change pairing (grad field point - coeff • normal) proj = 0
    simp only [dot_sub_left, dot_smul_left, dot_comm normal proj, show pairing proj normal = 0 from cut_dot hu, mul_zero, sub_zero, ← result]
  have grad_eq : grad field point = coeff • normal := sub_eq_zero.mp crit
  have dg := (graph.smooth_defining.contDiffAt (graph.tube_open.mem_nhds hp.1)).of_le (show (2 : WithTop ℕ∞) ≤ ∞ by decide)
  have directional (vec : Point size) (tang : IsCylTangent point vec) (orth : pairing vec normal = 0) :
      hessian field point vec vec ≤ coeff / mag * hessian graph.defining point vec vec := by
    obtain ⟨curve,base,hd,cd,hc⟩ := carrier_curve hp hn tang orth
    have ht : Tendsto curve (𝓝 0) (𝓝 point) := base ▸ hd.continuousAt
    have hm : IsLocalMax (field ∘ curve) 0 := by
      filter_upwards [ht.eventually (eventually_nhdsWithin_iff.mp maximum), hc] with time hyp hmem
      simpa [base] using hyp hmem
    have continuous : ContinuousAt (field ∘ curve) 0 := (by simpa only [base] using smooth.continuousAt : ContinuousAt field (curve 0)).comp hd.continuousAt
    have htest := RegularLevel.second_deriv_nonpos hm continuous
    have sphere := hc.mono (fun _ h => h.2.1)
    rw [(curve_derivatives base hd cd sphere smooth).2, grad_eq, dot_smul_left] at htest
    have flat : graph.defining ∘ curve =ᶠ[𝓝 0] fun _ => 0 := hc.mono (fun _ h => h.2.2)
    have zero : deriv (deriv (graph.defining ∘ curve)) 0 = 0 := by
      simpa [deriv_const'] using flat.deriv.deriv_eq
    rw [(curve_derivatives base hd cd sphere dg).2] at zero
    rw [show grad graph.defining point = mag • normal from grad_eq_length_normal len, dot_smul_left] at zero
    have solve : hessian graph.defining point vec vec = -(mag * pairing normal (deriv (deriv curve) 0)) := by linarith
    rw [solve]
    calc _ ≤ -(coeff * pairing normal (deriv (deriv curve) 0)) := by linarith
         _ = _ := by field_simp <;> ring
  refine ⟨by simpa [levelProjection, tangent_fixed (grad_mem hp.2.1 field), proj, cutNormal, normal] using crit, ?_⟩
  let trace := fun f => tangentTrace point normal (hessianForm f point)
  have trace_le : trace field ≤ coeff / mag * trace graph.defining := by
    unfold trace tangentTrace
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro index _
    exact directional _ ((tangent_mem hp.2.1 _).sub (nt.smul _)) (cut_dot hu)
  have op_eq : levelDriftOperator drift graph.defining field point = trace field + weightedMean drift graph.defining point * coeff + drift point.1 * (grad field point).1 := by
    simp only [levelDriftOperator, trace, tangentTrace, Fintype.sum_option]; rfl
  rw [op_eq, weightedMean_trace, grad_eq]
  change trace field + (-trace graph.defining / mag - drift point.1 * normal.1) * coeff + drift point.1 * (coeff * normal.1) ≤ 0
  calc _ = trace field - coeff / mag * trace graph.defining := by ring
       _ ≤ 0 := sub_nonpos.mpr trace_le

end Cartan.AngularCylinder
