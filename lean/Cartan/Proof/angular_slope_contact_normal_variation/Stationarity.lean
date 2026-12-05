import Cartan.Proof.angular_slope_contact_normal_variation.Geometry

noncomputable section

open scoped ContDiff Topology RealInnerProductSpace
open Filter Set

namespace Cartan.AngularCylinder.Contact

variable {size : ℕ} {point : Point size}

theorem constrained_stationary {energy first second : Point size → ℝ}
    (he : ContDiffAt ℝ ∞ energy point) (hf : ContDiffAt ℝ ∞ first point)
    (hs : ContDiffAt ℝ ∞ second point) {tube : Set (Point size)} (ht : tube ∈ 𝓝 point)
    (hm : IsMaxOn energy {pos ∈ tube | first pos = first point ∧ second pos = second point} point)
    (surj : Function.Surjective ((fderiv ℝ first point).prod (fderiv ℝ second point)))
    (dir : Point size) (hfirst : fderiv ℝ first point dir = 0)
    (hsecond : fderiv ℝ second point dir = 0) : fderiv ℝ energy point dir = 0 := by
  let constraint := fun pos => (first pos, second pos)
  have hloc : IsLocalMaxOn energy {pos | constraint pos = constraint point} point := by
    apply eventually_nhdsWithin_iff.mpr
    filter_upwards [ht] with pos hpos hcon
    exact hm ⟨hpos, (Prod.mk.inj hcon).1, (Prod.mk.inj hcon).2⟩
  have hstrict := (hf.hasStrictFDerivAt (by simp)).prodMk (hs.hasStrictFDerivAt (by simp))
  obtain ⟨mult, coeff, hne, hid⟩ := IsLocalExtrOn.exists_linear_map_of_hasStrictFDerivAt
    (Or.inr hloc) hstrict (he.hasStrictFDerivAt (by simp))
  have hcoeff : coeff ≠ 0 := by
    intro hz
    apply hne
    simp only [Prod.mk_eq_zero, hz, and_true]
    apply LinearMap.ext
    intro test
    obtain ⟨vec, rfl⟩ := surj test
    simpa [hz] using hid vec
  have hd := hid dir
  change mult (fderiv ℝ first point dir, fderiv ℝ second point dir) +
    coeff * fderiv ℝ energy point dir = 0 at hd
  rw [hfirst, hsecond, show ((0, 0) : ℝ × ℝ) = 0 by rfl, map_zero, zero_add] at hd
  exact (mul_eq_zero.mp hd).resolve_left hcoeff

theorem radial_deriv (vec : Point size) :
    fderiv ℝ (fun pos : Point size => inner ℝ pos.2 pos.2) point vec = 2 * inner ℝ point.2 vec.2 := by
  have hline : HasDerivAt (fun time : ℝ => (point + time • vec).2) vec.2 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const vec.2).const_add point.2
  have hd : DifferentiableAt ℝ (fun pos : Point size => inner ℝ pos.2 pos.2) point :=
    (contDiffAt_snd.inner ℝ contDiffAt_snd (n := (1 : ℕ∞ω))).differentiableAt (by simp)
  have he := (line_deriv hd vec).unique (hline.inner (𝕜 := ℝ) hline)
  simpa [real_inner_comm vec.2 point.2, two_mul] using he

theorem radial_defining_surj {field : Point size → ℝ} (hf : DifferentiableAt ℝ field point)
    (hu : inner ℝ point.2 point.2 = 1) (hn : grad field point ≠ 0) :
    Function.Surjective ((fderiv ℝ (fun pos : Point size => inner ℝ pos.2 pos.2) point).prod
      (fderiv ℝ field point)) := by
  let radial : Point size := (0, point.2)
  let g := grad field point
  have hgrad : inner ℝ point.2 g.2 = 0 := by rw [real_inner_comm]; exact grad_radial_inner hu
  have hg : fderiv ℝ field point g = length g ^ 2 := by
    rw [← pairing_grad_apply hf g hgrad, length_sq]
  have hnon : length g ^ 2 ≠ 0 := pow_ne_zero _ (mt (length_eq_zero _).mp hn)
  rintro ⟨target₁, target₂⟩
  let b := (target₂ - (target₁ / 2) * fderiv ℝ field point radial) / length g ^ 2
  refine ⟨(target₁ / 2) • radial + b • g, Prod.ext ?_ ?_⟩
  · change fderiv ℝ (fun pos : Point size => inner ℝ pos.2 pos.2) point _ = target₁
    rw [radial_deriv]
    simp only [radial, Prod.snd_add, Prod.smul_snd, inner_add_right, real_inner_smul_right,
      hu, hgrad, mul_zero, add_zero, mul_one]
    ring
  · change fderiv ℝ field point _ = target₂
    rw [map_add, map_smul, map_smul, hg]
    simp only [smul_eq_mul, b, div_mul_cancel₀ _ hnon]
    ring

theorem graph_contact (graph : LevelGraph size) (scale : ℝ) (hp : point ∈ graph.carrier)
    (hn : grad graph.defining point ≠ 0) (hm : IsMaxOn (graph.slopeEnergy scale) graph.carrier point) :
    let normal := unitNormal graph.defining point
    let gradVec := grad graph.distance point
    let dir := graph.surfaceGrad graph.distance point
    let omega := pairing gradVec normal
    let c := tangent point (fderiv ℝ (grad graph.distance) point dir)
    omega • normalVariation graph.defining point dir =
      perp normal c + (scale ^ 2 * graph.distance point) • dir := by
  obtain ⟨ht, huNorm, hzero⟩ := hp
  have hu : inner ℝ point.2 point.2 = 1 := by simp [huNorm]
  have ha := graph.smooth_distance.contDiffAt (graph.tube_open.mem_nhds ht)
  have hf := graph.smooth_defining.contDiffAt (graph.tube_open.mem_nhds ht)
  let normalField := unitNormal graph.defining
  let gradField := grad graph.distance
  let normal := normalField point
  let gradVec := gradField point
  let dir := graph.surfaceGrad graph.distance point
  let omega := pairing gradVec normal
  let c := tangent point (fderiv ℝ gradField point dir)
  let change := normalVariation graph.defining point dir
  let coeff := scale ^ 2 * graph.distance point
  change omega • change = perp normal c + coeff • dir
  have hg := gradSmoothAt ha
  have hnormal := normal_smooth hf hn
  have hnu : pairing normal normal = 1 := normal_pair_self hn
  have hrn : inner ℝ point.2 normal.2 = 0 := normal_radial _ hu
  have hrg : inner ℝ point.2 gradVec.2 = 0 := by rw [real_inner_comm]; exact grad_radial_inner hu
  have hdir : dir = perp normal gradVec := by
    change levelProjection graph.defining point _ = _
    simp only [levelProjection, tangent_apply_fixed gradVec hrg, perp, normal, gradVec, gradField, normalField]
  have horth : pairing dir normal = 0 := hdir ▸ pair_perp normal gradVec hnu
  have hrd : inner ℝ point.2 dir.2 = 0 := by
    rw [hdir]; simp [perp, inner_sub_right, real_inner_smul_right, hrn, hrg]
  let energy := fun pos => (pairing (gradField pos) (gradField pos) -
    pairing (gradField pos) (normalField pos) ^ 2 + scale ^ 2 * graph.distance pos ^ 2) / 2
  have heq (pos : Point size) (hpos : pos ∈ graph.carrier) : energy pos = graph.slopeEnergy scale pos := by
    have hu' : inner ℝ pos.2 pos.2 = 1 := by simp [hpos.2.1]
    have hh : tangent pos (gradField pos) = gradField pos := tangent_apply_fixed _ (by
      rw [real_inner_comm]; exact grad_radial_inner hu')
    simp only [energy, LevelGraph.slopeEnergy, LevelGraph.slope, levelProjection, ← show
      normalField = unitNormal graph.defining from rfl, ← show gradField = grad graph.distance from rfl,
      hh, length_sq, pair_sub_left, pair_sub_right, pair_smul_left, pair_smul_right]
    by_cases hz : grad graph.defining pos = 0
    · simp [normalField, unitNormal, hz]
    · rw [show pairing (normalField pos) (normalField pos) = 1 from normal_pair_self hz,
        pair_comm (normalField pos) (gradField pos)]
      ring
  have henergy : ContDiffAt ℝ ∞ energy point := by
    have hpairs {left right : Point size → Point size} (hl : ContDiffAt ℝ ∞ left point)
        (hr : ContDiffAt ℝ ∞ right point) : ContDiffAt ℝ ∞ (fun pos => pairing (left pos) (right pos)) point :=
      (hl.fst.mul hr.fst).add (hl.snd.inner ℝ hr.snd)
    exact (((hpairs hg hg).sub ((hpairs hg hnormal).pow 2)).add
      (contDiffAt_const.mul (ha.pow 2))).div_const 2
  let radialField := fun pos : Point size => inner ℝ pos.2 pos.2
  have hradial : ContDiffAt ℝ ∞ radialField point := contDiffAt_snd.inner ℝ contDiffAt_snd
  have hmax : IsMaxOn energy {pos ∈ graph.tube | radialField pos = radialField point ∧
      graph.defining pos = graph.defining point} point := by
    intro pos hpos
    have hp' : pos ∈ graph.carrier := by
      refine ⟨hpos.1, ?_, hpos.2.2.trans hzero⟩
      have hsq := hpos.2.1.trans hu
      change inner ℝ pos.2 pos.2 = 1 at hsq
      rw [real_inner_self_eq_norm_sq] at hsq
      nlinarith [norm_nonneg pos.2]
    change energy pos ≤ energy point
    rw [heq pos hp', heq point ⟨ht, huNorm, hzero⟩]
    exact hm hp'
  have hpairDiff (left right : Point size → Point size) (hl : DifferentiableAt ℝ left point)
      (hr : DifferentiableAt ℝ right point) (vec : Point size) :
      HasDerivAt (fun time : ℝ => pairing (left (point + time • vec)) (right (point + time • vec)))
        (pairing (fderiv ℝ left point vec) (right point) + pairing (left point) (fderiv ℝ right point vec)) 0 := by
    simpa only [zero_smul, add_zero] using deriv_pair (line_deriv hl vec) (line_deriv hr vec)
  have htest (vec : Point size) (hvr : inner ℝ point.2 vec.2 = 0) (hvn : pairing vec normal = 0) :
      pairing (omega • change - (perp normal c + coeff • dir)) vec = 0 := by
    have hfg : pairing (grad graph.defining point) vec = 0 := by
      have hh : grad graph.defining point = length (grad graph.defining point) • normal := by
        change _ = _ • (_⁻¹ • _)
        rw [smul_smul, mul_inv_cancel₀ (mt (length_eq_zero _).mp hn), one_smul]
      rw [hh, pair_smul_left, pair_comm normal, hvn, mul_zero]
    have hfr : fderiv ℝ radialField point vec = 0 := by
      change fderiv ℝ (fun pos : Point size => inner ℝ pos.2 pos.2) point vec = 0
      rw [radial_deriv, hvr, mul_zero]
    have hz := constrained_stationary henergy hradial hf (graph.tube_open.mem_nhds ht) hmax
      (radial_defining_surj (hf.differentiableAt (by simp)) hu hn) vec hfr
      ((pairing_grad_apply (hf.differentiableAt (by simp)) vec hvr).symm.trans hfg)
    have dG := hg.differentiableAt (by simp)
    have dN := hnormal.differentiableAt (by simp)
    have dA := ha.differentiableAt (by simp)
    have hd := ((hpairDiff gradField gradField dG dG vec).sub
        ((hpairDiff gradField normalField dG dN vec).pow 2)).add
      (((line_deriv dA vec).pow 2).const_mul (scale ^ 2))
    have hd' := (line_deriv (henergy.differentiableAt (by simp)) vec).unique (hd.div_const 2)
    have he : pairing (fderiv ℝ normalField point vec) normal = 0 := by
      have hh := variation_formula hf hn hu vec
      have hi := congrArg (fun val => pairing val normal) hh
      rw [pair_smul_left, pair_perp _ _ hnu, mul_zero] at hi
      exact (tangent_pair _ _ hrn).symm.trans hi
    have hgDecomp : gradVec = dir + omega • normal := by rw [hdir]; unfold perp omega; abel
    have hdp : pairing (fderiv ℝ gradField point vec) gradVec =
        pairing (fderiv ℝ gradField point vec) dir + omega * pairing (fderiv ℝ gradField point vec) normal := by
      conv_lhs => rw [hgDecomp]
      simp
    have hnp : pairing gradVec (fderiv ℝ normalField point vec) =
        pairing (fderiv ℝ normalField point vec) dir := by
      rw [pair_comm gradVec, hgDecomp, pair_add_right, pair_smul_right, he, mul_zero, add_zero]
    have hng : pairing (fderiv ℝ normalField point vec) dir = pairing change vec := by
      change _ = pairing (normalVariation graph.defining point dir) vec
      rw [variation_formula hf hn hu dir, pair_smul_left, perp, pair_sub_left, pair_smul_left,
        pair_comm normal vec, hvn, mul_zero, sub_zero, tangent_pair _ _ hvr]
      have hx := variation_formula hf hn hu vec
      have hy := congrArg (fun val => pairing val dir) hx
      change pairing (tangent point (fderiv ℝ normalField point vec)) dir = _ at hy
      rw [tangent_pair _ _ hrd, pair_smul_left, perp, pair_sub_left, pair_smul_left,
        pair_comm normal dir, horth, mul_zero, sub_zero, tangent_pair _ _ hrd] at hy
      rw [hy, hessian_vec_symm hf vec dir hvr hrd]
    have hcg : pairing (fderiv ℝ gradField point vec) dir = pairing c vec := by
      rw [hessian_vec_symm ha vec dir hvr hrd]
      exact (tangent_pair _ _ hvr).symm
    have hva : fderiv ℝ graph.distance point vec = pairing dir vec := by
      rw [← pairing_grad_apply dA vec hvr]
      change pairing gradVec vec = _
      rw [hgDecomp, pair_add_left, pair_smul_left, pair_comm normal vec, hvn, mul_zero, add_zero]
    rw [hz] at hd'
    simp only [zero_smul, add_zero, Nat.reduceSub, pow_one, Nat.cast_ofNat] at hd'
    change 0 = (pairing (fderiv ℝ gradField point vec) gradVec +
        pairing gradVec (fderiv ℝ gradField point vec) - 2 * omega *
        (pairing (fderiv ℝ gradField point vec) normal + pairing gradVec (fderiv ℝ normalField point vec)) +
        scale ^ 2 * (2 * graph.distance point * fderiv ℝ graph.distance point vec)) / 2 at hd'
    rw [pair_comm gradVec (fderiv ℝ gradField point vec), hdp, hnp, hng, hcg, hva] at hd'
    simp only [pair_sub_left, pair_add_left, pair_smul_left, perp, pair_comm normal vec,
      hvn, mul_zero, sub_zero]
    change omega * pairing change vec - (pairing c vec + coeff * pairing dir vec) = 0
    dsimp [omega, coeff] at *
    linarith only [hd']
  let err := omega • change - (perp normal c + coeff • dir)
  have herrRad : inner ℝ point.2 err.2 = 0 := by
    have hn' : inner ℝ point.2 change.2 = 0 := tangent_radial hu _
    have hc' : inner ℝ point.2 c.2 = 0 := tangent_radial hu _
    simp [err, perp, inner_sub_right, inner_add_right, real_inner_smul_right, hn', hc', hrn, hrd]
  have herrOrth : pairing err normal = 0 := by
    have hnv : pairing change normal = 0 := by
      change pairing (normalVariation graph.defining point dir) normal = 0
      rw [variation_formula hf hn hu dir, pair_smul_left, pair_perp _ _ hnu, mul_zero]
    simp [err, hnv, pair_perp _ _ hnu, horth]
  have hzeroLen : length err = 0 := by
    have hh := htest err herrRad herrOrth
    change pairing err err = 0 at hh
    rw [← length_sq] at hh
    nlinarith
  exact sub_eq_zero.mp ((length_eq_zero err).mp hzeroLen)

end Cartan.AngularCylinder.Contact
