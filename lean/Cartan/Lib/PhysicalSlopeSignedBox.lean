import Cartan.Lib.PhysicalSlopePolarChords
import Cartan.Lib.FoldedShapeSphereClosure

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Cartan.PhysicalSlopeSignedBox

open PhysicalChamberOrbitChords PhysicalChamberForms FoldedShapeSphereClosure

private def flip : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-(ContinuousLinearMap.snd ℝ ℝ ℝ))

private theorem closed_partials {scalar : ℝ × ℝ → ℝ} (smooth : ContDiff ℝ 1 scalar) {cap : ℝ}
    (odd : ∀ site ∈ box, scalar (site.1, -site.2) = -scalar site)
    (estimate : ∀ site ∈ chamber, |fderiv ℝ scalar site (1, 0)| ≤ cap ∧
      |fderiv ℝ scalar site (0, 1)| ≤ cap * Real.sin site.1) :
    ∀ site ∈ box, |fderiv ℝ scalar site (1, 0)| ≤ cap ∧
      |fderiv ℝ scalar site (0, 1)| ≤ cap * Real.sin site.1 := by
  let good := {site : ℝ × ℝ | |fderiv ℝ scalar site (1, 0)| ≤ cap ∧
      |fderiv ℝ scalar site (0, 1)| ≤ cap * Real.sin site.1}
  have continuousAxis (vel : ℝ × ℝ) : Continuous (fun site => |fderiv ℝ scalar site vel|) :=
    ((smooth.continuous_fderiv (by norm_num)).clm_apply continuous_const).abs
  have closed : IsClosed good := (isClosed_le (continuousAxis (1, 0)) continuous_const).inter
    (isClosed_le (continuousAxis (0, 1)) (continuous_const.mul (Real.continuous_sin.comp continuous_fst)))
  have regular : signedRegular ⊆ good := by
    rintro site ⟨beta, neg | pos⟩
    · let region := Ioo (0 : ℝ) (Real.pi / 2) ×ˢ Ioo (-(Real.pi / 6)) 0
      have member : site ∈ region := ⟨beta, neg⟩
      have germ : scalar ∘ flip =ᶠ[𝓝 site] -scalar := by
        filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds member] with pair inside
        exact odd pair ⟨Ioo_subset_Icc_self inside.1, inside.2.1.le, by linarith [inside.2.2, Real.pi_pos]⟩
      have derivative := germ.fderiv_eq (𝕜 := ℝ)
      rw [fderiv_comp _ (smooth.differentiable (by norm_num) _) flip.differentiableAt,
        flip.fderiv, fderiv_neg] at derivative
      have transport (vel : ℝ × ℝ) : fderiv ℝ scalar (flip site) (flip vel) = -fderiv ℝ scalar site vel :=
        congrArg (fun linear : (ℝ × ℝ) →L[ℝ] ℝ => linear vel) derivative
      have radial : flip (1, 0) = (1, 0) := by simp [flip]
      have angular : flip (0, 1) = -(0, 1) := by simp [flip]
      have inside : flip site ∈ chamber := ⟨beta, neg_pos.mpr neg.2, by change -site.2 < _; linarith [neg.1]⟩
      obtain ⟨rad, ang⟩ := estimate _ inside
      have radEq := congrArg abs (transport (1, 0))
      have angEq := congrArg abs (transport (0, 1))
      simp only [radial, abs_neg] at radEq
      simp only [angular, map_neg, abs_neg] at angEq
      exact ⟨radEq ▸ rad, angEq ▸ ang⟩
    · exact estimate site ⟨beta, pos⟩
  exact fun site inside => closure_minimal regular closed (box_in_closure inside)

theorem signed_chord_bound {scalar : ℝ × ℝ → ℝ} (smooth : ContDiff ℝ 1 scalar) {cap : ℝ}
    (nonnegative : 0 ≤ cap) (odd : ∀ site ∈ box, scalar (site.1, -site.2) = -scalar site)
    (estimate : ∀ site ∈ chamber, |fderiv ℝ scalar site (1, 0)| ≤ cap ∧
      |fderiv ℝ scalar site (0, 1)| ≤ cap * Real.sin site.1) :
    ∀ first ∈ box, ∀ second ∈ box, dist (scalar first) (scalar second) ≤
      (4 * cap) * dist (reference first) (reference second) := by
  have allPartials := closed_partials smooth odd estimate
  have radial (beta other label : ℝ) (hb : beta ∈ Icc 0 (Real.pi / 2)) (ho : other ∈ Icc 0 (Real.pi / 2))
      (hl : label ∈ Icc (-(Real.pi / 6)) (Real.pi / 6)) :
      dist (scalar (beta, label)) (scalar (other, label)) ≤ cap * |beta - other| := by
    have path (arg : ℝ) : HasDerivAt (fun time => scalar (time, label)) (fderiv ℝ scalar (arg, label) (1, 0)) arg :=
      (smooth.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt arg
        ((hasDerivAt_id arg).prodMk (hasDerivAt_const arg label))
    simpa only [Real.dist_eq, Real.norm_eq_abs] using (convex_Icc (0 : ℝ) (Real.pi / 2)).norm_image_sub_le_of_norm_deriv_le
      (fun arg _ => (path arg).differentiableAt)
      (fun arg member => by rw [(path arg).deriv, Real.norm_eq_abs]; exact (allPartials _ ⟨member, hl⟩).1) ho hb
  have angular (beta label other : ℝ) (hb : beta ∈ Icc 0 (Real.pi / 2))
      (hl : label ∈ Icc (-(Real.pi / 6)) (Real.pi / 6)) (ho : other ∈ Icc (-(Real.pi / 6)) (Real.pi / 6)) :
      dist (scalar (beta, label)) (scalar (beta, other)) ≤ cap * Real.sin beta * |label - other| := by
    have path (arg : ℝ) : HasDerivAt (fun time => scalar (beta, time)) (fderiv ℝ scalar (beta, arg) (0, 1)) arg :=
      (smooth.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt arg
        ((hasDerivAt_const arg beta).prodMk (hasDerivAt_id arg))
    simpa only [Real.dist_eq, Real.norm_eq_abs] using (convex_Icc (-(Real.pi / 6)) (Real.pi / 6)).norm_image_sub_le_of_norm_deriv_le
      (fun arg _ => (path arg).differentiableAt)
      (fun arg member => by rw [(path arg).deriv, Real.norm_eq_abs]; exact (allPartials _ ⟨hb, member⟩).2) ho hl
  have ordered (first second : ℝ × ℝ) (member : first ∈ box) (other : second ∈ box)
      (order : Real.sin first.1 ≤ Real.sin second.1) : dist (scalar first) (scalar second) ≤
        (4 * cap) * dist (reference first) (reference second) := by
    obtain ⟨betaBound, labelBound⟩ := PhysicalSlopePolarChords.polar_chord_controls member other
    rw [min_eq_left order] at labelBound
    have joint := (dist_triangle (scalar first) (scalar (first.1, second.2)) (scalar second)).trans
      (add_le_add (angular _ _ _ member.1 member.2 other.2) (radial _ _ _ member.1 other.1 other.2))
    linarith only [joint, mul_le_mul_of_nonneg_left betaBound nonnegative, mul_le_mul_of_nonneg_left labelBound nonnegative]
  intro first member second other
  rcases le_total (Real.sin first.1) (Real.sin second.1) with order | order
  · exact ordered _ _ member other order
  · rw [dist_comm (scalar first), dist_comm (reference first)]
    exact ordered _ _ other member order

end Cartan.PhysicalSlopeSignedBox
