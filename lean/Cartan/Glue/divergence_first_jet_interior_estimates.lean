import Cartan.Spec.divergence_first_jet_interior_estimates
import Cartan.Spec.linear_divergence_form_interior_holder
import Cartan.Spec.divergence_jets_gradient_holder
import Cartan.Spec.divergence_jets_nondivergence_coefficients
import Cartan.Spec.linear_nondivergence_interior_schauder
import Cartan.Spec.linear_nondivergence_higher_schauder

namespace Cartan.Glue

open Cartan.DivergenceJets Cartan.EllipticRegularity

open scoped ContDiff

/-- The controlled equation restricts to smaller domains: the jet tube only shrinks. -/
theorem divergence_first_jet_controlled_mono {dim : ℕ} {s t : Set (Space dim)}
    {firstBound buffer lower upper : ℝ} {bounds : ℕ → ℝ} {flux : Jet dim → Space dim}
    {source : Jet dim → ℝ} {graph : Space dim → ℝ}
    (h : ControlledEquation s firstBound buffer lower upper bounds flux source graph)
    (hts : t ⊆ s) :
    ControlledEquation t firstBound buffer lower upper bounds flux source graph := by
  have tube : jetTube t graph buffer ⊆ jetTube s graph buffer := by
    rintro jet ⟨h1, point, hp, hd⟩
    exact ⟨hts h1, point, hts hp, hd⟩
  exact
    { regular := h.regular.mono hts
      height := fun p hp => h.height p (hts hp)
      slope := fun p hp => h.slope p (hts hp)
      equation := fun p hp => h.equation p (hts hp)
      coefficients := fun jet hj => h.coefficients jet (tube hj)
      derivatives := fun order jet hj => h.derivatives order jet (tube hj)
      symmetric := fun jet hj => h.symmetric jet (tube hj)
      elliptic := fun jet hj => h.elliptic jet (tube hj) }

/-- A Hölder jet bound persists under enlarging the constant. -/
theorem divergence_first_jet_holder_mono {dim : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {domain : Set (Space dim)} {order : ℕ} {exponent bound bound' : ℝ}
    {u : Space dim → E} (h : HolderJetBound domain order exponent bound u)
    (hb : bound ≤ bound') : HolderJetBound domain order exponent bound' u where
  regular := h.regular
  bounded := fun j hj x hx => (h.bounded j hj x hx).trans hb
  holder := fun x hx y hy =>
    (h.holder x hx y hy).trans
      (mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg (norm_nonneg _) _))

theorem divergence_first_jet_interior_estimates :
    Cartan.Spec.linear_divergence_form_interior_holder →
    Cartan.Spec.divergence_jets_gradient_holder →
    Cartan.Spec.divergence_jets_nondivergence_coefficients →
    Cartan.Spec.linear_nondivergence_interior_schauder →
    Cartan.Spec.linear_nondivergence_higher_schauder →
    Cartan.Spec.divergence_first_jet_interior_estimates := by
  intro deGiorgi gradientHolder coefficients schauder higher
  have gradHolder := gradientHolder deGiorgi
  have schauderAll := higher schauder
  intro dim hdim center innerRadius outerRadius firstBound buffer lower upper bounds hinner hio
    hfirst hbuffer hlower hlu
  -- Induction on the order over nested balls with the common data fixed.
  have claim : ∀ k : ℕ, ∀ r R : ℝ, 0 < r → r < R → ∃ β C : ℝ, 0 < β ∧ β ≤ 1 ∧ 0 ≤ C ∧
      ∀ (flux : Jet dim → Space dim) (source : Jet dim → ℝ) (graph : Space dim → ℝ),
        ControlledEquation (Metric.ball center R) firstBound buffer lower upper bounds flux
          source graph →
        HolderJetBound (Metric.ball center r) (k + 1) β C graph := by
    intro k
    induction k with
    | zero =>
      intro r R hr hrR
      exact gradHolder dim hdim center r R firstBound buffer lower upper bounds hr hrR hfirst
        hbuffer hlower hlu
    | succ k ih =>
      intro r R hr hrR
      have hrm : r < (r + R) / 2 := by linarith
      have hmR : (r + R) / 2 < R := by linarith
      have hm0 : 0 < (r + R) / 2 := by linarith
      obtain ⟨β, C, hβ, hβ1, hC, hIH⟩ := ih ((r + R) / 2) R hm0 hmR
      obtain ⟨K, hK, hcoeff⟩ := coefficients dim hdim center ((r + R) / 2) firstBound buffer
        lower upper bounds hm0 hfirst hbuffer hlower hlu k β C hβ hβ1
      obtain ⟨β', C', hβ', hβ1', hC', hS⟩ := schauderAll dim hdim center r ((r + R) / 2) lower
        upper β (max K C) hr hrm hlower hlu hβ hβ1 k
      refine ⟨β', C', hβ', hβ1', hC', ?_⟩
      intro flux source graph hEq
      have hEqm := divergence_first_jet_controlled_mono hEq (Metric.ball_subset_ball hmR.le)
      have hJet := hIH flux source graph hEq
      obtain ⟨rhs, hNon, hA, hB⟩ := hcoeff flux source graph hEqm hJet
      have hHeight : ∀ x ∈ Metric.ball center ((r + R) / 2), |graph x| ≤ max K C := by
        intro x hx
        have hb := hJet.bounded 0 (Nat.zero_le _) x hx
        rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hb
        exact hb.trans (le_max_right _ _)
      exact hS (fun x => slopeDerivative flux (firstJet graph x)) rhs graph hNon hHeight
        (divergence_first_jet_holder_mono hA (le_max_left _ _))
        (divergence_first_jet_holder_mono hB (le_max_left _ _))
  intro order
  obtain ⟨β, C, -, -, hC, h⟩ := claim order innerRadius outerRadius hinner hio
  refine ⟨C, hC, ?_⟩
  intro flux source graph hEq
  refine ⟨?_, ?_⟩
  · show ContDiffOn ℝ (∞ : ℕ∞ω) graph (Metric.ball center outerRadius)
    rw [contDiffOn_infty]
    intro n p hp
    have hpd : dist p center < outerRadius := hp
    have hr'0 : 0 < (dist p center + outerRadius) / 2 := by
      have := dist_nonneg (x := p) (y := center)
      linarith
    have hr'R : (dist p center + outerRadius) / 2 < outerRadius := by linarith
    obtain ⟨β', C', -, -, -, h'⟩ := claim n ((dist p center + outerRadius) / 2) outerRadius
      hr'0 hr'R
    have hJ := h' flux source graph hEq
    have hpin : p ∈ Metric.ball center ((dist p center + outerRadius) / 2) := by
      show dist p center < (dist p center + outerRadius) / 2
      linarith
    have hcd : ContDiffAt ℝ n graph p :=
      (hJ.regular.of_le (by exact_mod_cast Nat.le_succ n)).contDiffAt
        (Metric.isOpen_ball.mem_nhds hpin)
    exact hcd.contDiffWithinAt
  · intro point hpoint
    exact (h flux source graph hEq).bounded order (Nat.le_succ order) point hpoint

end Cartan.Glue
