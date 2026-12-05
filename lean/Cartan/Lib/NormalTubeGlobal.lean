import Cartan.Lib.NormalTubeLocal

/-!
The global normal tube of a compact hypersurface of the unit sphere: a uniform radius below which
normal points have unique feet and heights, together with smooth local inverses.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff InnerProductSpace

namespace Cartan.NormalTube

open Cartan.Round

variable {n : ℕ}

/-- The box of a chart. -/
def chartBox (y : Space n) (ε : ℝ) : Set (Space n × ℝ × ℝ) :=
  Metric.ball y ε ×ˢ (Metric.ball (0 : ℝ) ε ×ˢ Metric.ball (1 : ℝ) ε)

/-- A chart with its local tube inverse. -/
structure TubeChart (P : Set (Space (n + 2))) (N : Space (n + 2) → Space (n + 2)) where
  X : Space n → Space (n + 2)
  U : Set (Space n)
  y : Space n
  ε : ℝ
  η : ℝ
  G : Space (n + 2) → Space n × ℝ × ℝ
  chart : IsNormalChart P N X U
  hy : y ∈ U
  ε_pos : 0 < ε
  ε_lt : ε < 1
  ball_sub : Metric.ball y ε ⊆ U
  inj : InjOn (tubeMap N X) (chartBox y ε)
  img_open : ∀ V ⊆ chartBox y ε, IsOpen V → IsOpen (tubeMap N X '' V)
  left_inv : ∀ z ∈ chartBox y ε, G (tubeMap N X z) = z
  smooth : ContDiffOn ℝ ∞ G (tubeMap N X '' chartBox y ε)
  η_pos : 0 < η
  cover : ∀ q ∈ P, dist q (X y) < η → ∃ x ∈ Metric.ball y ε, X x = q

theorem IsNormalChart.exists_eta {P : Set (Space (n + 2))} {N : Space (n + 2) → Space (n + 2)}
    {X : Space n → Space (n + 2)} {U : Set (Space n)} (h : IsNormalChart P N X U) {y : Space n}
    (hy : y ∈ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ q ∈ P, dist q (X y) < η → ∃ x ∈ Metric.ball y ε, X x = q := by
  obtain ⟨_, _, _, hemb, O, hO, himg⟩ := h.param
  set s : Set U := {b | (b : Space n) ∈ Metric.ball y ε}
  have hs : IsOpen s := Metric.isOpen_ball.preimage continuous_subtype_val
  obtain ⟨t, ht, hts⟩ := hemb.isInducing.isOpen_iff.mp hs
  have hyt : X y ∈ t := by
    have : (⟨y, hy⟩ : U) ∈ s := by simp [s, hε]
    rw [← hts] at this
    exact this
  have hyO : X y ∈ O := by
    have : X y ∈ X '' U := mem_image_of_mem X hy
    rw [himg] at this
    exact this.2
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.mp (ht.inter hO) _ ⟨hyt, hyO⟩
  refine ⟨η, hη, fun q hq hqd => ?_⟩
  have hq' := hball (Metric.mem_ball.mpr hqd)
  have : q ∈ X '' U := by rw [himg]; exact ⟨hq, hq'.2⟩
  obtain ⟨b, hb, rfl⟩ := this
  have : (⟨b, hb⟩ : U) ∈ s := by rw [← hts]; exact hq'.1
  exact ⟨b, this, rfl⟩

theorem exists_tubeChart {P : Set (Space (n + 2))} {N : Space (n + 2) → Space (n + 2)}
    (hP : ∀ p ∈ P, ‖p‖ = 1) (hN : UnitNormal n P N) (hreg : Regular n P) {p : Space (n + 2)}
    (hp : p ∈ P) : ∃ c : TubeChart P N, c.X c.y = p := by
  obtain ⟨⟨X, y⟩, hXy, U, hyU, hparam⟩ := hreg p hp
  have h : IsNormalChart P N X U := ⟨hparam, hP, hN⟩
  obtain ⟨ε, hε, hε1, hball, G, hinj, himg, hG, hGc⟩ := h.local_tube hyU
  obtain ⟨η, hη, hcov⟩ := h.exists_eta hyU hε
  exact ⟨⟨X, U, y, ε, η, G, h, hyU, hε, hε1, hball, hinj, himg, hG, hGc, hη, hcov⟩, hXy⟩

theorem mem_ball_zero_real {r a : ℝ} : a ∈ Metric.ball (0 : ℝ) r ↔ |a| < r := by
  simp [Real.norm_eq_abs]

/-- The global tube theorem. -/
theorem tube_global {P : Set (Space (n + 2))} {N : Space (n + 2) → Space (n + 2)}
    (hP : ∀ p ∈ P, ‖p‖ = 1) (hPc : IsCompact P) (hPne : P.Nonempty) (hN : UnitNormal n P N)
    (hreg : Regular n P) :
    ∃ R > 0,
      (∀ p₁ ∈ P, ∀ p₂ ∈ P, ∀ a₁ a₂ : ℝ, |a₁| < R → |a₂| < R →
        normalPoint p₁ (N p₁) a₁ = normalPoint p₂ (N p₂) a₂ → p₁ = p₂ ∧ a₁ = a₂) ∧
      (∀ r, 0 < r → r ≤ R → ∀ p ∈ P, ∀ a : ℝ, |a| < r → ∃ c : TubeChart P N, ∃ V : Set (Space (n + 2)),
        IsOpen V ∧ normalPoint p (N p) a ∈ V ∧ ContDiffOn ℝ ∞ c.G V ∧
        ∀ q ∈ V, ‖q‖ = 1 → (c.G q).1 ∈ Metric.ball c.y c.ε ∧ |(c.G q).2.1| < r ∧
          q = normalPoint (c.X (c.G q).1) (N (c.X (c.G q).1)) (c.G q).2.1) := by
  have hc : ∀ p : P, ∃ c : TubeChart P N, c.X c.y = p := fun p => exists_tubeChart hP hN hreg p.2
  choose c hc using hc
  obtain ⟨t, ht⟩ := hPc.elim_finite_subcover (fun i : P => Metric.ball (i : Space (n + 2)) ((c i).η / 2))
    (fun _ => Metric.isOpen_ball) (fun p hp => mem_iUnion.mpr ⟨⟨p, hp⟩, by
      simp [(c _).η_pos]⟩)
  have htne : t.Nonempty := by
    obtain ⟨p, hp⟩ := hPne
    obtain ⟨i, hi, _⟩ := mem_iUnion₂.mp (ht hp)
    exact ⟨i, hi⟩
  set m : P → ℝ := fun i => min ((c i).η / 2) (c i).ε
  obtain ⟨i₀, hi₀, hmin⟩ := t.exists_min_image m htne
  set μ := m i₀
  have hμ : 0 < μ := lt_min (half_pos (c i₀).η_pos) (c i₀).ε_pos
  have hμη : ∀ j ∈ t, μ ≤ (c j).η / 2 := fun j hj => (hmin j hj).trans (min_le_left _ _)
  have hμε : ∀ j ∈ t, μ ≤ (c j).ε := fun j hj => (hmin j hj).trans (min_le_right _ _)
  -- every point of `P` lies in a chart image together with its `μ`-neighbourhood
  have hloc : ∀ p ∈ P, ∃ j ∈ t, ∀ q ∈ P, dist q p < μ → ∃ x ∈ Metric.ball (c j).y (c j).ε,
      (c j).X x = q := by
    intro p hp
    obtain ⟨j, hj, hpj⟩ := mem_iUnion₂.mp (ht hp)
    refine ⟨j, hj, fun q hq hqd => (c j).cover q hq ?_⟩
    rw [hc j]
    have := Metric.mem_ball.mp hpj
    calc dist q j ≤ dist q p + dist p j := dist_triangle _ _ _
      _ < μ + (c j).η / 2 := add_lt_add hqd this
      _ ≤ (c j).η / 2 + (c j).η / 2 := by linarith [hμη j hj]
      _ = (c j).η := by ring
  have hnormP : ∀ p ∈ P, ‖N p‖ = 1 ∧ ⟪p, N p⟫_ℝ = 0 := by
    intro p hp
    obtain ⟨patch, hpatch⟩ := hreg p hp
    have := hN.2 p patch hpatch
    have h2 := this.2.1
    rw [hpatch.1] at h2
    exact ⟨this.1, h2⟩
  refine ⟨μ / 4, by positivity, ?_, ?_⟩
  · intro p₁ hp₁ p₂ hp₂ a₁ a₂ ha₁ ha₂ heq
    obtain ⟨j, hj, hcov⟩ := hloc p₁ hp₁
    have hd1 := dist_normalPoint_le (hP p₁ hp₁) (hnormP p₁ hp₁).1 (hnormP p₁ hp₁).2 a₁
    have hd2 := dist_normalPoint_le (hP p₂ hp₂) (hnormP p₂ hp₂).1 (hnormP p₂ hp₂).2 a₂
    have hdist : dist p₂ p₁ < μ := by
      rw [dist_eq_norm]
      calc ‖p₂ - p₁‖ = ‖(normalPoint p₁ (N p₁) a₁ - p₁) - (normalPoint p₂ (N p₂) a₂ - p₂)‖ := by
            rw [heq]; congr 1; abel
        _ ≤ ‖normalPoint p₁ (N p₁) a₁ - p₁‖ + ‖normalPoint p₂ (N p₂) a₂ - p₂‖ := norm_sub_le _ _
        _ < μ := by linarith
    obtain ⟨x₁, hx₁, rfl⟩ := hcov p₁ hp₁ (by simp [hμ])
    obtain ⟨x₂, hx₂, rfl⟩ := hcov p₂ hp₂ hdist
    have hεj := hμε j hj
    have hz₁ : ((x₁, a₁, 1) : Space n × ℝ × ℝ) ∈ chartBox (c j).y (c j).ε :=
      ⟨hx₁, mem_ball_zero_real.mpr (by linarith), by simp [(c j).ε_pos]⟩
    have hz₂ : ((x₂, a₂, 1) : Space n × ℝ × ℝ) ∈ chartBox (c j).y (c j).ε :=
      ⟨hx₂, mem_ball_zero_real.mpr (by linarith), by simp [(c j).ε_pos]⟩
    have := (c j).inj hz₁ hz₂ (by rw [tubeMap_one, tubeMap_one]; exact heq)
    simp only [Prod.mk.injEq] at this
    exact ⟨by rw [this.1], this.2.1⟩
  · intro r hr hrR p hp a ha
    obtain ⟨j, hj, hcov⟩ := hloc p hp
    obtain ⟨x₀, hx₀, hx₀p⟩ := hcov p hp (by simp [hμ])
    have hεj := hμε j hj
    have hrε : r < (c j).ε := by linarith
    set B := Metric.ball (c j).y (c j).ε ×ˢ (Metric.ball (0 : ℝ) r ×ˢ Metric.ball (1 : ℝ) (c j).ε)
    have hB : B ⊆ chartBox (c j).y (c j).ε := by
      intro z hz
      exact ⟨hz.1, Metric.ball_subset_ball hrε.le hz.2.1, hz.2.2⟩
    have hBo : IsOpen B := Metric.isOpen_ball.prod (Metric.isOpen_ball.prod Metric.isOpen_ball)
    refine ⟨c j, tubeMap N (c j).X '' B, (c j).img_open B hB hBo, ?_, (c j).smooth.mono
      (image_mono hB), ?_⟩
    · refine ⟨(x₀, a, 1), ⟨hx₀, mem_ball_zero_real.mpr ha, by simp [(c j).ε_pos]⟩, ?_⟩
      rw [tubeMap_one, hx₀p]
    · rintro q ⟨⟨x, b, ρ⟩, hz, rfl⟩ hq
      have hG := (c j).left_inv _ (hB hz)
      rw [hG]
      have hxU : x ∈ (c j).U := (c j).ball_sub hz.1
      have hn := (c j).chart.norm_normalPoint_chart hxU b
      have hρ : ρ = 1 := by
        rw [tubeMap, norm_smul, hn, mul_one, Real.norm_eq_abs] at hq
        have h1 := hz.2.2
        rw [Metric.mem_ball, Real.dist_eq] at h1
        have := (c j).ε_lt
        rcases abs_cases ρ with ⟨h, _⟩ | ⟨h, _⟩ <;> [linarith; (rw [abs_lt] at h1; linarith)]
      subst hρ
      exact ⟨hz.1, mem_ball_zero_real.mp hz.2.1, by rw [tubeMap_one]⟩

end Cartan.NormalTube
