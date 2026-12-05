import Cartan.Spec.schauder_atlas_c2_first_jet_lipschitz

namespace Cartan.Proof

open PhysicalSchauderAtlas EllipticRegularity

private theorem existsChartFirstJetBound {dim : ℕ} {graph : Vec dim → ℝ}
    (regular : ContDiffOn ℝ 2 graph (ball dim 3)) :
    ∃ cap : ℝ, ∀ bound ≥ cap, HolderJetBound (ball dim 2) 1 1 bound graph := by
  let closed := Metric.closedBall (0 : Vec dim) 2
  have outer : closed ⊆ ball dim 3 := Metric.closedBall_subset_ball (by norm_num)
  have inner : ball dim 2 ⊆ closed := Metric.ball_subset_closedBall
  have compact : IsCompact closed := isCompact_closedBall _ _
  have jetRegular : ContDiffOn ℝ 1 (iteratedFDeriv ℝ 1 graph) closed := by
    intro point hpoint
    have atPoint : ContDiffAt ℝ 2 graph point :=
      regular.contDiffAt (Metric.isOpen_ball.mem_nhds (outer hpoint))
    exact (atPoint.iteratedFDeriv_right (m := 1) (i := 1) (by norm_num)).contDiffWithinAt
  obtain ⟨valueCap, values⟩ := compact.exists_bound_of_continuousOn (f := graph)
    (regular.continuousOn.mono outer)
  obtain ⟨jetCap, jets⟩ := compact.exists_bound_of_continuousOn
    (f := iteratedFDeriv ℝ 1 graph) jetRegular.continuousOn
  obtain ⟨lip, lipschitz⟩ := jetRegular.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall _ _) compact
  refine ⟨max (max valueCap jetCap) (lip : ℝ), ?_⟩
  intro bound hbound
  have caps := (le_max_left (max valueCap jetCap) (lip : ℝ)).trans hbound
  refine ⟨(regular.of_le (by norm_num)).mono (inner.trans outer), ?_, ?_⟩
  · intro order horder point hpoint
    interval_cases order
    · rw [norm_iteratedFDeriv_zero]
      exact (values point (inner hpoint)).trans ((le_max_left _ _).trans caps)
    · exact (jets point (inner hpoint)).trans ((le_max_right _ _).trans caps)
  · intro first hfirst second hsecond
    rw [Real.rpow_one]
    have estimate := lipschitzOnWith_iff_dist_le_mul.mp lipschitz
      first (inner hfirst) second (inner hsecond)
    rw [dist_eq_norm, dist_eq_norm] at estimate
    exact estimate.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hbound)
      (norm_nonneg _))

theorem schauder_atlas_c2_first_jet_lipschitz :
    Cartan.Spec.schauder_atlas_c2_first_jet_lipschitz := by
  classical
  intro dim amb carrier atlas height heightRegular
  have patches (index : Fin atlas.count) := existsChartFirstJetBound
    (heightRegular.comp_contDiffOn ((atlas.patch index).regular.of_le (by norm_num)))
  choose cap cap_spec using patches
  obtain ⟨upper, upper_spec⟩ := (Set.finite_range cap).bddAbove
  refine ⟨max 0 upper, le_max_left _ _, fun index => cap_spec index _ ?_⟩
  exact (upper_spec (Set.mem_range_self index)).trans (le_max_right _ _)

end Cartan.Proof
