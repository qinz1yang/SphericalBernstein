import Cartan.Spec.cartan_physical_distance_closed_parameter_set
import Cartan.Spec.cartan_physical_distance_gated_area_functional
import Cartan.Spec.cartan_physical_distance_slope_representatives
import Cartan.Spec.linear_nondivergence_interior_schauder
import Cartan.Spec.cartan_physical_distance_schauder_representatives
import Cartan.Spec.ambient_holder_two_jet_subsequence
import Cartan.Spec.cartan_physical_distance_gate_jet_limit

namespace Cartan.Glue

open Filter Topology PhysicalDistanceHomotopy

theorem cartan_physical_distance_closed_parameter_set :
    Spec.cartan_physical_distance_gated_area_functional →
    Spec.cartan_physical_distance_slope_representatives →
    Spec.linear_nondivergence_interior_schauder →
    Spec.cartan_physical_distance_schauder_representatives →
    Spec.ambient_holder_two_jet_subsequence →
    Spec.cartan_physical_distance_gate_jet_limit →
    Spec.cartan_physical_distance_closed_parameter_set := by
  intro areaVariation slopeEstimate schauder hessianEstimate compactness gateLimit
  intro dim center normal dimension tube bounds
  have zeroSigned : SignedC2 dim center 0 :=
    ⟨contDiff_const, by intros; rfl, by intros; simp⟩
  have zeroGate : Gate dim center 0 (1 / 2000) := by
    constructor
    · intro point member
      norm_num
    · intro beta label inside
      have sectionZero : sectionHeight dim center 0 = fun _ _ => 0 := rfl
      have jetZero : (fun axis => derivAxis axis (sectionHeight dim center 0) beta label) = 0 := by
        funext axis
        by_cases first : axis = 0 <;> simp [derivAxis, sectionZero, first]
      rw [distanceSquare, jetZero, sectionZero]
      norm_num [Cartan.quadratic]
  have variation := areaVariation dim center normal dimension tube bounds
  refine ⟨⟨0, ⟨zeroSigned, ?_⟩, zeroGate⟩, IsSeqClosed.isClosed ?_⟩
  · intro test testSigned
    obtain ⟨functional, _, formula⟩ := variation test testSigned
    have atZero := formula 0 zeroSigned zeroGate
    change HasDerivAt _ ((1 - (0 : ℝ)) * firstArea dim center 0 test) 0
    rw [sub_zero, one_mul, firstArea, atZero.deriv]
    exact atZero
  · intro times time members timeLimit
    obtain ⟨exponent, bound, positive, small, nonnegative, firstBound⟩ :=
      slopeEstimate dim center normal dimension tube bounds
    obtain ⟨beta, cap, betaPositive, betaSmall, capNonneg, secondBound⟩ :=
      hessianEstimate schauder dim center normal dimension tube bounds exponent bound
        positive small nonnegative
    have witnesses (index : ℕ) : ∃ representative : Height dim,
        Solves dim center (times index : ℝ) representative ∧
        Gate dim center representative (1 / 2000) ∧
        EllipticRegularity.HolderJetBound Set.univ 2 beta cap representative := by
      obtain ⟨height, solved, gated⟩ := members index
      obtain ⟨representative, _, controlled⟩ := secondBound (times index) height solved gated
        (firstBound (times index) height solved gated)
      exact ⟨representative, controlled⟩
    choose heights solved gated controlled using witnesses
    obtain ⟨subseq, height, regular, increasing, jetLimit⟩ :=
      compactness (dim + 6) beta cap betaPositive betaSmall capNonneg heights
        (fun index => (solved index).1.regular) controlled
    obtain ⟨signed, gate⟩ := gateLimit dim center normal dimension tube bounds
      (fun index => heights (subseq index)) height (fun index => (solved (subseq index)).1)
      regular (fun index => gated (subseq index)) jetLimit
    refine ⟨height, ⟨signed, ?_⟩, gate⟩
    intro test testSigned
    obtain ⟨functional, continuous, formula⟩ := variation test testSigned
    have timeReal : Tendsto (fun index => (times (subseq index) : ℝ)) atTop (𝓝 (time : ℝ)) :=
      (continuous_subtype_val.tendsto time).comp (timeLimit.comp increasing.tendsto_atTop)
    have rhsLimit : Tendsto (fun index => (1 - (times (subseq index) : ℝ)) *
        firstArea dim center 0 test) atTop (𝓝 ((1 - (time : ℝ)) * firstArea dim center 0 test)) :=
      (tendsto_const_nhds.sub timeReal).mul tendsto_const_nhds
    have atIndex (index : ℕ) :=
      (formula _ (solved (subseq index)).1 (gated (subseq index))).unique
        ((solved (subseq index)).2 test testSigned)
    have valueLimit := (continuous.tendsto _).comp jetLimit
    have equal : functional (PhysicalDistanceJetFields.ofHeight height regular) =
        (1 - (time : ℝ)) * firstArea dim center 0 test :=
      tendsto_nhds_unique (valueLimit.congr (fun index => atIndex index)) rhsLimit
    exact equal ▸ formula height signed gate

end Cartan.Glue
