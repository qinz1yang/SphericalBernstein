import Cartan.Proof.ambient_holder_two_jet_subsequence
import Cartan.Proof.cartan_physical_distance_gate_jet_limit
import Cartan.Proof.cartan_physical_distance_gated_area_functional
import Cartan.Proof.physical_distance_gated_solution_trace_congruence
import Cartan.Proof.schauder_atlas_second_jet_extension
import Cartan.Lib.PhysicalDistanceZeroParameter
import Cartan.Spec.cartan_physical_distance_closed_parameter_set

noncomputable section

open Set Filter Topology

namespace Cartan.PhysicalDistanceAtlasLimit

open PhysicalDistanceHomotopy PhysicalDistanceSchauder PhysicalSchauderAtlas EllipticRegularity

variable {dim : ℕ} {center : PhysicalCenter} {normal : Vec (dim + 6) → Vec (dim + 6)}

def UniformChartSolutions (atlas : Atlas (dim + 4) (dim + 6) (centerSet dim center)) :=
  ∃ exponent bound : ℝ, 0 < exponent ∧ exponent ≤ 1 ∧ 0 ≤ bound ∧
    ∀ time ∈ parameters dim center, ∃ height : Height dim,
      Solves dim center (time : ℝ) height ∧ Gate dim center height (1 / 2000) ∧
      ∀ index, HolderJetBound (ball (dim + 4) 1) 2 exponent bound (height ∘ (atlas.patch index).chart)

theorem isClosed_of_chart_bounds (dimension : dim = 4 ∨ dim = 6)
    (tube : PhysicalSignedTube.SignedTube dim center normal) (bounds : PhysicalChamberForms.ChamberBounds dim center)
    {atlas : Atlas (dim + 4) (dim + 6) (centerSet dim center)} (controlled : UniformChartSolutions atlas) :
    IsClosed (parameters dim center) := by
  obtain ⟨exponent, bound, positive, small, nonnegative, witnesses⟩ := controlled
  obtain ⟨cap, capNonneg, extend⟩ := Proof.schauder_atlas_second_jet_extension _ _ _ atlas
    exponent bound positive small nonnegative
  apply IsSeqClosed.isClosed
  intro times target members timesLimit
  choose heights solutions gates jets using fun index => witnesses (times index) (members index)
  let family := fun index => atlas.extend (heights index)
  have rep (index : ℕ) := extend (heights index) (jets index)
  have regular (index : ℕ) : ContDiff ℝ 2 (family index) := contDiffOn_univ.mp (rep index).2.regular
  have valid (index : ℕ) := Proof.physical_distance_gated_solution_trace_congruence dim center normal
    (by omega) tube (times index) (1 / 2000) (heights index) (family index)
    (solutions index) (gates index) (rep index).1 (regular index)
  obtain ⟨select, height, smooth, increasing, jetsLimit⟩ := Proof.ambient_holder_two_jet_subsequence
    _ exponent cap positive small capNonneg family regular (fun index => (rep index).2)
  obtain ⟨signed, gated⟩ := Proof.cartan_physical_distance_gate_jet_limit dim center normal dimension tube bounds
    (fun index => family (select index)) height (fun index => (valid (select index)).1.1) smooth
    (fun index => (valid (select index)).2) jetsLimit
  refine ⟨height, ⟨signed, ?_⟩, gated⟩
  intro test testSigned
  obtain ⟨variation, continuous, formula⟩ := Proof.cartan_physical_distance_gated_area_functional
    dim center normal dimension tube bounds test testSigned
  have timeLimit : Tendsto (fun index => (times (select index) : ℝ)) atTop (𝓝 (target : ℝ)) :=
    (continuous_subtype_val.tendsto target).comp (timesLimit.comp increasing.tendsto_atTop)
  have rhs := (tendsto_const_nhds (x := (1 : ℝ)) |>.sub timeLimit).mul
    (tendsto_const_nhds (x := firstArea dim center 0 test))
  have atIndex (index : ℕ) := (formula _ (valid (select index)).1.1 (valid (select index)).2).unique
    ((valid (select index)).1.2 test testSigned)
  have limit := (continuous.tendsto _).comp jetsLimit
  exact (tendsto_nhds_unique (limit.congr atIndex) rhs) ▸ formula height signed gated

theorem closed_parameter_set_of_chart_bounds
    (estimates : ∀ (dim : ℕ) (center : PhysicalCenter) (normal : Vec (dim + 6) → Vec (dim + 6)),
      (dim = 4 ∨ dim = 6) → PhysicalSignedTube.SignedTube dim center normal →
      PhysicalChamberForms.ChamberBounds dim center →
      ∃ atlas : Atlas (dim + 4) (dim + 6) (centerSet dim center), UniformChartSolutions atlas) :
    Spec.cartan_physical_distance_closed_parameter_set := by
  intro dim center normal dimension tube bounds
  let _ : NeZero dim := ⟨by omega⟩
  obtain ⟨atlas, controlled⟩ := estimates dim center normal dimension tube bounds
  exact ⟨PhysicalDistanceZeroParameter.zero_mem_parameters tube bounds,
    isClosed_of_chart_bounds dimension tube bounds controlled⟩

end Cartan.PhysicalDistanceAtlasLimit
