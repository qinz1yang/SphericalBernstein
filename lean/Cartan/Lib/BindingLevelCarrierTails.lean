import Cartan.Spec.folded_sharp_level_binding_decay
import Cartan.Proof.folded_binding_closed_gate_height_decay

noncomputable section

open Set

namespace Cartan.BindingLevelCarrierTails

open AngularCylinder FoldedSharpLevelCoordinates SharpContinuation

theorem strip_order {param : ℝ} (positive : 0 < param) :
    StrictMono (fun logq : ℝ => stripTime param (Real.exp logq)) := by
  intro left right less
  simpa only [stripTime, ite_eq_right positive.ne', Real.arsinh_lt_arsinh] using
    div_lt_div_of_pos_right (Real.exp_lt_exp.mpr less) (Real.sqrt_pos.mpr positive)

theorem signed_bound {height : Field ℝ} {logq error : ℝ}
    (odd : ∀ label ∈ labels, height logq (-label) = -height logq label)
    (bound : ∀ label ∈ Icc 0 (Real.pi/6), |height logq label| ≤ error) :
    ∀ label ∈ labels, |height logq label| ≤ error := by
  intro label inside
  rcases le_total 0 label with pos | neg
  · exact bound label ⟨pos,inside.2⟩
  · simpa only [odd label inside, abs_neg] using
      bound (-label) ⟨neg_nonneg.mpr neg, neg_le.mp inside.1⟩

theorem distance_decay {param : ℝ} (positive : 0 < param) {sectionMap : Field (Vec 4)}
    {height : Field ℝ} {graph : LevelGraph 6} (pres : Presentation param sectionMap height graph)
    (tail : ∀ error > (0 : ℝ), ∃ start : ℝ, ∀ logq ≥ start, ∀ label ∈ labels, |height logq label| ≤ error) :
    ∀ error > (0 : ℝ), ∃ cutoff : ℝ, ∀ point ∈ graph.carrier, cutoff ≤ |point.1| → |graph.distance point| ≤ error := by
  intro error errorPos
  obtain ⟨start, small⟩ := tail error errorPos
  refine ⟨max 1 (stripTime param (Real.exp start)), ?_⟩
  intro point member beyond
  have nonzero : point.1 ≠ 0 := by
    intro zero
    have bound := (le_max_left (1 : ℝ) (stripTime param (Real.exp start))).trans beyond
    norm_num [zero] at bound
  obtain ⟨logq,label,amp,rotation,inside,band,time,ray⟩ := pres.covers point member.1 member.2.1 nonzero
  have data := pres.on_ray logq label inside amp band rotation point.1 time
  rw [← ray, Prod.mk.eta] at data
  have equal : amp = height logq label := sub_eq_zero.mp (data.2.2.2.symm.trans member.2.2)
  rw [data.2.2.1, equal]
  exact small logq ((strip_order positive).le_iff_le.mp ((le_max_right ..).trans (beyond.trans_eq time))) label inside

theorem distance_on_closed_gate (moving : MovingData) (dim : ℕ) (large : 8 ≤ dim)
    (tube : Folded.BufferedTube moving (parameter dim)) :
    FineCenters moving dim (fun rows force => OnClosedGate dim (Folded.roundSection moving rows) force
      (fun height => ∀ graph : LevelGraph 6, Presentation (parameter dim) (Folded.roundSection moving rows) height graph →
        ∀ error > (0 : ℝ), ∃ cutoff : ℝ, ∀ point ∈ graph.carrier, cutoff ≤ |point.1| → |graph.distance point| ≤ error)) := by
  obtain ⟨cutoff,pos,decay⟩ := Proof.folded_binding_closed_gate_height_decay moving dim large tube
  have paramPos : 0 < parameter dim := div_pos (by norm_num) (sub_pos.mpr (by exact_mod_cast (show 1 < dim by omega)))
  refine ⟨cutoff,pos,?_⟩
  intro rows force ready time inTime map height solution gate graph pres
  apply distance_decay paramPos pres
  intro error errorPos
  obtain ⟨start,small⟩ := decay rows force ready time inTime map height solution gate error errorPos
  exact ⟨start,fun logq beyond => signed_bound (solution.odd logq) (fun label inside => small logq label beyond inside)⟩

end Cartan.BindingLevelCarrierTails
