import Cartan.Lib.FoldedGraphPresentation
import Cartan.Lib.FoldedGraphTargets

noncomputable section

open Set
open scoped Matrix.Norms.Frobenius

namespace Cartan.FoldedGraphDescent

open Folded FoldedGraphDiagonal FoldedGraphPresentation FoldedGraphTargets FoldedOrbitLift

def output {dim : ℕ} (field : Field (Vec 4)) (rep : Presentation dim) : Vec (dim + 6) :=
  act rep.rotation 1 (meridianPoint rep.axis (field rep.beta rep.label))

theorem realize {dim : ℕ} (positive : 0 < dim) (field : Field (Vec 4))
    (unit : ∀ rep : Presentation dim, ‖field rep.beta rep.label‖ = 1)
    (consistent : ∀ point (first second : Presentation dim), Presents first point → Presents second point →
      output field first = output field second) :
    ∃ lift : Sphere (dim + 4) → Sphere (dim + 5), IsMeridianLift field lift ∧
      range lift = orbitImage dim field := by
  classical
  choose rep represents using (fun point : Sphere (dim + 4) => exists_presentation positive point)
  let lift (point : Sphere (dim + 4)) : Sphere (dim + 5) := ⟨output field (rep point),
    mem_sphere_zero_iff_norm.mpr ((target_norm _ _ (rep point).axis_unit _).trans (unit _))⟩
  have graph : IsMeridianLift field lift := by
    intro point target
    constructor
    · rintro rfl
      refine ⟨_, (rep point).beta_mem, _, (rep point).label_mem, _, (rep point).axis_unit,
        (rep point).rotation, (represents point).1, ?_, rfl⟩
      simpa only [source_matrix] using (represents point).2
    · rintro ⟨beta, hb, label, hl, axis, hu, rotation, hax, hmat, htarget⟩
      let other : Presentation dim := ⟨beta, hb, label, hl, axis, hu, rotation⟩
      have hother : Presents other point := ⟨hax, by simpa only [source_matrix] using hmat⟩
      exact Subtype.ext ((consistent point _ other (represents point) hother).trans htarget.symm)
  refine ⟨lift, graph, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨point, rfl⟩
    obtain ⟨beta, hb, label, hl, axis, hu, rotation, _, _, image⟩ := (graph point (lift point)).mp rfl
    exact ⟨beta, hb, label, hl, axis, hu, rotation, image⟩
  · rintro target ⟨beta, hb, label, hl, axis, hu, rotation, image⟩
    let other : Presentation dim := ⟨beta, hb, label, hl, axis, hu, rotation⟩
    obtain ⟨point, hpoint⟩ := exists_source other
    refine ⟨point, (graph point target).mpr ⟨beta, hb, label, hl, axis, hu, rotation, hpoint.1, ?_, image⟩⟩
    simpa only [source_matrix] using hpoint.2

end Cartan.FoldedGraphDescent
