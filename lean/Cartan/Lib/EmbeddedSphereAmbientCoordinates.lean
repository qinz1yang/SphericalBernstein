import Cartan.Lib.BoundarylessFullRankImmersion
import Cartan.Defs

noncomputable section

open Set Filter Metric Manifold
open scoped ContDiff Manifold Topology

namespace Cartan.EmbeddedSphereAmbientCoordinates

variable {dim amb : ℕ} {Target : Type*} [NormedAddCommGroup Target] [NormedSpace ℝ Target]

theorem extend_field {order : ℕ} {position : Sphere dim → Vec amb}
    (embedding : IsSmoothEmbedding (𝓡 dim) 𝓘(ℝ, Vec amb) order position) {field : Sphere dim → Target}
    (regular : ContMDiff (𝓡 dim) 𝓘(ℝ, Target) order field) :
    ∃ extended : Vec amb → Target, ContDiff ℝ order extended ∧ HasCompactSupport extended ∧
      ∀ source, extended (position source) = field source := by
  classical
  let targets := fun point : Vec amb => {value : Target | ∀ source, position source = point → value = field source}
  have convex (point) : Convex ℝ (targets point) := by
    intro first firstMem second secondMem left right _ _ total foot member
    rw [firstMem foot member, secondMem foot member, ← add_smul, total, one_smul]
  obtain ⟨extension, agrees⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, Vec amb) convex (n := order) (by
    intro point
    by_cases inside : point ∈ range position
    · obtain ⟨foot, rfl⟩ := inside
      let charts := embedding.isImmersion.isImmersionAt foot
      have coordinates (source) (mem : source ∈ charts.domChart.source) :
          charts.codChart (position source) = charts.equiv (charts.domChart source, 0) := by
        have member : source ∈ (charts.domChart.extend (𝓡 dim)).source := by rwa [OpenPartialHomeomorph.extend_source]
        have localEq := charts.writtenInCharts ((charts.domChart.extend _).map_source member)
        simp only [Function.comp_apply, PartialEquiv.left_inv _ member] at localEq
        simpa only [Function.comp_apply, OpenPartialHomeomorph.extend_coe, modelWithCornersSelf_coe, id_eq] using localEq
      let coord := fun loc => (charts.equiv.symm (charts.codChart loc)).1
      let recover := charts.domChart.symm ∘ coord
      have reads (source) (member : source ∈ charts.domChart.source) : recover (position source) = source := by
        simp [recover, coord, coordinates source member, charts.domChart.left_inv member]
      have atFoot : coord (position foot) = charts.domChart foot := by
        simp [coord, coordinates foot charts.mem_domChart_source]
      have chartReg := contMDiffAt_of_mem_maximalAtlas charts.codChart_mem_maximalAtlas charts.mem_codChart_source
      have coordReg : ContDiffAt ℝ order coord (position foot) :=
        (charts.equiv.symm.contDiff.contDiffAt.comp _ (contMDiffAt_iff_contDiffAt.mp chartReg)).fst
      have backReg := contMDiffAt_symm_of_mem_maximalAtlas charts.domChart_mem_maximalAtlas
        (atFoot ▸ charts.domChart.map_source charts.mem_domChart_source : coord (position foot) ∈ charts.domChart.target)
      have localReg : ContDiffAt ℝ order (field ∘ recover) (position foot) := contMDiffAt_iff_contDiffAt.mp
        (regular.contMDiffAt.comp _ (backReg.comp (f := coord) _ coordReg.contMDiffAt))
      let outside := position '' charts.domChart.sourceᶜ
      have closed : IsClosed outside := (charts.domChart.open_source.isClosed_compl.isCompact.image
        embedding.isEmbedding.continuous).isClosed
      have avoids : position foot ∈ outsideᶜ := fun ⟨source, bad, equal⟩ =>
        bad (embedding.isEmbedding.injective equal ▸ charts.mem_domChart_source)
      refine ⟨{loc | ContDiffAt ℝ order (field ∘ recover) loc} ∩ outsideᶜ,
        inter_mem (localReg.eventually (by simp)) (closed.isOpen_compl.mem_nhds avoids), field ∘ recover,
        fun loc member => (show ContDiffAt ℝ order (field ∘ recover) loc from member.1).contMDiffAt.contMDiffWithinAt, ?_⟩
      rintro _ member source rfl
      exact congrArg field (reads source (by by_contra bad; exact member.2 ⟨source, bad, rfl⟩))
    · exact ⟨(range position)ᶜ, (isCompact_range embedding.isEmbedding.continuous).isClosed.isOpen_compl.mem_nhds inside,
        fun _ => 0, contMDiffOn_const, fun _ outside source atPoint => (outside ⟨source, atPoint⟩).elim⟩)
  obtain ⟨radius, covers⟩ := (isCompact_range embedding.isEmbedding.continuous).isBounded.subset_closedBall (0 : Vec amb)
  let bound := |radius| + 1
  have pos : 0 < bound := by dsimp [bound]; positivity
  let cutoff : ContDiffBump (0 : Vec amb) := ⟨bound, bound + 1, pos, by linarith⟩
  refine ⟨fun point => cutoff point • extension point, cutoff.contDiff.smul (contMDiff_iff_contDiff.mp extension.contMDiff),
    cutoff.hasCompactSupport.smul_right, fun source => ?_⟩
  have fits : position source ∈ closedBall 0 cutoff.rIn := closedBall_subset_closedBall
    (show radius ≤ bound by dsimp [bound]; linarith [le_abs_self radius]) (covers (mem_range_self source))
  change cutoff (position source) • extension (position source) = _
  rw [cutoff.one_of_mem_closedBall fits, one_smul]
  exact agrees (position source) source rfl

theorem coe_embedding_order {dimension : ℕ} (order : ℕ) (positive : (order : ℕ∞ω) ≠ 0) : IsSmoothEmbedding (𝓡 dimension) 𝓘(ℝ, Vec (dimension+1)) order
    (Subtype.val : Sphere dimension → Vec (dimension+1)) := by
  have : Fact (Module.finrank ℝ (Vec (dimension+1)) = dimension+1) := ⟨by simp⟩
  exact ⟨BoundarylessFullRankImmersion.isImmersion_of_injective_mfderiv positive contMDiff_coe_sphere
    (fun point => by convert! injective_mvfderiv_subtypeVal_sphere (n := dimension) point), Topology.IsEmbedding.subtypeVal⟩

theorem coe_embedding {dimension : ℕ} : IsSmoothEmbedding (𝓡 dimension) 𝓘(ℝ, Vec (dimension+1)) 1
    (Subtype.val : Sphere dimension → Vec (dimension+1)) := coe_embedding_order 1 one_ne_zero

theorem ambient_pair_two {position : Sphere dim → Sphere (dim + 1)}
    (embedding : IsSmoothEmbedding (𝓡 dim) (𝓡 (dim + 1)) 2 position) :
    ∃ (forward : Vec (dim+1) → Vec (dim+2)) (inverse : Vec (dim+2) → Vec (dim+1)),
      ContDiff ℝ 2 forward ∧ HasCompactSupport forward ∧ ContDiff ℝ 2 inverse ∧ HasCompactSupport inverse ∧
      ∀ source, forward source.val = (position source).val ∧ inverse (position source).val = source.val := by
  let raw := Subtype.val ∘ position
  have rawReg : ContMDiff (𝓡 dim) 𝓘(ℝ, Vec (dim+2)) 2 raw :=
    (coe_embedding_order (dimension := dim+1) 2 (by decide)).contMDiff.comp (embedding.contMDiff.of_le (by decide))
  have rawEmb : IsSmoothEmbedding (𝓡 dim) 𝓘(ℝ, Vec (dim+2)) 2 raw := by
    refine ⟨BoundarylessFullRankImmersion.isImmersion_of_injective_mfderiv (by decide) rawReg ?_,
      Topology.IsEmbedding.subtypeVal.comp embedding.isEmbedding⟩
    intro source
    rw [show raw = Subtype.val ∘ position from rfl, mfderiv_comp _ ((coe_embedding_order (dimension := dim+1) 2 (by decide)).contMDiff.mdifferentiableAt (by decide))
      (embedding.contMDiff.mdifferentiableAt (by decide))]
    exact ((coe_embedding_order (dimension := dim+1) 2 (by decide)).isImmersion.mfderiv_injective (by decide) _).comp
      (embedding.isImmersion.mfderiv_injective (by decide) source)
  obtain ⟨forward, fReg, fComp, fEq⟩ := extend_field (coe_embedding_order 2 (by decide)) rawReg
  obtain ⟨inverse, iReg, iComp, iEq⟩ := extend_field rawEmb (coe_embedding_order 2 (by decide)).contMDiff
  exact ⟨forward, inverse, fReg, fComp, iReg, iComp, fun source => ⟨fEq source, iEq source⟩⟩

theorem ambient_pair {position : Sphere dim → Sphere (dim + 1)}
    (embedding : IsSmoothEmbedding (𝓡 dim) (𝓡 (dim + 1)) 2 position) :
    ∃ (forward : Vec (dim+1) → Vec (dim+2)) (inverse : Vec (dim+2) → Vec (dim+1)),
      ContDiff ℝ 1 forward ∧ HasCompactSupport forward ∧ ContDiff ℝ 1 inverse ∧ HasCompactSupport inverse ∧
      ∀ source, forward source.val = (position source).val ∧ inverse (position source).val = source.val := by
  obtain ⟨forward, inverse, fReg, fComp, iReg, iComp, agrees⟩ := ambient_pair_two embedding
  exact ⟨forward, inverse, fReg.of_le (by decide), fComp, iReg.of_le (by decide), iComp, agrees⟩

end Cartan.EmbeddedSphereAmbientCoordinates
