import Cartan.Spec.folded_binding_base_scalar_chart
import Cartan.Lib.BindingChartAxialOrbit
import Cartan.Lib.BindingChartPoleProjection
import Cartan.Lib.BindingChartProjectedPatch

noncomputable section

open Set Filter Topology Metric
open scoped ContDiff Matrix.Norms.Frobenius

namespace Cartan.Proof

open Round BindingSolutionNormalSecants BindingChartAxialOrbit BindingChartPoleProjection
open EuclideanScalarGraphCoordinates

theorem folded_binding_base_scalar_chart : Cartan.Spec.folded_binding_base_scalar_chart := by
  intro dim large
  cases dim with
  | zero => omega
  | succ size =>
    intro surface normal signed contains
    let dim := size + 1
    let direction : Vec dim := axis (0 : Fin (size + 1))
    have unitDir : ‖direction‖ = 1 := by simp [direction, axis]
    have unitPole : ‖pole direction‖ = 1 := by
      rw [← representative_zero]
      exact representative_unit unitDir (by simp)
    let center : Sphere (dim + 5) := ⟨pole direction, mem_sphere_zero_iff_norm.mpr unitPole⟩
    have member : pole direction ∈ inSpace surface :=
      ⟨center, contains center (Subtype.ext (pole_fixed direction)), rfl⟩
    obtain ⟨patch, here⟩ := signed.closed.2.2 _ member
    obtain ⟨lift, atPole, localChart, capture⟩ := BindingChartProjectedPatch.projected_section here
      (project size) (project_pole_bijective signed here)
    have projectZero : project size (pole direction) = 0 := by
      rw [project_apply, pole_blocks]
      change (drop 0 (axis (0 : Fin (size + 1))), frame.symm 0) = 0
      rw [drop_vertical, map_zero]; rfl
    rw [projectZero] at atPole localChart
    let embed : Vec 5 → Vec size × Vec 5 := fun matrix => (0, matrix)
    let slice := lift ∘ embed
    let height := scalar dim ∘ slice
    have embedSmooth : ContDiff ℝ ∞ embed := contDiff_const.prodMk contDiff_id
    have embedLimit : Tendsto embed (𝓝 0) (𝓝 0) := embedSmooth.continuous.tendsto 0
    have sliceData : ∀ᶠ matrix in 𝓝 (0 : Vec 5), ContDiffAt ℝ ∞ height matrix ∧
        slice matrix ∈ inSpace surface ∧ project size (slice matrix) = embed matrix := by
      filter_upwards [embedLimit.eventually localChart] with matrix facts
      exact ⟨(scalar dim).contDiff.contDiffAt.comp matrix (facts.1.comp matrix embedSmooth.contDiffAt), facts.2⟩
    obtain ⟨matrixWidth, matrixPos, matrixLaw⟩ := Metric.mem_nhds_iff.mp sliceData
    have repLimit : Tendsto (representative direction) (𝓝 0) (𝓝 (pole direction)) := by
      simpa only [representative_zero] using (representative_continuous direction).tendsto 0
    obtain ⟨repWidth, repPos, repLaw⟩ := Metric.mem_nhds_iff.mp (repLimit.eventually capture)
    let width := min matrixWidth (min repWidth 1)
    have inMatrix : width ≤ matrixWidth := min_le_left _ _
    have inRep : width ≤ repWidth := (min_le_right _ _).trans (min_le_left _ _)
    have inUnit : width ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨width, lt_min matrixPos (lt_min repPos zero_lt_one), height, ?_, ?_, ?_⟩
    · change scalar dim (lift 0) = 0
      rw [atPole, scalar_blocks, pole_blocks]; rfl
    · intro matrix near
      exact (matrixLaw (ball_subset_ball inMatrix near)).1.contDiffWithinAt
    · intro point radius
      let tail := (coordinates dim point.val).snd
      let matrix := frame.symm tail.fst
      change ‖nonaxial dim point.val‖ < width at radius
      change point ∈ surface ↔ tail.snd = height matrix
      have smallTail : ‖tail‖ < width := by rwa [show ‖tail‖ = _ from tail_radius point.val]
      have matrixBound : ‖matrix‖ ≤ ‖tail‖ := by
        rw [show ‖matrix‖ = ‖tail.fst‖ from frame.symm.norm_map _]
        apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        rw [WithLp.prod_norm_sq_eq_of_L2 tail]
        linarith [sq_nonneg ‖tail.snd‖]
      have chartFacts := matrixLaw (show matrix ∈ ball 0 matrixWidth by
        rw [mem_ball_zero_iff]; exact matrixBound.trans_lt (smallTail.trans_le inMatrix))
      have pointUnit := mem_sphere_zero_iff_norm.mp point.property
      have repUnit := representative_unit unitDir (smallTail.le.trans inUnit)
      have blocks := representative_blocks direction tail
      have repTail : (coordinates dim (representative direction tail)).snd = tail := by rw [blocks]; rfl
      have orbit := same_tail_membership signed.invariantImage (first := point.val)
        (pointUnit.trans repUnit.symm) repTail.symm
      have pointMember : point.val ∈ inSpace surface ↔ point ∈ surface := by
        constructor
        · rintro ⟨other, hit, same⟩
          exact (Subtype.ext same : other = point) ▸ hit
        · exact fun hit => ⟨point, hit, rfl⟩
      constructor
      · intro hit
        have recovered := repLaw (show tail ∈ ball 0 repWidth by
          rw [mem_ball_zero_iff]; exact smallTail.trans_le inRep) (orbit.mp (pointMember.mpr hit))
        have projRep : project size (representative direction tail) = embed matrix := by
          rw [project_apply, blocks]
          change (drop 0 (Real.sqrt (1 - ‖tail‖ ^ 2) • axis (0 : Fin (size + 1))), matrix) = (0, matrix)
          rw [map_smul, drop_vertical, smul_zero]
        rw [projRep] at recovered
        change tail.snd = scalar dim (lift (embed matrix))
        rw [recovered, scalar_blocks, repTail]
      · intro heightEq
        have mid : frame.symm (coordinates dim (slice matrix)).snd.fst = matrix :=
          congrArg Prod.snd chartFacts.2.2
        have same : (coordinates dim (slice matrix)).snd = tail := by
          apply WithLp.ofLp_injective 2
          exact Prod.ext (frame.symm.injective mid) heightEq.symm
        exact pointMember.mp ((same_tail_membership signed.invariantImage
          ((RoundVar.norm_of_mem_inSpace chartFacts.2.1).trans pointUnit.symm) same).mp chartFacts.2.1)

end Cartan.Proof
