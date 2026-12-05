import Cartan.Lib.BindingSolutionNormalSecants
import Cartan.Lib.ConnectedPatchNormalSigns
import Cartan.Lib.EquatorMeridianNormalCalculus
import Cartan.Lib.FoldedGateNormalChart

noncomputable section

open Set Matrix
open scoped ContDiff InnerProductSpace Matrix.Norms.Frobenius

namespace Cartan.FoldedGateBindingSymmetries

open Round Folded SharpContinuation FoldedGateNormalChart BindingSolutionNormalSecants
open EquatorMeridianNormalCalculus (actionEquiv)

private theorem pole_data {dim : ℕ} {vector : Vec dim} (unit : ‖vector‖ = 1) :
    ‖pole vector‖ = 1 ∧ reflection dim (pole vector) = pole vector := by
  constructor
  · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← (coordinates dim).norm_map, pole_blocks, WithLp.prod_norm_sq_eq_of_L2]
    change ‖vector‖ ^ 2 + ‖(0 : WithLp 2 (traceFree × ℝ))‖ ^ 2 = 1 ^ 2
    simp [unit]
  · apply (coordinates dim).injective
    rw [Polar.coordinates_reflection, pole_blocks]; simp

private theorem pole_continuous (dim : ℕ) : Continuous (pole (dim := dim)) := by
  have expression (vector : Vec dim) : pole vector = (coordinates dim).symm (WithLp.toLp 2 (vector,0)) :=
    (coordinates dim).eq_symm_apply.mpr (pole_blocks vector)
  rw [show pole (dim := dim) = (fun vector => (coordinates dim).symm (WithLp.toLp 2 (vector,0))) from funext expression]
  exact (coordinates dim).symm.continuous.comp ((WithLp.prod_continuous_toLp 2 _ _).comp (continuous_id.prodMk continuous_const))

private theorem move_pole {dim : ℕ} (rotation : specialOrthogonalGroup (Fin 3) ℝ)
    (orthogonal : orthogonalGroup (Fin dim) ℝ) (vector : Vec dim) :
    act rotation orthogonal (pole vector) = pole (WithLp.toLp 2 (orthogonal.val.mulVec vector.ofLp)) := by
  rw [pole, FoldedOrbitSymmetries.act_meridian]
  exact pole_rotate _ _

private theorem scalar_normal {dim : ℕ} {surface : Set (Sphere (dim+5))} {normal : Vec (dim+6) → Vec (dim+6)}
    (regular : Regular (dim+4) (inSpace surface)) (symmetry : invariant surface)
    (unit : UnitNormal (dim+4) (inSpace surface) normal) {vector : Vec dim} (member : pole vector ∈ inSpace surface)
    (reversed : normal (pole vector) = -reflection dim (normal (pole vector))) :
    ∀ rotation orthogonal, act rotation orthogonal (normal (pole vector)) = normal (pole vector) := by
  let value := normal (pole vector)
  have front : (coordinates dim value).fst = 0 := by
    have eqn := congrArg (fun other => (coordinates dim other).fst) reversed
    rw [map_neg, Polar.coordinates_reflection] at eqn
    change (coordinates dim value).fst = -(coordinates dim value).fst at eqn
    ext index
    have same := congrArg (fun vec : Vec dim => vec index) eqn
    change (coordinates dim value).fst index = -(coordinates dim value).fst index at same
    change (coordinates dim value).fst index = 0
    linarith
  have middle : (coordinates dim value).snd.fst = 0 := by
    apply Proof.NormalEquator.matrix_eq_zero
    intro rotation
    have sign := ConnectedPatchNormalSigns.transport_options regular unit (actionEquiv rotation 1) (symmetry rotation 1) member
    change normal (act rotation 1 (pole vector)) = act rotation 1 value ∨
      normal (act rotation 1 (pole vector)) = -act rotation 1 value at sign
    rw [pole_rotate] at sign
    have options : act rotation 1 value = value ∨ act rotation 1 value = -value :=
      sign.imp Eq.symm (fun neg => by simpa only [neg_neg] using (congrArg Neg.neg neg).symm)
    let block := fun other : Vec (dim+6) => (coordinates dim other).snd.fst.val
    have blocks := options.imp (congrArg block) (congrArg block)
    simp only [block, Polar.coordinates_act, map_neg] at blocks
    exact blocks
  intro rotation orthogonal
  change act rotation orthogonal value = value
  apply (coordinates dim).injective
  rw [Polar.coordinates_act]
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · change WithLp.toLp 2 (orthogonal.val.mulVec (coordinates dim value).fst.ofLp) = (coordinates dim value).fst
    simp [front]
  · apply WithLp.ofLp_injective 2
    apply Prod.ext
    · change conjugate rotation (coordinates dim value).snd.fst = (coordinates dim value).snd.fst
      rw [middle]
      apply Subtype.ext
      change rotation.val * (0 : Mat) * rotation.valᵀ = 0
      simp
    · rfl

theorem signed_surface {size : ℕ} (large : 8 ≤ size+1) {moving : MovingData} {rows : BandRows}
    {force time map height} (solution : Solution (size+1) (roundSection moving rows) force time map height)
    {normal : Vec (size+1+6) → Vec (size+1+6)} (cont : ContinuousOn normal (inSpace (range map)))
    (unit : UnitNormal (size+1+4) (inSpace (range map)) normal) : SignedHypersurface (size+1) (range map) normal := by
  let dim := size+1
  have positive : 0 < parameter dim := div_pos (by norm_num) (sub_pos.mpr (by exact_mod_cast (show 1 < dim by omega)))
  let : SimplyConnectedSpace (Sphere (dim+4)) := RoundTopology.simplyConnectedSpace_sphere_of_two_le (by omega)
  have closed := RoundVar.closedSurface_of_embedding _ _ map solution.embedding
  have connected := isConnected_range solution.embedding.isEmbedding.continuous
  have invariantImage := FoldedEndpointOrbitClosure.solution_invariant solution
  have preserved : sigma '' range map = range map := by
    rw [solution.image]
    exact FoldedEndpointOrbitClosure.reflection_closure dim _ (FoldedEndpointSignedGraph.graph_reflect moving rows _ solution.odd)
  have contains (point : Sphere (dim+5)) (fixed : sigma point = point) : point ∈ range map := by
    rw [solution.image]
    exact FoldedEndpointBindingLimit.fixed_in_graph moving rows positive solution.odd point fixed
  have reversed : ∀ point ∈ inSpace (range map), normal (reflection dim point) = -reflection dim (normal point) := by
    rintro _ ⟨point,hit,rfl⟩
    change normal (sigma point).val = -reflection dim (normal point.val)
    rw [Polar.reflection_eq_reflectVector]
    exact RoundReflectionNormalSign.normal_reverses closed connected
      preserved cont unit contains (FoldedReflectionBinding.exists_fixed dim (by omega)) point hit
  refine ⟨closed,connected,invariantImage,preserved,unit,?_,reversed⟩
  let axes := Metric.sphere (0 : Vec dim) 1
  let origin := axis (0 : Fin (size+1))
  have originUnit : ‖origin‖ = 1 := by simp [origin,axis]
  have originMem : origin ∈ axes := mem_sphere_zero_iff_norm.mpr originUnit
  have member {vector : Vec dim} (hit : vector ∈ axes) : pole vector ∈ inSpace (range map) := by
    obtain ⟨hasNorm, fixed⟩ := pole_data (mem_sphere_zero_iff_norm.mp hit)
    let point : Sphere (dim+5) := ⟨_,mem_sphere_zero_iff_norm.mpr hasNorm⟩
    exact ⟨point,contains point (Subtype.ext fixed),rfl⟩
  let anchor := pole origin
  have anchorMem := member originMem
  have anchorReversed := reversed _ anchorMem
  rw [(pole_data originUnit).2] at anchorReversed
  have fixedNormal := scalar_normal closed.2.2 invariantImage unit anchorMem anchorReversed
  have unitNormal : ‖normal anchor‖ = 1 := (RoundVar.unitNormal_at closed.2.2 unit anchorMem).1
  have axesConnected : IsPreconnected axes := by
    apply isPreconnected_sphere
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (show 1 < dim by omega)
  have options (vector : Vec dim) (hit : vector ∈ axes) : normal (pole vector) = normal anchor ∨ normal (pole vector) = -normal anchor := by
    obtain ⟨motion, effect⟩ := Polar.exists_axial_orthogonal origin vector (originUnit.trans (mem_sphere_zero_iff_norm.mp hit).symm)
    have sign := ConnectedPatchNormalSigns.transport_options closed.2.2 unit (actionEquiv 1 motion) (invariantImage 1 motion) anchorMem
    change normal (act 1 motion (pole origin)) = act 1 motion (normal anchor) ∨
      normal (act 1 motion (pole origin)) = -act 1 motion (normal anchor) at sign
    rw [move_pole, effect, fixedNormal] at sign
    exact sign
  have same : EqOn (normal ∘ pole) (fun _ => normal anchor) axes := by
    rcases ConnectedPatchNormalSigns.constant_choice axesConnected (cont.comp (pole_continuous dim).continuousOn (fun _ hit => member hit))
      continuousOn_const (fun _ _ => unitNormal) options with same | opposite
    · exact same
    · have eqn : normal anchor = -normal anchor := opposite originMem
      have vanish := congrArg norm (sub_eq_zero.mpr eqn)
      rw [sub_neg_eq_add, ← two_smul ℝ, norm_smul, unitNormal, norm_zero] at vanish
      norm_num at vanish
  intro rotation orthogonal
  apply ConnectedPatchNormalSigns.transport_of_anchor connected closed.2.2 cont unit (actionEquiv rotation orthogonal)
    (invariantImage rotation orthogonal) anchorMem
  change normal (act rotation orthogonal (pole origin)) = act rotation orthogonal (normal (pole origin))
  rw [move_pole, fixedNormal]
  exact same (mem_sphere_zero_iff_norm.mpr ((Polar.norm_axial_orthogonal orthogonal origin).trans originUnit))

end Cartan.FoldedGateBindingSymmetries
