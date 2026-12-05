import Cartan.Lib.FoldedCoreSlabModel
import Cartan.Lib.FoldedBindingMatrix
import Cartan.Lib.FoldedEndpointRotationArcs
import Cartan.Lib.BindingCayleyColumns
import Cartan.Lib.FoldedEndpointSignedGraph
import Cartan.Lib.PolarSectionCoordinateBlocks

noncomputable section

open Filter Topology Matrix
open scoped InnerProductSpace Matrix.Norms.Frobenius

namespace Cartan.CoreSlabOrbitCoordinates

open FoldedBindingMatrix FoldedCoreSlab BindingCayleyColumns

abbrev append (vec : Vec 5) (last : ℝ) : Vec 6 := WithLp.toLp 2 (Fin.snoc vec.ofLp last)

def front (vec : Vec 6) : Vec 5 := WithLp.toLp 2 fun index => vec index.castSucc

theorem append_sq (vec : Vec 5) (last : ℝ) : ‖append vec last‖ ^ 2 = ‖vec‖ ^ 2 + last ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc, append] <;> rfl

theorem front_append (vec : Vec 5) (last : ℝ) : front (append vec last) = vec := by
  ext index
  simp [front]

theorem append_front (vec : Vec 6) : append (front vec) (vec 5) = vec := by
  ext index
  fin_cases index <;> rfl

def rotateLinear (rot : Rotation) : Vec 6 →ₗ[ℝ] Vec 6 where
  toFun vec := append (action rot (front vec)) (vec 5)
  map_add' first second := by
    change append (action rot (front first + front second)) _ = _
    rw [map_add]; ext index; refine Fin.lastCases ?_ (fun slot => ?_) index <;> simp [append] <;> rfl
  map_smul' scalar vec := by
    change append (action rot (scalar • front vec)) _ = _
    rw [map_smul]; ext index; refine Fin.lastCases ?_ (fun slot => ?_) index <;> simp [append] <;> rfl

def rotate (rot : Rotation) : Vec 6 ≃ₗᵢ[ℝ] Vec 6 :=
  (LinearIsometry.mk (rotateLinear rot) (fun vec => by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖append (action rot (front vec)) (vec 5)‖ ^ 2 = _
    rw [append_sq, (action rot).norm_map, ← append_sq, append_front])).toLinearIsometryEquiv rfl

theorem rotate_insert (rot : Rotation) (vec : Vec 3) :
    rotate rot (insertMeridian vec) = append (FoldedBindingDisk.rotatedMatrix rot (vec 0) (vec 1)) (vec 2) := rfl

theorem action_product (first second : Rotation) (vec : Vec 5) :
    action first (action second vec) = action (first * second) vec := by
  change frame.symm (conjugate first (frame (frame.symm (conjugate second (frame vec))))) = _
  rw [frame.apply_symm_apply]
  apply congrArg frame.symm
  apply Subtype.ext
  change first.val * (second.val * (frame vec).val * second.valᵀ) * first.valᵀ =
    (first.val * second.val) * (frame vec).val * (first.val * second.val)ᵀ
  rw [transpose_mul]; noncomm_ring

theorem rotate_product (first second : Rotation) (vec : Vec 6) :
    rotate first (rotate second vec) = rotate (first * second) vec := by
  change append (action first (front (append (action second (front vec)) (vec 5)))) _ = _
  rw [front_append,action_product]; rfl

def sign (reverse : Bool) : ℝ := if reverse then -1 else 1

def reflect (reverse : Bool) : Vec 3 ≃ₗᵢ[ℝ] Vec 3 :=
  if reverse then (LinearIsometry.mk FoldedOrbitGapReflection.mirror.toLinearMap
    FoldedOrbitGapReflection.mirror_norm).toLinearIsometryEquiv rfl else LinearIsometryEquiv.refl ℝ _

def lift (rot : Rotation) (reverse : Bool) : Vec 3 →L[ℝ] Vec 6 :=
  (rotate rot).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (insertMeridian.comp (reflect reverse).toContinuousLinearEquiv.toContinuousLinearMap)

theorem lift_inner (rot : Rotation) (reverse : Bool) (left right : Vec 3) :
    ⟪lift rot reverse left, lift rot reverse right⟫_ℝ = ⟪left,right⟫_ℝ := by
  change ⟪rotate rot (insertMeridian (reflect reverse left)),rotate rot (insertMeridian (reflect reverse right))⟫_ℝ = _
  rw [LinearIsometryEquiv.inner_map_map,inner_insert,LinearIsometryEquiv.inner_map_map]

def sample (points : Field (Vec 3)) (param : ℝ) (rot : Rotation) (reverse : Bool)
    (time label angle : ℝ) : AngularCylinder.Point 6 :=
  (timeAt param time,lift rot reverse (parallelSlice points time label angle))

theorem sample_eq (data : MovingData) (rows : Folded.BandRows) (param : ℝ) (rot : Rotation)
    (reverse : Bool) (time label angle : ℝ) :
    sample (Folded.sectionSlice (Folded.roundSection data rows)) param rot reverse time label angle =
      ray param (Folded.roundSection data rows) time (sign reverse * label) (sign reverse * angle) rot := by
  cases reverse
  · simp only [sign,Bool.false_eq_true,ite_false,one_mul]; rfl
  · simp only [sign,ite_true,neg_one_mul]
    unfold sample ray
    rw [FoldedEndpointSignedGraph.parallel_reflect]
    rfl

def off (pole : Fin 3) : Vec 6 := EuclideanSpace.single (pole.natAdd 2).castSucc 1

theorem of_orthogonal_off (vec : Vec 6) (orth : ∀ pole, ⟪vec,off pole⟫_ℝ = 0) :
    ∃ meridian : Vec 3, vec = insertMeridian meridian := by
  have zero (pole : Fin 3) : vec (pole.natAdd 2).castSucc = 0 := by
    simpa [off,EuclideanSpace.inner_single_right] using orth pole
  refine ⟨!₂[vec 0,vec 1,vec 5],?_⟩
  ext index
  fin_cases index <;> first | rfl | exact zero 0 | exact zero 1 | exact zero 2

private abbrev diagSample (vec : Vec 3) : Vec 4 := !₂[vec 0,vec 1,0,vec 2]

theorem orbit_arc (vec : Vec 3) (pole : Fin 3) (nonzero : sliceGap vec pole ≠ 0) :
    ∃ coeff : ℝ, coeff ≠ 0 ∧
      HasDerivAt (fun step => rotate (FoldedEndpointRotationArcs.rotation pole step) (insertMeridian vec))
        (coeff • off pole) 0 ∧
      rotate (FoldedEndpointRotationArcs.rotation pole 0) (insertMeridian vec) = insertMeridian vec := by
  let values := Polar.eigenvalues (diagSample vec)
  let delta := FoldedEndpointRotationArcs.difference pole values
  have delta_ne : delta ≠ 0 := by
    have ratio := FoldedEndpointRotationArcs.gap_ratio pole (diagSample vec) (diagSample vec)
    change delta / delta = sliceGap vec pole / sliceGap vec pole at ratio
    intro hz
    simp [hz,nonzero] at ratio
  have jet := FoldedEndpointRotationArcs.rotation_jet pole values
  let curve := fun step => (FoldedEndpointRotationArcs.rotation pole step).val * Matrix.diagonal values *
    (FoldedEndpointRotationArcs.rotation pole step).valᵀ
  have observed := observe.hasFDerivAt.comp_hasDerivAt 0 (jet.velocity.prodMk (hasDerivAt_const 0 (vec 2)))
  have same (step : ℝ) : rotate (FoldedEndpointRotationArcs.rotation pole step) (insertMeridian vec) =
      observe (curve step,vec 2) := by
    have diag := Polar.section_frame_diagonal (diagSample vec)
    change frameMatrix !₂[vec 0,vec 1,0,0,0] = Matrix.diagonal values at diag
    dsimp only [curve]
    rw [← diag]
    ext index; fin_cases index <;> rfl
  refine ⟨delta * √2,mul_ne_zero delta_ne (by positivity), ?_,?_⟩
  · rw [funext same]
    change HasDerivAt (fun step => observe (curve step,vec 2))
      (observe (delta • FoldedEndpointRotationArcs.offAxis pole,0)) 0 at observed
    convert observed using 1 <;> try rfl
    ext index; fin_cases pole <;> fin_cases index <;>
      simp [observe,FoldedEndpointRotationArcs.offAxis,off,Fin.natAdd,PiLp.single_apply] <;> ring
  · rw [same,show curve 0 = Matrix.diagonal values from jet.at_zero,
      ← Polar.section_frame_diagonal (diagSample vec)]
    change observe (diagonalOf vec,vec 2) = insertMeridian vec
    ext index; fin_cases index <;> norm_num [observe,diagonalOf,frameMatrix,insertMeridian] <;> ring_nf <;> norm_num <;> ring

end Cartan.CoreSlabOrbitCoordinates
