import Cartan.Lib.FoldedPrescribedCayleyChart
import Cartan.Lib.UnitCylinderCoordinateJets
import Cartan.Lib.FoldedInvariantTubeJetMetric

noncomputable section

open Filter Topology Matrix Function
open scoped ContDiff InnerProductSpace Matrix.Norms.Frobenius

namespace Cartan.FoldedCayleyOrbitPair

open CoreSlabOrbitCoordinates BindingCayleyColumns FoldedPrescribedCayleyChart FoldedTubeCayleyGapColumns

abbrev Rotation := FoldedBindingDisk.Rotation

def place (rot : Rotation) (vec : Vec 3) := rotate rot (insertMeridian vec)

theorem place_observe (rot : Rotation) (vec : Vec 3) :
    place rot vec = observe (rot.val * diagonalOf vec * rot.valᵀ, vec 2) := by
  ext index
  fin_cases index <;> rfl

theorem place_one (vec : Vec 3) : place 1 vec = insertMeridian vec := by
  have same := chart_center (fun _ _ => vec) 0 0 0
  rw [chart_observe] at same
  have zero : skewOf (center 0 0 0) = 0 := by ext row col; fin_cases row <;> fin_cases col <;> simp [skewOf,center]
  simp only [zero,cayley,add_zero,sub_zero,inv_one,one_mul,Matrix.transpose_one,mul_one] at same
  simpa [place_observe,center,parallelSlice] using same

theorem rotation_center (time label angle : ℝ) : rotationAt (center time label angle) = 1 := by
  apply Subtype.ext
  have zero : skewOf (center time label angle) = 0 := by
    ext row col; fin_cases row <;> fin_cases col <;> simp [skewOf,center]
  simp [rotationAt,cayley,zero]

theorem rotation_smooth (coord : Coords 6) : ContDiffAt ℝ 3 (fun pos => (rotationAt pos).val) coord := by
  have hs : ContDiff ℝ 3 skewOf := by
    let linear : Coords 6 →ₗ[ℝ] Mat :=
      { toFun := skewOf
        map_add' := by intros; ext row col; fin_cases row <;> fin_cases col <;> simp [skewOf,add_comm]
        map_smul' := by intros; ext row col; fin_cases row <;> fin_cases col <;> simp [skewOf] }
    exact linear.toContinuousLinearMap.contDiff
  have determinant : (1 - skewOf coord).det ≠ 0 := by
    have eqn : (1 - skewOf coord).det = 1 + (coord 3)^2 + (coord 4)^2 + (coord 5)^2 := by
      simp [det_fin_three,skewOf]; ring
    rw [eqn]; positivity
  let unit := (1 - skewOf coord).nonsingInvUnit (isUnit_iff_ne_zero.mpr determinant)
  change ContDiffAt ℝ 3 (fun pos => (1 + skewOf pos) * (1 - skewOf pos)⁻¹) coord
  apply (contDiffAt_const.add hs.contDiffAt).mul
  simp only [nonsing_inv_eq_ringInverse]
  exact (contDiffAt_ringInverse (𝕜 := ℝ) (n := 3) unit).comp (f := fun pos => 1 - skewOf pos) coord
    (contDiffAt_const.sub hs.contDiffAt)

theorem place_smooth {field : Coords 6 → Vec 3} {coord : Coords 6}
    (smooth : ContDiffAt ℝ 2 field coord) : ContDiffAt ℝ 2 (fun pos => place (rotationAt pos) (field pos)) coord := by
  let trans := (transposeLinearEquiv (Fin 3) (Fin 3) ℝ ℝ).toLinearMap.toContinuousLinearMap
  have diagonal : ContDiff ℝ 2 diagonalOf := by
    let linear : Vec 3 →ₗ[ℝ] Mat :=
      { toFun := diagonalOf
        map_add' := by intros; ext row col; fin_cases row <;> fin_cases col <;> simp [diagonalOf,frameMatrix] <;> ring
        map_smul' := by intros; ext row col; fin_cases row <;> fin_cases col <;> simp [diagonalOf,frameMatrix] <;> ring }
    exact linear.toContinuousLinearMap.contDiff
  have rot := (rotation_smooth coord).of_le (by decide : (2 : WithTop ℕ∞) ≤ 3)
  have mat := (rot.mul (diagonal.contDiffAt.comp coord smooth)).mul (trans.contDiff.contDiffAt.comp coord rot)
  simp_rw [place_observe]
  exact observe.contDiff.contDiffAt.comp coord (mat.prodMk ((contDiffAt_piLp 2).mp smooth 2))

theorem orbit_perp {rot : ℝ → Rotation} {value : ℝ} (smooth : DifferentiableAt ℝ (fun arg => (rot arg).val) value)
    (point normal : Vec 3) : ⟪deriv (fun arg => place (rot arg) point) value,place (rot value) normal⟫_ℝ = 0 := by
  let rel := fun arg => (rot value)⁻¹ * rot arg
  let matrix := fun arg => (rel arg).val
  have base : matrix value = 1 := congrArg Subtype.val (inv_mul_cancel (rot value))
  have regular : DifferentiableAt ℝ matrix value := (differentiableAt_const (c := ((rot value)⁻¹).val)).mul smooth
  let jet := deriv matrix value
  have hd : HasDerivAt matrix jet value := regular.hasDerivAt
  let trans := (transposeLinearEquiv (Fin 3) (Fin 3) ℝ ℝ).toLinearMap.toContinuousLinearMap
  have ht : HasDerivAt (fun arg => (matrix arg)ᵀ) jetᵀ value := trans.hasFDerivAt.comp_hasDerivAt value hd
  have orth (arg : ℝ) : matrix arg * (matrix arg)ᵀ = 1 :=
    (mem_orthogonalGroup_iff _ _).mp (mem_specialOrthogonalGroup_iff.mp (rel arg).property).1
  have skew := (hd.mul ht).unique ((hasDerivAt_const value (1 : Mat)).congr_of_eventuallyEq (Eventually.of_forall orth))
  simp only [base,mul_one,transpose_one,one_mul] at skew
  have diag := Polar.section_frame_diagonal !₂[point 0,point 1,0,point 2]
  change diagonalOf point = diagonal _ at diag
  let vel : Mat := jet * diagonalOf point + diagonalOf point * jetᵀ
  have zero (index : Fin 3) : vel index index = 0 := by
    have entry := congrArg (fun arr : Mat => arr index index) skew
    change jet index index + jet index index = 0 at entry
    simp only [vel,diag,mul_diagonal,diagonal_mul,Matrix.add_apply,transpose_apply]
    linear_combination (Polar.eigenvalues !₂[point 0,point 1,0,point 2] index) * entry
  have dm := ((hd.mul_const (diagonalOf point)).mul ht)
  simp only [base,transpose_one,mul_one,one_mul] at dm
  have dv : HasDerivAt (fun arg => place (rel arg) point) (observe (vel,0)) value := by
    simp_rw [place_observe]
    exact observe.hasFDerivAt.comp_hasDerivAt value (dm.prodMk (hasDerivAt_const value (point 2)))
  let liftRot := (rotate (rot value)).toContinuousLinearEquiv.toContinuousLinearMap
  have same (arg : ℝ) : liftRot (place (rel arg) point) = place (rot arg) point := by
    change rotate _ (rotate _ _) = _
    rw [rotate_product]; simp [rel,place]
  have total := liftRot.hasFDerivAt.comp_hasDerivAt value dv
  change HasDerivAt (fun arg => liftRot (place (rel arg) point)) _ value at total
  simp_rw [same] at total
  rw [total.deriv]
  change ⟪rotate _ _, rotate _ _⟫_ℝ = 0
  rw [LinearIsometryEquiv.inner_map_map]
  simp [observe,insertMeridian,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_succ,zero]

def lifted (field : FoldedInvariantTubeJetMetric.Triple → Vec 3) (coord : Coords 6) :=
  place (rotationAt coord) (field (FoldedInvariantTubeJetMetric.read coord))

open FoldedInvariantTubeJetMetric

theorem read_active (coord : Coords 6) (idx : Fin 3) (value : ℝ) :
    read (update coord (idx.castAdd 3) value) = update (read coord) idx value := by
  funext col; fin_cases idx <;> fin_cases col <;> rfl

theorem read_orbit (coord : Coords 6) (idx : Fin 3) (value : ℝ) : read (update coord (idx.natAdd 3) value) = read coord := by
  funext col; fin_cases idx <;> fin_cases col <;> rfl

theorem rotation_active (coord : Coords 6) (idx : Fin 3) (value : ℝ) :
    rotationAt (update coord (idx.castAdd 3) value) = rotationAt coord := by fin_cases idx <;> rfl

theorem lifted_active {field : Triple → Vec 3} (coord : Coords 6) (diff : DifferentiableAt ℝ field (read coord)) (idx : Fin 3) :
    coordinateDeriv (lifted field) coord (idx.castAdd 3) = place (rotationAt coord) (coordinateDeriv field (read coord) idx) := by
  let linear := (rotate (rotationAt coord)).toContinuousLinearEquiv.toContinuousLinearMap.comp insertMeridian
  have line := diff.hasFDerivAt.comp_hasDerivAt_of_eq ((read coord) idx) (hasDerivAt_update (read coord) idx _) (by simp)
  change deriv (fun arg => lifted field (update coord (idx.castAdd 3) arg)) ((read coord) idx) = _
  simp only [lifted,read_active,rotation_active]
  exact (linear.hasFDerivAt.comp_hasDerivAt _ line).deriv.trans (congrArg linear line.deriv.symm)

theorem lifted_perp (field : Triple → Vec 3) (coord : Coords 6) (idx : Fin 3) (normal : Vec 3) :
    ⟪coordinateDeriv (lifted field) coord (idx.natAdd 3), place (rotationAt coord) normal⟫_ℝ = 0 := by
  let slot := idx.natAdd 3
  let rot := fun arg => rotationAt (update coord slot arg)
  have atBase : rot (coord slot) = rotationAt coord := by simp [rot]
  have smooth : DifferentiableAt ℝ (fun arg => (rot arg).val) (coord slot) := by
    apply DifferentiableAt.comp (g := fun value => (rotationAt value).val) (f := update coord slot)
    · exact (rotation_smooth _).differentiableAt (by decide)
    · exact (hasDerivAt_update coord slot _).differentiableAt
  simpa only [coordinateDeriv,lifted,read_orbit,atBase] using orbit_perp smooth (field (read coord)) normal

theorem lifted_orbit (field : Triple → Vec 3) (pos : Triple) (idx : Fin 3) :
    coordinateDeriv (lifted field) (full pos) (idx.natAdd 3) = orbitColumns (field pos) idx := by
  let vec := field pos
  let orig := center 0 0 0
  have eqn := orbit_velocity_eq (fun _ _ => vec) 0 0 0 idx
  have rotEq (value : ℝ) : rotationAt (update (full pos) (idx.natAdd 3) value) = rotationAt (update orig (idx.natAdd 3) value) := by
    fin_cases idx <;> rfl
  have atZero : full pos (idx.natAdd 3) = orig (idx.natAdd 3) := by fin_cases idx <;> rfl
  change deriv _ _ = orbitColumns vec idx
  simp only [coordinateDeriv,chart_rotated] at eqn
  have hfield (value : ℝ) : parallelSlice (fun _ _ => vec) ((update orig (idx.natAdd 3) value) 0)
      ((update orig (idx.natAdd 3) value) 1) ((update orig (idx.natAdd 3) value) 2) = vec := by
    fin_cases idx <;> simp [parallelSlice,orig,center,update,Fin.natAdd]
  simp only [orig] at hfield
  simp_rw [hfield] at eqn
  simp only [parallelSlice,Real.cos_zero,Real.sin_zero,one_smul,zero_smul,add_zero] at eqn
  simpa only [lifted,read_orbit,read_full,rotEq,atZero,place] using eqn

theorem inner_place (rot : Rotation) (left right : Vec 3) : ⟪place rot left,place rot right⟫_ℝ = ⟪left,right⟫_ℝ := by
  rw [place,place,LinearIsometryEquiv.inner_map_map,inner_insert]

def factor (idx : Fin 3) : ℝ := ![4,-2,-2] idx

theorem inner_orbit (left right : Vec 3) (row col : Fin 3) : ⟪orbitColumns left row,orbitColumns right col⟫_ℝ =
    if row = col then factor row ^ 2 * (sliceGap left row * sliceGap right row) else 0 := by
  fin_cases row <;> fin_cases col <;>
    simp [orbitColumns,factor,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_succ] <;> ring

theorem orbit_insert (point normal : Vec 3) (index : Fin 3) : ⟪orbitColumns point index,insertMeridian normal⟫_ℝ = 0 := by
  fin_cases index <;> simp [orbitColumns,insertMeridian,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_succ]

end Cartan.FoldedCayleyOrbitPair
