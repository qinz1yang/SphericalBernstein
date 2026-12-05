import Cartan.Lib.EulerSupportQuadratic

noncomputable section

open Set Filter Topology

namespace Cartan.SignedEulerContact

open EulerSupportQuadratic

variable {Space Index : Type*} [NormedAddCommGroup Space] [NormedSpace ℝ Space]
variable [Fintype Index] [DecidableEq Index]

abbrev State (Space Index : Type*) := Space × ℝ × (Index → ℝ)

def jet (axes : Index → Space) (field : Space → ℝ) (site : Space) : State Space Index :=
  (site, field site, fun index => fderiv ℝ field site (axes index))

def vertical (index : Index) : State Space Index := (0, 0, Pi.single index 1)

def euler (axes : Index → Space) (density : State Space Index → ℝ) (field : Space → ℝ) (site : Space) : ℝ :=
  (∑ index, fderiv ℝ (fun arg => fderiv ℝ density (jet axes field arg) (vertical index)) site (axes index)) -
    fderiv ℝ density (jet axes field site) (0, 1, 0)

def jetDerivative (axes : Index → Space) (field : Space → ℝ) (site : Space) : Space →L[ℝ] State Space Index :=
  (ContinuousLinearMap.id ℝ Space).prod ((fderiv ℝ field site).prod (ContinuousLinearMap.pi fun index =>
    (ContinuousLinearMap.apply ℝ ℝ (axes index)).comp (hess field site)))

omit [DecidableEq Index] in
theorem jet_hasFDerivAt (axes : Index → Space) {field : Space → ℝ} {site : Space}
    (smooth : ContDiffAt ℝ 2 field site) : HasFDerivAt (jet axes field) (jetDerivative axes field site) site := by
  apply (hasFDerivAt_id site).prodMk
  apply (smooth.differentiableAt (by decide)).hasFDerivAt.prodMk
  apply hasFDerivAt_pi.mpr
  intro index
  exact (ContinuousLinearMap.apply ℝ ℝ (axes index)).hasFDerivAt.comp site
    ((smooth.fderiv_right_succ (n := 1)).differentiableAt one_ne_zero).hasFDerivAt

theorem vertical_sum (slope : Index → ℝ) : (∑ index, slope index • (vertical index : State Space Index)) =
    (0, 0, slope) := by
  let embed : (Index → ℝ) →L[ℝ] State Space Index :=
    (ContinuousLinearMap.inr ℝ Space _).comp (ContinuousLinearMap.inr ℝ ℝ _)
  change (∑ index, slope index • embed (Pi.single index 1)) = embed slope
  simp_rw [← map_smul, ← map_sum]
  congr 1
  funext index
  simp [Finset.sum_apply, Pi.single_apply, mul_ite]

theorem signed_order (axes : Index → Space) {density : State Space Index → ℝ} {upper trial : Space → ℝ}
    {site : Space} {amp : ℝ} (nonzero : amp ≠ 0) (touch : upper site = trial site)
    (maximum : IsLocalMax (fun arg => amp * (upper arg - trial arg)) site)
    (upperSmooth : ContDiffAt ℝ 2 upper site) (trialSmooth : ContDiffAt ℝ 2 trial site)
    (lagSmooth : ContDiffAt ℝ 2 density (jet axes trial site))
    (elliptic : ∀ slope : Index → ℝ, 0 ≤ hess density (jet axes trial site) (0,0,slope) (0,0,slope)) :
    amp * (euler axes density upper site - euler axes density trial site) ≤ 0 := by
  let common := jet axes trial site
  let second := hess density common
  have slopes := signed_first nonzero maximum (upperSmooth.differentiableAt (by decide))
    (trialSmooth.differentiableAt (by decide))
  have sameJet : jet axes upper site = common := by simp only [common, jet, touch, slopes]
  let coefficient : Matrix Index Index ℝ := fun row col => second (vertical col) (vertical row)
  have positive : coefficient.PosSemidef := by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    · apply Matrix.IsHermitian.ext
      intro row col
      exact (lagSmooth.isSymmSndFDerivAt (by simp)).eq _ _
    · intro vector
      have pos := elliptic vector
      rw [← vertical_sum (Space := Space) vector] at pos
      simpa only [coefficient, second, common, dotProduct, Matrix.mulVec, star_trivial, map_sum, map_smul,
        sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm, mul_comm, mul_assoc] using pos
  let flux := fun (field : Space → ℝ) (index : Index) arg => fderiv ℝ density (jet axes field arg) (vertical index)
  have rate {field : Space → ℝ} (smooth : ContDiffAt ℝ 2 field site) (eqn : jet axes field site = common)
      (index : Index) : fderiv ℝ (flux field index) site (axes index) =
        second (jetDerivative axes field site (axes index)) (vertical index) := by
    have hs : ContDiffAt ℝ 2 density (jet axes field site) := eqn ▸ lagSmooth
    have dflux := (ContinuousLinearMap.apply ℝ ℝ (vertical index : State Space Index)).hasFDerivAt.comp site
      (((hs.fderiv_right_succ (n := 1)).differentiableAt one_ne_zero).hasFDerivAt.comp site (jet_hasFDerivAt axes smooth))
    change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ (vertical index : State Space Index)) ∘
      ((fderiv ℝ density) ∘ jet axes field)) site (axes index) = _
    rw [dflux.fderiv]
    change hess density (jet axes field site) _ _ = _
    rw [eqn]
    rfl
  let form := hess upper site - hess trial site
  have expand (row : Index) : fderiv ℝ (flux upper row) site (axes row) - fderiv ℝ (flux trial row) site (axes row) =
      ∑ col, coefficient row col * form (axes row) (axes col) := by
    rw [rate upperSmooth sameJet, rate trialSmooth rfl]
    have vector : jetDerivative axes upper site (axes row) - jetDerivative axes trial site (axes row) =
        (0, 0, fun col => form (axes row) (axes col)) := by
      ext <;> simp [jetDerivative, slopes, form]
    calc
      _ = second (jetDerivative axes upper site (axes row) - jetDerivative axes trial site (axes row))
          (vertical row) := by simp
      _ = _ := by rw [vector, ← vertical_sum]; simp [coefficient, map_sum, sum_apply, mul_comm]
  have bound := contraction_nonpos (base := axes) coefficient positive (amp • form) (fun velocity =>
    signed_second maximum upperSmooth trialSmooth velocity)
  change amp * (((∑ index, fderiv ℝ (flux upper index) site (axes index)) - _) -
    ((∑ index, fderiv ℝ (flux trial index) site (axes index)) - _)) ≤ 0
  rw [sameJet]
  simp only [common, sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib, expand, Finset.mul_sum]
  simpa only [smul_apply, smul_eq_mul, mul_left_comm] using bound

end Cartan.SignedEulerContact
