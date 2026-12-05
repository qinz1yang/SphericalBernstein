import Cartan.Lib.PhysicalChamberAreaDerivative

noncomputable section

open Set Filter
open scoped Topology InnerProductSpace ContDiff

namespace Cartan.PhysicalChamberRayFirstVariation

open MeridianAreaBivector PhysicalDistanceHomotopy PhysicalChamberAreaDerivative PhysicalChamberForms
open PhysicalChamberAreaDerivative renaming timeRate → fieldTimeRate

def raySpeed (dim : ℕ) (center : PhysicalCenter) (height test : Height dim) : Field (Vec 4) := fun beta label =>
  sectionHeight dim center test beta label • Round.normalDirection (physicalPoint center beta label)
    (compactNormal (physicalPoint center) beta label) (sectionHeight dim center height beta label)

theorem raySpeed_deriv (dim : ℕ) (center : PhysicalCenter) (height test : Height dim) (beta label : ℝ) :
    HasDerivAt (fun step : ℝ => displacedSection dim center (height + step • test) beta label)
      (raySpeed dim center height test beta label) 0 := by
  let base := physicalPoint center beta label
  let normal := compactNormal (physicalPoint center) beta label
  let amount := sectionHeight dim center height beta label
  let probe := sectionHeight dim center test beta label
  have angle : HasDerivAt (fun step : ℝ => amount + step * probe) probe 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const probe).const_add amount
  change HasDerivAt (fun step : ℝ => Real.cos (amount + step * probe) • base +
      Real.sin (amount + step * probe) • normal) (probe • (-Real.sin amount • base + Real.cos amount • normal)) 0
  convert (angle.cos.smul_const base).add (angle.sin.smul_const normal) using 1
  simp only [zero_mul, add_zero, smul_add, smul_smul]
  simp [neg_mul, mul_neg, mul_comm]

theorem spatial_timeRate {family : ℝ × Plane → Vec 4} (reg : ContDiff ℝ 2 family) (index : Fin 2) (pair : Plane) :
    fieldTimeRate (spatial family index) pair = fderiv ℝ (fieldTimeRate family) pair (PhysicalChamberJets.axis index) := by
  let data := ((0 : ℝ), pair)
  let horizontal : ℝ × Plane := (0, PhysicalChamberJets.axis index)
  let vertical : ℝ × Plane := (1, 0)
  have second := ((reg.fderiv_right (m := 1) (by decide)).differentiable one_ne_zero data).hasFDerivAt
  have lhs := (ContinuousLinearMap.apply ℝ (Vec 4) horizontal).hasFDerivAt.comp data second
  have insertion := (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) pair).prodMk (hasFDerivAt_id pair (𝕜 := ℝ))
  have rhs := ((ContinuousLinearMap.apply ℝ (Vec 4) vertical).hasFDerivAt.comp data second).comp pair insertion
  change fderiv ℝ ((ContinuousLinearMap.apply ℝ (Vec 4) horizontal) ∘ fderiv ℝ family) data vertical =
    fderiv ℝ (((ContinuousLinearMap.apply ℝ (Vec 4) vertical) ∘ fderiv ℝ family) ∘ (fun loc => ((0 : ℝ), loc))) pair (PhysicalChamberJets.axis index)
  rw [lhs.fderiv, rhs.fderiv]
  exact (reg.contDiffAt.isSymmSndFDerivAt (by simp)).eq vertical horizontal

def tangentPair (points : Field (Vec 4)) (pair : Plane) : Vec 4 × Vec 4 :=
  (derivAxis 0 points pair.1 pair.2, derivAxis 1 points pair.1 pair.2)

def variation (dim : ℕ) (points speed : Field (Vec 4)) (pair : Plane) : ℝ :=
  let tangents := tangentPair points pair
  let change := fderiv ℝ (Function.uncurry blade) tangents (tangentPair speed pair)
  let base := points pair.1 pair.2
  SymmetricWeightedNormVariation.rate (blade tangents.1 tangents.2) change (orbitWeight dim base)
    (fderiv ℝ (orbitWeight dim) base (speed pair.1 pair.2))

theorem firstVariation_eq {dim : ℕ} {center : PhysicalCenter} {height test : Height dim}
    {family : ℝ × Plane → Vec 4} (reg : ContDiff ℝ 2 family) (agrees : ∀ step : ℝ, ∀ pair ∈ chamber,
      family (step, pair) = displacedSection dim center (height + step • test) pair.1 pair.2)
    {pair : Plane} (member : pair ∈ chamber) :
    firstVariation dim family pair = variation dim (displacedSection dim center height) (raySpeed dim center height test) pair := by
  let points := displacedSection dim center height
  let speed := raySpeed dim center height test
  have atZero (loc : Plane) (inside : loc ∈ chamber) : family (0, loc) = points loc.1 loc.2 := by
    simpa [points] using agrees 0 loc inside
  have atSpeed (loc : Plane) (inside : loc ∈ chamber) : fieldTimeRate family loc = speed loc.1 loc.2 := by
    exact (timeRate_spec (reg.of_le (by decide)) loc).unique <|
      (raySpeed_deriv dim center height test loc.1 loc.2).congr_of_eventuallyEq (Eventually.of_forall (fun step => agrees step loc inside))
  have openDomain : IsOpen chamber := isOpen_Ioo.prod isOpen_Ioo
  have baseGerm : Function.uncurry points =ᶠ[𝓝 pair] fun loc => family (0, loc) :=
    (openDomain.eventually_mem member).mono (fun _ inside => (atZero _ inside).symm)
  have speedGerm : Function.uncurry speed =ᶠ[𝓝 pair] fieldTimeRate family :=
    (openDomain.eventually_mem member).mono (fun _ inside => (atSpeed _ inside).symm)
  have speedSmooth : ContDiff ℝ 1 (fieldTimeRate family) :=
    (((reg.fderiv_right (m := 1) (by decide)).comp (contDiff_const.prodMk contDiff_id)).clm_apply contDiff_const)
  have change (index) : derivAxis index speed pair.1 pair.2 = fieldTimeRate (spatial family index) pair := by
    rw [PhysicalChamberJets.axis_eq_fderiv ((speedSmooth.differentiable one_ne_zero pair).congr_of_eventuallyEq speedGerm),
      speedGerm.fderiv_eq, spatial_timeRate reg]
  have basePair : tangentPair points pair = (spatial family 0 (0, pair), spatial family 1 (0, pair)) :=
    Prod.ext (tangent_eq reg 0 baseGerm 0) (tangent_eq reg 0 baseGerm 1)
  have velocityPair : tangentPair speed pair = (fieldTimeRate (spatial family 0) pair, fieldTimeRate (spatial family 1) pair) :=
    Prod.ext (change 0) (change 1)
  have velReg (index) : ContDiff ℝ 1 (spatial family index) :=
    (reg.fderiv_right (m := 1) (by decide)).clm_apply contDiff_const
  have bladeDeriv := (blade_smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    ((timeRate_spec (velReg 0) pair).prodMk (timeRate_spec (velReg 1) pair))
  have weightDeriv := ((orbitWeight_smooth dim).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (timeRate_spec (reg.of_le (by decide)) pair)
  have bladeIdent := (timeRate_spec (oriented_regular reg) pair).unique bladeDeriv
  have weightIdent := (timeRate_spec (((orbitWeight_smooth dim).of_le (by simp)).comp (reg.of_le (by decide))) pair).unique weightDeriv
  change firstVariation dim family pair = variation dim points speed pair
  simp only [firstVariation, variation, basePair, velocityPair, ← atZero pair member, ← atSpeed pair member,
    bladeIdent, weightIdent, oriented]

theorem terminal_integral_zero {dim : ℕ} [NeZero dim] {center : PhysicalCenter}
    {normal : Vec (dim + 6) → Vec (dim + 6)} (tube : PhysicalSignedTube.SignedTube dim center normal)
    {height : Height dim} (solution : Solves dim center 1 height) {test : Height dim} (signed : SignedC2 dim center test) :
    (∫ point in chamber, variation dim (displacedSection dim center height) (raySpeed dim center height test) point) = 0 := by
  obtain ⟨family, reg, agrees, vanishes⟩ := signed_first_variation_zero tube solution signed
  exact (MeasureTheory.setIntegral_congr_fun PhysicalTrialQuadrature.chamber_measurable
    (fun _ member => (firstVariation_eq reg agrees member).symm)).trans vanishes

end Cartan.PhysicalChamberRayFirstVariation
