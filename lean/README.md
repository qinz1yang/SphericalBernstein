# Lean formalization of the proof for every even k ≥ 4

A Lean 4 formalization of the proof sketched in the exposition [`exposition/Cartan.pdf`](../exposition/Cartan.pdf). For every even `k ≥ 4` the
round sphere `S^{k+5}` contains a smooth embedded minimal hypersphere, invariant under
`SO(3) × O(k)`, that is not a great sphere. The theorem is conditional: it
assumes fourteen statements about explicit data. Programs in this repository check the numerical
bounds behind them; Lean does not. The only direct dependency is Mathlib.

- Lean `leanprover/lean4:v4.35.0-rc3`
- Mathlib `c55e6e786f49471c72fbddbec5415808896aec1e`

## Main theorem

[`Final.lean`](Final.lean) restates the theorem and closes it with
`Cartan.Proof.cartan_minimal_hyperspheres`.

```lean
theorem Cartan.cartan_minimal_hyperspheres_final :
    ∀ (moving : MovingData) (four six : PhysicalCenter),
      (StrictMono moving.profile.sites ∧ moving.profile.sites 0 = 0 ∧ moving.profile.sites 30 = 1) →
      angleCeiling moving.profile → quarterNodes moving → physicalNodes moving →
      integralEnvelope moving → derivativeEnvelope moving → closedChart moving →
      cylinderGeometry moving → endBarriers moving →
      (∀ low high, spectralCase low high → ∀ param ∈ Set.Icc low high,
        inverseBranch moving param ∧ branchNorm moving param) →
      (∀ low high, spectralCase low high → ∀ param ∈ Set.Icc low high, tailTests moving param high) →
      (∀ low high, spectralCase low high → ∀ param ∈ Set.Icc low high, movingMatrices moving param high) →
      SmallChecks 4 four → SmallChecks 6 six →
      ∀ k : ℕ, Even k → 4 ≤ k → hypersphereExists k
```

`hypersphereExists k` asserts a smooth embedding `Sphere (k+4) → Sphere (k+5)` whose image

- has positive finite `(k+4)`-dimensional Hausdorff measure, and its measure has derivative zero at time zero along every jointly smooth family of ambient diffeomorphisms starting at the identity,
- is invariant under `SO(3) × O(k)`,
- has the two components of its complement exchanged by `σ(U,Z,t) = (−U,Z,−t)`,
- is not a great sphere.

`Sphere n` is the unit sphere of `EuclideanSpace ℝ (Fin (n+1))`. The predicates and data types of the
statement are defined in [`Cartan/Defs.lean`](Cartan/Defs.lean).

The proof has the three parts of the exposition. The cases `k = 4, 6` use the centers `four` and `six`.
The cases `k = 8, 10, 12` use the family `moving` at `d = 3/7, 1/3, 3/11`. Every even `k ≥ 14` has
`d = 3/(k−1) ≤ 3/13 < 1/4` and uses the family on `[0, 1/4]`.

## What Lean assumes and what the programs check

Lean proves the theorem from the fourteen hypotheses of [`Final.lean`](Final.lean), numbered below in
their order there. They are statements about three pieces of data, the family `moving` and the two
centers `four` and `six`, over which the theorem is quantified. Lean does not check the hypotheses.
The programs check numerical bounds for the data in [`certificates/inputs`](../certificates/inputs)
(the family) and [`examples/data`](../examples/data) (the two centers), by finitely many computations
in exact rational or outward-rounded interval arithmetic. Some parts of the hypotheses follow from
formulas rather than from these bounds: for example, the two endpoint values in `inverseBranch` follow
from the definition of the target square. Two links are not machine-checked: that these files
define the data of the theorem, and that each program checks the condition stated by the predicate in
[`Cartan/Defs.lean`](Cartan/Defs.lean). Compare each predicate with its check, and run the programs.

| | Hypothesis in `Final.lean` | Lean assumes | The program computes | Program |
|---|---|---|---|---|
| 1 | `StrictMono moving.profile.sites ∧ …` | the 31 fit sites increase strictly from 0 to 1 | the sites, exactly | [`geometry`](../certificates/geometry) |
| 2 | `angleCeiling moving.profile` | `∑ₘ (4ᵐ − 4⁻ᵐ)/2 · ∑ⱼ maxᵢ \|cₘⱼᵢ\| ≤ 501/1024` for the Chebyshev coefficients `c` of the fit | the left side, exactly | [`geometry`](../certificates/geometry) |
| 3 | `quarterNodes moving` | at each node `d = (1 − cos(jπ/128))/8`, `0 ≤ j ≤ 128`: the weighted cofactor integral `forcingEnergy`, with integrand `etaDensity · (multiplier · Re(numerator))²` (also defined at the limiting node `d = 0`), and, at every point `(r, w)` of the open unit square, the three quantities `r·w·V²`, `V²` and `‖traceGrad V‖²` with `V = strippedTrace` are at most `(N/2²⁴⁰)²` for the four integers `N` stated there | one integral bound per node, and three maxima over all cells and nodes | [`forcing`](../certificates/forcing) |
| 4 | `physicalNodes moving` | the same at `d = 3/7, 1/3, 3/11, 3/13`, with four other integers | the same | [`forcing`](../certificates/forcing) |
| 5 | `integralEnvelope moving` | for target and sample in `[0,1/4]`: positive chart factors and multiplier, multiplier ratio at most 12; for every parameter on the radius-8 ellipse, the weighted squared integral is less than `2⁴⁵³/20` | enclosures on a cover of the ellipse and chamber | [`forcing`](../certificates/forcing) |
| 6 | `derivativeEnvelope moving` | for target and sample in `[0,1/4]`: positive divider, ratio at most 32, weighted derivative of the ratio at most 49,152; on the ellipse, the numerator over the frozen divider at most `2⁴⁹` after weighting, its weighted gradient at most `2⁶⁵` | enclosures on a cover | [`forcing`](../certificates/forcing) |
| 7 | `closedChart moving` | for `d ∈ [0,1/3] ∪ {3/7}`, labels in `[0,π/6]` and `r ∈ [0,1]`: positive folded normal factor, positive axial scale, negative radial derivative of `(1 − r)·axialScale²` | sign tests on a cover | [`geometry`](../certificates/geometry) |
| 8 | `cylinderGeometry moving` | `sheetBounds`, `tensorBounds` and `speedConversion` for `d ∈ [0,1/3] ∪ {3/7}`, real `log q`, labels in `(0,π/6)`, `\|a\| ≤ 2⁻¹⁵` | the bounds on a cover | [`geometry`](../certificates/geometry) |
| 9 | `endBarriers moving` | for `d ∈ [0,1/4] ∪ {3/7,1/3,3/11}`, `0 < z < π/6`, and amplitude `\|a\| ≤ 2⁻²⁰`: minus the amplitude derivative of the contact trace exceeds 1, for `φ = 1 − 4q²` when `q ≤ 3/8` and `φ = 1 + 5 sin 3z − sin² 3z` when `q ≥ 11` | the margins on a cover | [`geometry`](../certificates/geometry) |
| 10 | `inverseBranch ∧ branchNorm`, at every parameter of every spectral case | `inverseBranch`, for `z ∈ [0,π/6]`: `(1 − r)·axialScale²` equals 1 at `r = 0` and 0 at `r = 1`, with radial derivative at most `−1/1024` on `[0,1]`; `branchNorm`, for real `log q` and `0 < z < π/6`: length², `jac·√(1+speed²)` in `[1/256, 256]`, `1+speed²` and drift² at most 256, absolute row sums of the amplified minus form (shift `−1/256`) below 4096 | the descent bound; the bounds | [`spectral`](../certificates/spectral) |
| 11 | `tailTests`, at every parameter of every spectral case | for `q ≤ cut` and for `q ≥ 16`: positive definite reduced block of the minus form and completed-square cost at most the stated bound | the tests | [`spectral`](../certificates/spectral) |
| 12 | `movingMatrices`, at every parameter of every spectral case | for some nonnegative reference and some flux: valid face lower bounds with positive local Schur pivots and a nonsingular congruence `Pᵀ A P ⪰ diag(−I, I)` with 2 entries `−1` for the minus form (shift `−1/256`); the same with 14278 entries `−1` for the negated nodal trial matrix of the plus field (shift `+1/256`), which therefore has two strictly positive directions | the pivot signs of two direct comparisons, which witness the existential comparisons | [`spectral`](../certificates/spectral) |
| 13 | `SmallChecks 4 four` | the seven predicates `baseBounds`, `baseChord`, `physicalBounds`, `physicalMass`, `physicalTable`, `physicalLower`, `physicalTrials` for the center of `k = 4` | the stages `base`, `center`, `forcing`, `containment`, `index` | [`examples/verify`](../examples/verify) |
| 14 | `SmallChecks 6 six` | the same for the center of `k = 6` | the same | [`examples/verify`](../examples/verify) |

The spectral cases are the 128 boxes `[i/16384, (i+1)/16384]` and the 189 values `3/(k − 1)`, even
`8 ≤ k ≤ 384`.

## Layout

| Path | Content |
|---|---|
| [`Cartan/Defs.lean`](Cartan/Defs.lean) | the definitions used in the statement |
| [`Cartan/Spec/`](Cartan/Spec) | the statements of the intermediate results |
| [`Cartan/Glue/`](Cartan/Glue) | how each result follows from its parts |
| [`Cartan/Proof/`](Cartan/Proof) | the proofs |
| [`Cartan/Lib/`](Cartan/Lib) | supporting lemmas and constructions |
| [`Final.lean`](Final.lean) | the main theorem with `#print axioms` |

3642 modules in `Cartan/`, 320,082 lines.

The files in `Cartan/Lib/ScalarElliptic/Moser/` are adapted from DeGiorgi (Scott Armstrong and Julia Kempe,
https://github.com/scottnarmstrong/DeGiorgi, commit `4c1b307`, Apache-2.0); in `Cartan/Lib/InteriorSobolev/`,
`External/DeGiorgi/WeakFormulation/WeakDivergence.lean` is also adapted from DeGiorgi, and seven other
files are partly adapted from it. Files adapted from code by Zhengyang Zhang (Apache-2.0) and
from DeGiorgi carry adaptation notices in their first lines; some of these notices also describe the
changes. The change log `MODIFICATIONS.md` mentioned in `Cartan/Lib/ScalarElliptic/Moser/BallExtension.lean`
is not part of this repository.

## Build

```bash
cd lean
lake exe cache get
lake build
lake env lean Final.lean
```

With the official Lean `v4.35.0-rc3` the last command prints

```
'Cartan.cartan_minimal_hyperspheres_final' depends on axioms: [propext, Classical.choice, Quot.sound]
```
