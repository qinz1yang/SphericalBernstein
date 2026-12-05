# Finite inequalities for `k ≥ 8`

Each item names the hypothesis of [`lean/Final.lean`](../lean/Final.lean) it checks, numbered as in [`lean/README.md`](../lean/README.md); `hSites` is the programs' name for hypothesis 1, the fit sites. Here `d` is the parameter, `z` the angular label, `q=exp(logq)` and `a` the tube height.

- Geometry, hypothesis 1 — `hSites`: The 31 sites are strictly increasing, the first is 0 and the last is 1 (Proposition 17, steps 1 and 4; Proposition 18, step 3).
- Geometry, hypothesis 2 — `angleCeiling`: After exact Chebyshev inversion and zero masking below `min(3j,14)` in band `j`, the weighted sum of band maxima is at most `501/1024`, with mode weight `(4^m−4^(−m))/2` (Proposition 17, steps 6–7).
- Geometry, hypothesis 7 — `closedChart`: For `d∈[0,1/3]∪{3/7}`, `0≤z≤π/6` and `0≤s≤1`, the folded normal square and corrected axial scale are positive and the radial derivative of `(1−s)H_a²` is negative, one-sided at both caps (Lemma 12; Proposition 18, step 3).
- Geometry, hypothesis 8 — `sheetBounds`: On the same parameter set, for all real `logq`, `0<z<π/6`, `∣a∣≤2⁻¹⁵`, the length, Jacobian, three ordered gaps and four stretches are positive, the squared matrix radius exceeds `1/16`, and the angular projection derivative exceeds `1/2` (Lemma 19, step 3).
- Geometry, hypothesis 8 — `tensorBounds`: On this tube `1≤‖da‖<2`, `∣Hess a(v,v)∣≤12 g(v,v)` for every vector, `‖∇Hess a‖_HS<1536`, the absolute level quotient is `<96` and its gradient norm is `<24000` (Lemma 19, steps 1–3).
- Geometry, hypothesis 8 — `speedConversion`: On this tube `0<A,C₀≤2`, both gradient norms are `≤16` and both multiplier-weighted foot differential norms are `≤8` on all vectors; `‖S₀‖²<25`, `b²≤164/256` (`161/256` at `3/7`), `‖∇b‖²<4`, `ℓ²≤10 J₀Q₀` and `ℓ²<64` (Lemma 19, steps 4–5; Corollary 14).
- Geometry, hypothesis 9 — `endBarriers`: For `d∈[0,1/4]∪{3/7,1/3,3/11}`, `0<z<π/6`, `∣t∣≤2⁻²⁰`, the negative amplitude derivative of the normalized contact trace is `>1` for `t(1−4q²)` when `q≤3/8` and for `t(1+5 sin(3z)−sin²(3z))` when `q≥11` (Proposition 13; Lemma 19, step 6).
- Geometry, hypothesis 8 — `Cartan.cylinderGeometry` combines `sheetBounds`, `tensorBounds` and `speedConversion` (Lemma 19, steps 1–5).
- Forcing, hypothesis 3 — `Cartan.quarterNodes` (Proposition 17, steps 2–5 and 8; final nodal lemma, steps 1–3): at all 129 parameters `(1−cos(jπ/128))/8`, including 0 and 1/4, the integral, `svK²`, `K²` and `‖traceGrad K‖²` are at most `(N/2²⁴⁰)²` for the four integers `N` in `forcing/src/checks.py`.
- Forcing, hypothesis 4 — `Cartan.physicalNodes` (Proposition 17, steps 2–5 and 8; final nodal lemma, steps 1–3): at `3/7, 1/3, 3/11, 3/13` (the first four entries of the generated `physical-grid.json`), the same four quantities obey the physical bounds; both nodal checks sum the integral over all 512 spans at each parameter and cover every point of the open spatial square for the other three bounds.
- Forcing, hypothesis 5 — `Cartan.integralEnvelope` (Proposition 17, steps 3 and 6–8): for every real target and sample in `[0,1/4]` the five chart factors and multiplier are positive and the target/sample multiplier ratio is at most 12; on the radius-eight parameter ellipse the integral of `2s³√(sv)(1−s)(Λ_target |H|)²` is strictly less than `2⁴⁵³/20`. The producer prints an upper bound `squared_mass` that includes the factor 20; the checker verifies the summary digest and compares the rational integral bound recomputed from the leaves with `2⁴⁵³/20`.
- Forcing, hypothesis 6 — `Cartan.derivativeEnvelope` (Proposition 17, steps 6–8): the real target divider is positive, the sample/target divider ratio is at most 32 and its weighted derivative norm at most 49,152; with the entire target divider frozen, the weighted complex scalar and its round source gradient are at most `2⁴⁹` and `2⁶⁵` on the same ellipse.
- Spectral, hypothesis 10 — Proposition 18, `inverseBranch` (step 3): the closed radial and label cover proves descent at least 1/1024; `targetSq=(1-r) axialScale²` has endpoint values 1 and 0 because at zero the normal angle vanishes and the axial scale is one.
- Spectral, hypothesis 10 — Proposition 18, `branchNorm` (steps 2–3, same branch run): squared length and volume are in [1/256,256], tilt and squared drift are at most 256, and every amplified minus-form row sum is strictly below 4096.
- Spectral, hypothesis 11 — Proposition 18, `tailTests` (step 4, left): for `q ≤ cut`, subtracting 1/4 from the axial diagonal entry leaves a positive definite block and completed-square cost at most `α/4 ((3−5 cut²)/(cut √(cut²+upper))−α)`, with both selectors taken at the case upper endpoint.
- Spectral, hypothesis 11 — Proposition 18, `tailTests` (step 4, right): for `q ≥ 16`, subtracting 1/2 from the angular diagonal entry leaves a positive definite block and completed-square cost at most 9.
- Spectral, hypothesis 12 — Proposition 18, `movingMatrices` (steps 5–6, 8): direct `lower_with` on the minus flux-adjusted cell boxes gives (2, 28470) negative/positive face pivots, without subcell lowering.
- Spectral, hypothesis 12 — Proposition 18, `movingMatrices` (steps 5, 7–8): `negative_trial_with` on the unadjusted plus boxes gives (14278, 2) negative/positive pivots for the negated nodal trial form, at the same reference parameter.

## Run

Use x86-64 Linux, Bash, GNU coreutils, `flock`, Python 3.11 or later, zlib, `/usr/bin/g++` with C++17, GMP development files, and executable tmpfs at `/dev/shm`. Work files go to `/dev/shm/$SLURM_JOB_ID`; outside Slurm, export an unused numeric `SLURM_JOB_ID`, and export `SLURM_CPUS_PER_TASK=8` and `JOBS=8` for the table below, on a process with affinity to at least eight CPUs. Inputs are listed in `inputs/INPUTS.sha256`; each part checks regenerated records against its own `EXPECTED.sha256`. The spectral matrix digests cover gzip-compressed bytes, so matching them also requires a zlib that emits the same stream.

| Full run | Estimated resources at 8 CPUs (memory includes tmpfs) | Expected final output |
|---|---|---|
| `geometry/run.sh` | 8 GiB, 2 hours | `341 cases; 734 records PASS` |
| `forcing/run.sh all` | 12 GiB including 2 GiB tmpfs, about 1,200 CPU-hours | `PASS quarterNodes`, `PASS physicalNodes`, `PASS integralEnvelope`, `PASS derivativeEnvelope` |
| `spectral/run.sh` | 12 GiB including 3 GiB tmpfs, 5 hours | `1585/1585 checks PASS` |

For parallel slices, run the following as separate Slurm job arrays, one command per task (`i=$SLURM_ARRAY_TASK_ID`):

- Geometry, `1-341`: `geometry/run.sh "$(geometry/run.sh list | sed -n "${i}p")"`.
- Forcing, `0-1535`: `forcing/run.sh span "$((i/3))" "$((i%3))"`. Run `forcing/run.sh envelope integral` and `forcing/run.sh envelope derivative` separately. Set `JOBS=$SLURM_CPUS_PER_TASK`.
- Spectral, `1-317`: `spectral/run.sh "$i"`; two arguments select an inclusive range.

Separate array tasks check slices only. The two global nodal bounds are certified only by `forcing/run.sh all` in one job, or by collecting every task's `nodal-envelopes/records` (the three model records, all nodal batches, and the leaves and summaries of both envelopes; identical duplicates only) under `$WORK/records` in one job's `/dev/shm/$SLURM_JOB_ID` and running `forcing/run.sh verify` there.
