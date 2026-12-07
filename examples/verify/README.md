# Checker for Lemma 1

This folder holds a program that checks the finite inequalities of Lemma 1 in [`S9.pdf`](../S9.pdf) and [`S11.pdf`](../S11.pdf) for the spheres $M$ defined by the integers in [`data/S9/`](../data/S9) and [`data/S11/`](../data/S11). The option `--sphere N` selects the certificate of $S^N$ (default $9$); relative to this README, the data are in `../data/SN/` and the reference certificates in `reference/SN/`, with 9 or 11 for N. The sources are common to all spheres: the axial dimension $k=N-5$ is the compile-time macro `AXIAL` (default $4$), which the driver sets to $4$ for `--sphere 9` and to $6$ for `--sphere 11`. In a full run the checker compares the chamber and pair records, the aggregate center summary, the potential cover and the index records with the reference certificates in `reference/SN/` line by line; the forcing and containment stages check inequalities against the input data. A selected center cell prints local bounds without a reference comparison; smoke mode also checks one potential strip and only compiles the index evaluators. Run for both spheres, it checks the numerical bounds behind hypotheses 13 and 14 of [`lean/Final.lean`](../../lean/Final.lean), `SmallChecks 4 four` and `SmallChecks 6 six`.

This checker is one way to check these inequalities, given as an example: they are stated in full in `S9.pdf` and `S11.pdf`, and readers are encouraged to check them with programs of their own. It assumes an ordinary environment; compiler wrappers, precompiled headers, file names or other settings chosen to mislead it are not considered.

## Requirements

- Bash and Python 3.7 or later;
- a C++17 compiler, GCC or Clang, with at least 64-bit signed `long`;
- GMP with its C++ interface (`gmpxx.h`, `libgmpxx`), for instance `brew install gmp` or `apt install libgmp-dev`.

Options: `--cxx` selects the compiler, a name looked up on `PATH` or an absolute path (default `c++`), and `--gmp PREFIX`, an absolute path made of letters, digits and `._+,-/` (so that it is passed literally), adds `-isystem PREFIX/include` unless the compiler already reads `gmpxx.h` (and `gmp.h`, if that directory has one) from `PREFIX/include`. In the dependency list that the compiler writes (`-MD`) for the test program and for every program the driver builds, every `gmpxx.h` (and every `gmp.h`, if `PREFIX/include` has one) must be in that directory; otherwise the prefix is rejected or the driver stops. This check relies on the list as the compiler writes it: it does not see inputs that a compiler leaves out of the list (for instance those of a precompiled header), and Clang writes a backslash in a file name as `/`. It guards against ordinary misconfiguration; the results do not depend on which correct GMP installation is used. It also adds `PREFIX/lib` to the linker's search path and as one literal entry of the run path; the dynamic loader then searches by its own rules (for instance CPU-specific subdirectories), and libraries not found there come from the default search. The driver prints the compiler's path and the GMP libraries of its test program, as the dynamic loader resolves them from the driver's directory (Linux) or as recorded in the program (macOS). The driver builds in `verify/`, which must be writable on an executable filesystem; the system temporary directory (or `TMPDIR`) must also permit execution, since the GMP probe is built and run there.

Run the commands from `examples/`.

## Commands

```sh
bash verify/verify.sh --sphere 9 --jobs 16               # all five stages
bash verify/verify.sh --sphere 11 --jobs 16              # all five stages for S^11
bash verify/verify.sh --jobs 16 --stage forcing          # one stage
bash verify/verify.sh --stage containment --cell 255 63  # one cell of a spatial stage
bash verify/verify.sh --stage base --pair-strip 0        # the four pair tests on one of the sixteen pair strips
bash verify/verify.sh --jobs 4 --smoke                   # one base and one center cell, two forcing and two containment cells; compiles the index evaluators but runs no index test
```

The driver first checks the SHA-256 sums in `MANIFEST.sha256` (sources, reference certificates and `../data/SN/SHA256SUMS`) and in `../data/SN/SHA256SUMS` (the data). In a full run it compares the chamber and pair records, the aggregate center summary, the potential cover and the index records with the certificates in `reference/SN/` line by line, and checks the gates of the forcing and containment stages. Any failure stops it with a nonzero exit status; a successful run ends with `All selected checks passed`.

The evaluators in `src/` read every number in an argument, a setting or `graph.table` as a whole ASCII word in base 10, and check all arguments before they load any model or table. The model files are read with checks of their headers, counts and trailing data; their exact bytes are fixed by `../data/SN/SHA256SUMS`. Each exits with status 0 when its check passes; 1 for invalid arguments, settings or input data (for instance a nonpositive target or model scale), an internal consistency error, or a failure to write its result; 2 when its check is not established, that is, the computed enclosures prove that the inequality or calibration fails at some point, or they do not decide it, or an enclosure is still unresolved at the subdivision limit, and also when a positive target or scale lies below the working precision; a check that is not established gives status 2 even if writing its output also failed; and 3, overriding the other statuses, when the floating-point environment fails the startup self-test of `rounding()` or the final floating-point audit finds an invalid operation, a division by zero or an overflow.

The two index evaluators take the tested form as arguments. `lower NX NY SUB energy N S` counts the negative pivots of a finite lower comparison of $D-\tfrac{N+1}{N-1}P-Sm$ on an `NX` by `NY` mesh whose intervals are split into `SUB` parts, and `trial R A energy N S` encloses the Gram matrix of $D-\tfrac{N-1}{N+1}P-Sm$ on the two trial functions over $2^R\times2^A$ cells; its printed entries are $3/(16\pi^4)$ (for $S^9$) and $3/(8\pi^5)$ (for $S^{11}$) times the integrals over $M$. The driver runs `lower 512 128 8` with $(N,S)=(256,2)$ and $(64,0)$ and `trial 13 10` with $(N,S)=(256,-2)$ and $(64,0)$, which are the forms listed under `index` below. Both evaluate these forms with the coefficient bounds of `graph.table` for the changes from the base to $M$, not with $M$ itself, and both say so on their error output; their results, and the `area upper` line of `trial`, hold for $M$ only together with the `containment` stage, which checks those bounds for the same data.

The stages are `base`, `center`, `forcing`, `containment` and `index`. The four initial spatial grids have dimensions $64\times1$, $32\times8$, $256\times192$ and $256\times64$; indices start at zero.

## What the stages certify

For $S^9$:

- `base`: on 64 chamber strips the base satisfies $14m_0\pm B_0>0$, $49I-m_0>0$, $a_\ast>0$, the gap inequality and the orbit curvature bound $48$; on 16 pair strips every pair of points $P,P'$ of the base section, with $P$ in the strip and $\delta\ge0$ and $P'$ in the chamber $|\delta|\le\pi/6$, passes one of the four tests of `baseChord` in [`lean/Cartan/Defs.lean`](../../lean/Cartan/Defs.lean): image chord $|P'-P|>2/49$, source chord below $2/105$, image of the joined parameter box within chord $2/15$ of $P$, or $2|N_0(P)\cdot(P'-P)|<49|P'-P|^2$ directly. Together with the chamber bounds these tests give $2|N_0(P)\cdot(P'-P)|<49|P'-P|^2$ for distinct points of the base section, and the orbit comparison in Step 1 of `S9.pdf` extends the resulting normal injectivity to the whole base; the pair tests alone do not give this.
- `center`: on $52787$ boxes the squared displacement of $M$ from the base is at most $78764318769/2^{48}$ and the tilt cosine at least $12582921/2^{24}$; the base potential is at most $4096$.
- `forcing`: on the $49152$ spans of the spline, $\sup_M|H|\le1/2500000000$, $\Vert H\Vert_{L^2(M)}<4\cdot10^{-12}$ and $|M|\le60$.
- `containment`: on each of the $256\times64$ parameter cells the corresponding patch of $M$ satisfies that cell's eight coefficient bounds in `graph.table`, whose largest potential increment is $310615361/2^{20}<297$; with the base potential bound $4096$ of the `center` stage this gives $V<4393$.
- `index`: with the bounds of `graph.table` that `containment` checks, finite lower comparisons of the forms $D-\tfrac{257}{255}P-2m$ and $D-\tfrac{65}{63}P$ have two negative pivots each, so each form has at most two negative directions, the Gram matrices of $D-\tfrac{255}{257}P+2m$ and $D-\tfrac{63}{65}P$ on the two trial functions are negative definite, and the base has $\sqrt{|X|^2+|Z|^2}\ge535/1024$.

For $S^{11}$:

- `base`: on 64 chamber strips the base satisfies $16m_0\pm B_0>0$, $49I-m_0>0$, $a_\ast>0$, the gap inequality and the orbit curvature bound $48$; on 16 pair strips every pair of points of the base section, as for $S^9$, passes one of the four tests of `baseChord`, with $2/119$ and $2/17$ in place of $2/105$ and $2/15$. Together with the chamber bounds these tests give $2|N_0(P)\cdot(P'-P)|<49|P'-P|^2$ for distinct points of the base section, and the orbit comparison in Step 1 of `S11.pdf` extends the resulting normal injectivity to the whole base.
- `center`: on $51833$ boxes the squared displacement of $M$ from the base is at most $42857846534/2^{48}$ and the tilt cosine at least $12582930/2^{24}$; the base potential is less than $1024$.
- `forcing`: on the $49152$ spans of the spline, $\sup_M|H|\le10^{-8}$, $\Vert H\Vert_{L^2(M)}<3\cdot10^{-12}$ and $|M|\le42$.
- `containment`: on each of the $256\times64$ parameter cells the corresponding patch of $M$ satisfies that cell's eight coefficient bounds in `graph.table`, whose largest potential increment is $337362447/2^{20}<322$; with the base potential bound $1024$ of the `center` stage this gives $V<1346$.
- `index`: with the bounds of `graph.table` that `containment` checks, the same comparisons as for $S^9$ hold with the $S^{11}$ trial functions, and the base has $\sqrt{|X|^2+|Z|^2}\ge538/1024$.

## Wall time

With GCC 15.2 on 48 to 64 cores (x86-64 Linux) a complete run took between about 11 and 18 minutes per sphere in our runs, of which the index stage took about 2.5 to 3 minutes; that stage compiles its two evaluators in parallel and then runs four sequential evaluations. These times are approximate and depend on the machine.

## Arithmetic

The forcing stage and the potential cover use exact integer and rational arithmetic (GMP): dyadic endpoints are rounded with integer floor and ceiling, and square roots come from integer square roots.

The base, center, containment and index stages use interval arithmetic in IEEE 754 binary64, with rounding toward $-\infty$ and gradual underflow.

- Each binary64 evaluator calls `rounding()` in `src/binary.hpp` before any interval operation. It sets `FE_DOWNWARD` with `std::fesetround`, checks it with `std::fegetround`, and runs a self-test that ends the program with status 3 on failure. The test covers addition, multiplication and division with results of both signs and square roots, on inputs whose downward and nearest results differ; it also requires $2^{-1022}\cdot2^{-1}=2^{-1023}$ exactly (no flush to zero), subnormal operands to be read as such, and $-2^{-1074}\cdot2^{-1}$ to round to $-2^{-1074}$. Results are compared bit for bit.
- A lower endpoint is one binary64 operation in that mode. For addition the upper endpoint is `−down((−x)+(−y))`, and for multiplication `−down((−x)*y)`; the sign cases select the extremal endpoint products. For a strictly positive divisor, division multiplies by `[down(1/hi), −down((−1)/lo)]`. The upper square-root endpoint is the successor of the downward-rounded square root of the upper argument. The operands are read through `volatile` variables, so the compiler can neither evaluate the operation at compile time nor move it before the mode is set. `src/binary.hpp` also requires `FLT_EVAL_METHOD == 0`, so no wider format is used.
- The compiler flags make the compiler honour the dynamic rounding mode and forbid contraction into fused multiply-add: `-ffp-model=strict -ffp-contract=off -fno-fast-math` for Clang, `-frounding-math -fsignaling-nans -ffp-contract=off -fno-fast-math` for GCC, and `-msse2 -mfpmath=sse` on x86.
- GMP endpoints are converted with `mpz_get_d`, which truncates toward zero, scaled exactly by $2^{-160}$ and widened outward with `nextafter`; nonfinite endpoints are rejected. The exception audit in `src/finite.hpp` requires the invalid, division-by-zero and overflow flags to stay clear; inexact and underflow are allowed.
- Plain binary64 choices of subdivision, centering and balancing parameters supply no endpoint unless the arithmetic that follows encloses the expression for the chosen value.
