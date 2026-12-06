# Checker for Lemma 1

This folder holds a program that checks the finite inequalities of Lemma 1 in [`S9.pdf`](../S9.pdf) and [`S11.pdf`](../S11.pdf) for the spheres $M$ defined by the integers in [`data/S9/`](../data/S9) and [`data/S11/`](../data/S11). The option `--sphere N` selects the certificate of $S^N$ (default $9$); relative to this README, the data are in `../data/SN/` and the reference certificates in `reference/SN/`, with 9 or 11 for N. The sources are common to all spheres: the axial dimension $k=N-5$ is the compile-time macro `AXIAL` (default $4$), which the driver sets to $4$ for `--sphere 9` and to $6$ for `--sphere 11`. In a full run the checker compares the chamber and pair records, the aggregate center summary, the potential cover and the index records with the reference certificates in `reference/SN/` line by line; the forcing and containment stages check inequalities against the input data. A selected center cell prints local bounds without a reference comparison; smoke mode also checks one potential strip and only compiles the index evaluators. Run for both spheres, it checks the numerical bounds behind hypotheses 13 and 14 of [`lean/Final.lean`](../../lean/Final.lean), `SmallChecks 4 four` and `SmallChecks 6 six`.

## Requirements

- Bash and Python 3.7 or later;
- a C++17 compiler, GCC or Clang, with at least 64-bit signed `long`;
- GMP with its C++ interface (`gmpxx.h`, `libgmpxx`), for instance `brew install gmp` or `apt install libgmp-dev`.

Options: `--cxx` selects the compiler (default `c++`), and `--gmp PREFIX` points to GMP if the compiler does not find it. The driver builds in `verify/`, which must be writable on an executable filesystem; the system temporary directory (or `TMPDIR`) must also permit execution, since the GMP probe is built and run there.

Run the commands from `examples/`.

## Commands

```sh
bash verify/verify.sh --sphere 9 --jobs 16               # all five stages
bash verify/verify.sh --sphere 11 --jobs 16              # all five stages for S^11
bash verify/verify.sh --jobs 16 --stage forcing          # one stage
bash verify/verify.sh --stage containment --cell 255 63  # one cell of a spatial stage
bash verify/verify.sh --stage base --pair-strip 0        # one of the sixteen pair strips
bash verify/verify.sh --jobs 4 --smoke                   # one base and one center cell, two forcing and two containment cells; compiles the index evaluators but runs no index test
```

The driver first checks the SHA-256 sums in `MANIFEST.sha256` (sources, reference certificates and `../data/SN/SHA256SUMS`) and in `../data/SN/SHA256SUMS` (the data). In a full run it compares the chamber and pair records, the aggregate center summary, the potential cover and the index records with the certificates in `reference/SN/` line by line, and checks the gates of the forcing and containment stages. Any failure stops it with a nonzero exit status; a successful run ends with `All selected checks passed`.

The evaluators in `src/` read every number in an argument, setting or table as a whole ASCII word in base 10, and check all arguments before they load any model or table. Each exits with status 0 when its check passes; 1 for invalid arguments, settings or input data (for instance a nonpositive target or model scale), or an internal consistency error; 2 when its check is not established, that is, the computed enclosures prove that the inequality or calibration fails at some point, or they do not decide it, or an enclosure is still unresolved at the subdivision limit (the message says which), and also when a positive target or scale lies below the working precision; and 3, overriding the other statuses, when the floating-point environment fails the startup self-test of `rounding()` or the final floating-point audit finds an invalid operation, a division by zero or an overflow.

The stages are `base`, `center`, `forcing`, `containment` and `index`. The four initial spatial grids have dimensions $64\times1$, $32\times8$, $256\times192$ and $256\times64$; indices start at zero.

## What the stages certify

For $S^9$:

- `base`: on 64 chamber strips the base satisfies $14m_0\pm B_0>0$, $49I-m_0>0$, $a_\ast>0$, the gap inequality and the orbit curvature bound $48$; on 16 pair strips it satisfies $2|N_0(P)\cdot(P'-P)|<49|P'-P|^2$ for distinct base points $P,P'$.
- `center`: on $52787$ boxes the squared displacement of $M$ from the base is at most $78764318769/2^{48}$ and the tilt cosine at least $12582921/2^{24}$; the base potential is at most $4096$.
- `forcing`: on the $49152$ spans of the spline, $\sup_M|H|\le1/2500000000$, $\Vert H\Vert_{L^2(M)}<4\cdot10^{-12}$ and $|M|\le60$.
- `containment`: on each of the $256\times64$ parameter cells the corresponding patch of $M$ satisfies that cell's eight coefficient bounds in `graph.table`, whose largest potential increment is $310615361/2^{20}<297$, so $V<4393$.
- `index`: finite lower comparisons of the forms $D-\tfrac{257}{255}P-2m$ and $D-\tfrac{65}{63}P$ have two negative pivots each, so each form has at most two negative directions, the Gram matrices of $D-\tfrac{255}{257}P+2m$ and $D-\tfrac{63}{65}P$ on the two trial functions are negative definite, and the base has $\sqrt{|X|^2+|Z|^2}\ge535/1024$.

For $S^{11}$:

- `base`: on 64 chamber strips the base satisfies $16m_0\pm B_0>0$, $49I-m_0>0$, $a_\ast>0$, the gap inequality and the orbit curvature bound $48$; on 16 pair strips it satisfies $2|N_0(P)\cdot(P'-P)|<49|P'-P|^2$ for distinct base points $P,P'$.
- `center`: on $51833$ boxes the squared displacement of $M$ from the base is at most $42857846534/2^{48}$ and the tilt cosine at least $12582930/2^{24}$; the base potential is less than $1024$.
- `forcing`: on the $49152$ spans of the spline, $\sup_M|H|\le10^{-8}$, $\Vert H\Vert_{L^2(M)}<3\cdot10^{-12}$ and $|M|\le42$.
- `containment`: on each of the $256\times64$ parameter cells the corresponding patch of $M$ satisfies that cell's eight coefficient bounds in `graph.table`, whose largest potential increment is $337362447/2^{20}<322$, so $V<1346$.
- `index`: the same comparisons as for $S^9$ hold with the $S^{11}$ trial functions, and the base has $\sqrt{|X|^2+|Z|^2}\ge538/1024$.

## Wall time

With GCC 15.2 on 64 cores (x86-64 Linux) the logged stages total 753 s for $S^9$ and 692 s for $S^{11}$, including 152 s for the index stage in each run; that time includes the parallel compilation of its two evaluators, followed by four sequential evaluations.

## Arithmetic

The forcing stage and the potential cover use exact integer and rational arithmetic (GMP): dyadic endpoints are rounded with integer floor and ceiling, and square roots come from integer square roots.

The base, center, containment and index stages use interval arithmetic in IEEE 754 binary64, with rounding toward $-\infty$ and gradual underflow.

- Each binary64 evaluator calls `rounding()` in `src/binary.hpp` before any interval operation. It sets `FE_DOWNWARD` with `std::fesetround`, checks it with `std::fegetround`, and runs a self-test that ends the program with status 3 on failure. The test covers addition, multiplication and division with results of both signs and square roots, on inputs whose downward and nearest results differ; it also requires $2^{-1022}\cdot2^{-1}=2^{-1023}$ exactly (no flush to zero), subnormal operands to be read as such, and $-2^{-1074}\cdot2^{-1}$ to round to $-2^{-1074}$. Results are compared bit for bit.
- A lower endpoint is one binary64 operation in that mode. For addition the upper endpoint is `−down((−x)+(−y))`, and for multiplication `−down((−x)*y)`; the sign cases select the extremal endpoint products. For a strictly positive divisor, division multiplies by `[down(1/hi), −down((−1)/lo)]`. The upper square-root endpoint is the successor of the downward-rounded square root of the upper argument. The operands are read through `volatile` variables, so the compiler can neither evaluate the operation at compile time nor move it before the mode is set. `src/binary.hpp` also requires `FLT_EVAL_METHOD == 0`, so no wider format is used.
- The compiler flags make the compiler honour the dynamic rounding mode and forbid contraction into fused multiply-add: `-ffp-model=strict -ffp-contract=off -fno-fast-math` for Clang, `-frounding-math -fsignaling-nans -ffp-contract=off -fno-fast-math` for GCC, and `-msse2 -mfpmath=sse` on x86.
- GMP endpoints are converted with `mpz_get_d`, which truncates toward zero, scaled exactly by $2^{-160}$ and widened outward with `nextafter`; nonfinite endpoints are rejected. The exception audit in `src/finite.hpp` requires the invalid, division-by-zero and overflow flags to stay clear; inexact and underflow are allowed.
- Plain binary64 choices of subdivision, centering and balancing parameters supply no endpoint unless the arithmetic that follows encloses the expression for the chosen value.
