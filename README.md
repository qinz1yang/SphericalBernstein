# Chern's spherical Bernstein problem

> **Problem** (Chern [C1, C2]). Does the round sphere $S^{n+1}$ contain an embedded minimal hypersurface diffeomorphic to $S^n$ other than the equators?

Chern proposed the problem in 1969 [C1] and raised it again at the 1970 International Congress in Nice [C2]. The answer is yes for every $n\ge3$ and no for $n=2$.

| Dimension | Answer | Reference |
|---|---|---|
| $n=2$ | no, also among immersed spheres | Almgren [A], Calabi [Ca] |
| $n+1\in\lbrace 4,5,6,7,8,10,12,14\rbrace$ | yes, infinitely many | Hsiang [H1, H2] |
| $n+1\ge4$ even | yes | Tomter [T] |
| $n+1\ge9$ odd | **yes** | this repository (stated as open by Hsiang–Tomter in 1987 [HT, p. 201]) |

## Theorem

For every even $k\ge4$ the round sphere $S^{k+5}$ contains a smooth embedded minimal hypersurface diffeomorphic to $S^{k+4}$ that is not a great sphere. With $n=k+4$, these are the odd ambient dimensions $n+1\ge9$.

Let $G_k=SO(3)\times O(k)$ act on $E_k=\mathrm{Sym}_0(3,\mathbb R)\oplus\mathbb R^k\oplus\mathbb R$ by $(R,S)\cdot(X,Z,T)=(RXR^t,SZ,T)$, with $S^{k+5}$ the unit sphere of $E_k$. The hypersurface is $G_k$-invariant, and $\sigma(X,Z,T)=(-X,Z,-T)$ exchanges its two complementary components. It is a graph over an explicit $G_k$-invariant sphere $M_k$ that is nearly minimal, for which the Hessian of area at zero in the proof's graph coordinates, restricted to $G_k$-invariant heights odd under $\sigma$, has index two and a spectral gap; these properties follow from finite inequalities checked by computer in exact and interval arithmetic. A continuation argument gives the minimal graph. The only $G_k$-invariant great sphere is $\lbrace T=0\rbrace$; for $k=4,6$ the graph has a point with $T>0$, and for $k\ge8$ the minimal graph has a negative second variation of area for an invariant normal speed odd under $\sigma$, whereas the equator has no such negative direction.

The proof has three parts. For $k=4,6$ the centers are two separate spheres. For even $k\ge8$ they belong to one family whose spline controls are polynomials of degree at most thirty in $d=3/(k-1)$. The stationarity residual of the center, measured by a compact curvature $F_d$ (the mean curvature equals $F_d$ times a positive factor that is unbounded as $d\to0$) and by the dual norm of the first variation of area, is bounded at $d=3/7,1/3,3/11,3/13$ and uniformly on $0\le d\le1/4$, which covers every even $k\ge14$; the index and the spectral gap are checked at each $d=3/(k-1)$ for even $8\le k\le384$ and uniformly on $0\le d\le1/128$.

## Files

| | |
|---|---|
| [`exposition/Cartan.pdf`](exposition/Cartan.pdf) | an exposition: a natural-language sketch of the proof for every even $k\ge4$ |
| [`exposition/Limit.pdf`](exposition/Limit.pdf) | the limit as $k\to\infty$: after rescaling, the minimal hyperspheres for even $k\ge8$ converge to a self-shrinker in $\mathbb R^6$ diffeomorphic to $\mathbb R^5$; not needed for the theorem and not formalized |
| [`certificates/`](certificates) | the family's tables and the programs that check its finite inequalities, $k\ge8$ |
| [`examples/`](examples) | the cases $k=4,6$: expositions for $S^9$ and $S^{11}$, their data and the program that checks them |
| [`lean/`](lean) | a Lean 4 proof of the theorem, conditional on fourteen statements about the explicit data; the programs check the numerical bounds behind these statements, Lean does not ([`lean/README.md`](lean/README.md) lists them) |

The three expositions `exposition/Cartan.pdf`, `examples/S9.pdf` and `examples/S11.pdf` are natural-language sketches of the proof. Lean derives the theorem from fourteen statements about the explicit data, and the programs check the numerical bounds behind these statements; [`lean/README.md`](lean/README.md) says what each part covers.

The programs in `certificates/` recompute every record from the input data and compare it with an expected SHA-256; the checker in `examples/verify/` compares its records with reference files line by line and checks the forcing and containment bounds. [`certificates/README.md`](certificates/README.md) and [`examples/verify/README.md`](examples/verify/README.md) give the commands and resources.

## Acknowledgements

We thank the [humanfia](https://humanfia.ai) team at NVIDIA for their support of this work, for generously providing the computing cluster on which the computations were carried out, and for the Lean option tree method of their Humanize Prover, which the formalization follows.

## References

[A] F. J. Almgren Jr., Some interior regularity theorems for minimal surfaces and an extension of Bernstein's theorem, *Ann. of Math.* (2) 84 (1966), 277–292.

[C1] S.-S. Chern, Brief survey of minimal submanifolds, *Differentialgeometrie im Großen* (Oberwolfach, 1969), 1971, 43–60.

[C2] S.-S. Chern, Differential geometry; its past and its future, *Actes du Congrès International des Mathématiciens* (Nice, 1970), Tome 1, 1971, 41–53.

[Ca] E. Calabi, Minimal immersions of surfaces in Euclidean spheres, *J. Differential Geom.* 1 (1967), 111–125.

[H1] W.-Y. Hsiang, Minimal cones and the spherical Bernstein problem, I, *Ann. of Math.* (2) 118 (1983), 61–73.

[H2] W.-Y. Hsiang, Minimal cones and the spherical Bernstein problem, II, *Invent. Math.* 74 (1983), 351–369.

[HT] W.-Y. Hsiang and P. Tomter, On minimal immersions of $S^{n-1}$ into $S^n(1)$, $n\ge4$, *Ann. Sci. École Norm. Sup.* (4) 20 (1987), 201–214.

[T] P. Tomter, The spherical Bernstein problem in even dimensions and related problems, *Acta Math.* 158 (1987), 189–212.
