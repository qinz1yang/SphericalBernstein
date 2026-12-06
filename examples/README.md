# Examples: $S^9$ and $S^{11}$

For $k=4$ and $k=6$ the center is a single $G_k$-invariant sphere $M_k\subset S^{k+5}$, given by the integers in [`data/`](data). These are the cases $k=4,6$ of the theorem in [`../exposition/Cartan.pdf`](../exposition/Cartan.pdf). `S9.pdf` and `S11.pdf` are expositions, natural-language sketches of the proofs for $k=4$ and $k=6$.

| $k$ | Sphere | Exposition | Data |
|---|---|---|---|
| $4$ | $S^8\subset S^9$ | [`S9.pdf`](S9.pdf) ([`S9.tex`](S9.tex)) | [`data/S9/`](data/S9) |
| $6$ | $S^{10}\subset S^{11}$ | [`S11.pdf`](S11.pdf) ([`S11.tex`](S11.tex)) | [`data/S11/`](data/S11) |

The program in [`verify/`](verify) checks the finite inequalities of Lemma 1 of both expositions, for example

```bash
bash verify/verify.sh --sphere 9 --jobs 16
```
