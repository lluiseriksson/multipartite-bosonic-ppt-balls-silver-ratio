# Multipartite Bosonic PPT Balls in $\mathcal{D}(\mathrm{Sym}^k(\mathbb{C}^d))$: Exact $\mathfrak{su}(1,1)$ Pascal--Pieri Spectrum, Unconditional Factor-$\sqrt{2}$ Sandwich, Universal $\mathrm{O}(d-1)$ Condensate Quartic Law, and First-Order Silver-Ratio $(1+\sqrt{2})$ Phase Transition

**Author:** Lluis Eriksson (December 2026)  
**License:** MIT (code) / CC-BY-4.0 (manuscript)

## Main Results
1. **Universal $\mathfrak{su}(1,1)$ Partial-Transpose Identity & Exact Pascal--Pieri Spectrum (all $d \ge 2$, $k \ge 2$, $1 \le r \le \lfloor k/2 \rfloor$):**
   $$\binom{k}{r}\,P_{\mathrm{Sym}^k(\mathbb{C}^d)}^{T_A} = \sum_{m=0}^r \frac{1}{(m!)^2}\,(D^\dagger)^m D^m, \qquad D = \sum_{i=0}^{d-1} a_i^{(A)} a_i^{(B)}, \quad [D, D^\dagger] = (N_A + N_B + d)\,I,$$
   yielding the exact closed-form spectrum $\lambda_j = \binom{k+d-1}{j}/\binom{k}{r}$ with Weyl multiplicity $\dim V_{(k-r-j,0,\dots,0,-(r-j))}$ via two applications of Chu--Vandermonde, and specializing at $r=1$ to $P_{\mathrm{Sym}^k(\mathbb{C}^d)}^{T_1} = \frac{1}{k}(I + B^\dagger B)$ ($BB^\dagger = (k+d-2)I_{\mathrm{Sym}^{k-2}}$).
2. **Unconditional Two-Sided Factor-$\sqrt{2}$ Sandwich & Exact All-Cut Asymptotics as $d \to \infty$:**
   For every $(d, k, r)$, $\bigl[D_{k,d}\sqrt{\binom{k}{r}^2 - D_{k,d}^{-1}}\bigr]^{-1} \le R_{\mathrm{PPT}}(\mathcal{D}(\mathrm{Sym}^k(\mathbb{C}^d)); r) \le \bigl[D_{k,d}\sqrt{\frac{1}{2}(\binom{k}{r}^2 + 1 + \delta_{2r,k}) - D_{k,d}^{-1}}\bigr]^{-1}$, and an explicit $r$-particle $\ker(D)$ condensate proves exact asymptotic saturation $R_{\mathrm{PPT}}(\mathcal{D}(\mathrm{Sym}^k(\mathbb{C}^d)); r) = \frac{1}{\binom{k}{r} D_{k,d}}(1 + O(1/d))$ as $d \to \infty$ for all $k \ge 2$ and all cuts $r$.
3. **Universal $\mathrm{O}(d-1)$ Condensate Quartic Law ($1\mid(k-1)$):**
   For $\ket{\psi_{k,d}(w)} = \ket{0}\ket{0^{k-1}} + \frac{w}{\sqrt{k-1}}\sum_{i=1}^{d-1}\ket{i}\ket{D_{k-1,\{0^{k-2}i\}}}$, $X_S$ is Fock-diagonal with three nonzero branches and critical point governed by the zero-quadratic quartic
   $$P_{k,d}(w) = 2d(d-1)w^4 - 2d(dk - d - 2k + 1)w^3 - k(k-1)(dk - 2k + 2)w - k^2(k-1)^2 = 0,$$
   which factors at $k=2$ into $(w-1)(d(d-1)w^3 + 2dw^2 + 2dw + 2) = 0$, escapes $\ker(B)$ strictly for all $(d,k)\neq(2,2)$, guarantees $\rho_* > 0$ analytically for all $d,k \ge 2$, and matches unconstrained global BFGS to $10^{-10}$ on $k=3$ ($d=3,4,5$) and $k=4$ ($d=5$).
4. **First-Order Silver-Ratio Phase Transition in the $(k, d)$ Plane:**
   The $\mathrm{O}(d-1)$ condensate strictly beats the 2-mode binomial cat ceiling $J_{\mathrm{cat}}(k,1) = \frac{k^2+1}{2}$ above the sharp critical curve
   $$d_c^*(k) = (1 + \sqrt{2})\,k - (5 + 3\sqrt{2}) + O(k^{-1}),$$
   with integer phase boundary $d_c(k) = 3, 3, 5, 7, 9, 11, 13, 15, 17, 20, 22$ for $k = 2,\dots,12$.

## Five-Layer Verification
- **Layer 1 (`verify_multipartite_bosonic_ppt_balls.py`):** 16/16 AST-pure exact-$\mathbb{Q}/\mathbb{Z}$ checks (`0` float, `0` complex, `0` `ast.Div`).
- **Layer 2 (`lean/MultipartiteBosonicPPTBalls.lean`):** 36 standalone zero-import constructive Lean 4.36.0 theorems (`-DwarningAsError=true`, `0 sorryAx`, `0 Classical.choice`).
- **Layer 3 (`tests/test_adversarial.py`):** Adversarial `pytest` suite verifying matrices, $\mathfrak{su}(1,1)$, $\ker(D)$ condensates, BFGS, and every table decimal.
- **Layer 4 (`scripts/generate_figures.py`):** 3× 300-DPI STIX publication figures.
- **Layer 5 (`paper/main.tex`):** 4-pass `pdflatex + bibtex`, `0` overfull boxes, `0` warnings.
