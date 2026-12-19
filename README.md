# Universal Enveloping Triassociative Algebras and the PBW Theorem for Lie Trialgebras

Complete, unconditional resolution of the $\mathbf{TriLie} \to \mathbf{TriAss}$ PBW conjecture
of Bagherzadeh, Bremner, and Madariaga (*Journal of Algebra* 486, 2017; `arXiv:1611.01214v1`).

For every right Lie trialgebra $L$ over any field $\mathbb{F}$ of arbitrary characteristic
(including characteristics $2$ and $3$), in arbitrary dimension (finite or infinite), setting
$\mathfrak{g} = (L, [-,-])$, $J = \langle [x,y] - \{x,y\} : x,y \in L \rangle_{\mathrm{Lie}}$,
and $\overline{\mathfrak{g}} = \mathfrak{g}/J$, we prove an explicit triassociative algebra
isomorphism:

$$U_{\mathbf{TriAss}}(L) \cong U(\mathfrak{g})^+ \otimes_{\mathbb{F}} U(\overline{\mathfrak{g}}).$$

Corollaries:
- Injectivity of the unit map $\eta_L : L \hookrightarrow U_{\mathbf{TriAss}}(L)$ over every field (and over any commutative ring for which $L$ is free), and an explicit PBW basis over every field (and over any commutative ring for which both $L$ and $L/J$ are free).
- Exact multilinear dimension formula $\dim_{\mathbb{F}} \mathrm{TriLie}(n) = (2^n - 1)(n - 1)!$ for all $n \ge 1$ over every field, with EGF $\ln((1-t)/(1-2t))$.
- Symmetric left-trialgebra statement via opposite algebras.

Note: The companion $\mathbf{PostLie} \to \mathbf{TriDend}$ conjecture of the same paper was
resolved by Dotsenko (`arXiv:1903.04435`) and Gubarev.

## Verification layers

1. **Analytical proofs** in `paper/main.tex` (`paper/main.pdf`).
2. **Exact zero-float verification** (`verify_zero_float.py`, `results/verify_zero_float.json`).
3. **60-digit analytic check** (`hp_check.py`, `results/hp_check.json`).
4. **Unit tests** (`pytest -W error -v`).
5. **Pure-`Init` Lean 4.36.0 formalization** (`lean/TriLiePBW/`, `lean/AuditAxioms.lean`, `leanchecker --fresh TriLiePBW`, all 38 audited declarations within `{propext, Quot.sound}`).
6. **Paper/artifact parity** (`check_tex_parity.py`) and LF `SHA256SUMS`.

## Reproduction

```bash
python verify_zero_float.py
python hp_check.py
pytest -W error -v
python check_tex_parity.py
cd lean && lake build && lake env lean AuditAxioms.lean && lake env leanchecker --fresh TriLiePBW
sha256sum -c SHA256SUMS
```

Author: Lluis Eriksson (MIT License).
