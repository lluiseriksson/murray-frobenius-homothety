# Complete Resolution of Murray's Conjecture on Homothety of Associative Bilinear Forms on Frobenius and Hopf Algebras

**Author:** Lluis Eriksson  
**Target Conjecture:** Will Murray, *Bilinear Forms on Frobenius Algebras*, Journal of Algebra **293**(1) (2005), 89-101 (`arXiv:1401.6486`), Conjecture 16.

## Overview

This repository accompanies the paper *Complete Resolution of Murray's Conjecture on Homothety of Associative Bilinear Forms on Frobenius and Hopf Algebras* (`paper/main.pdf`), providing five independent verification layers:

1. **Pure-`Init` Lean 4.36.0 formalization (`lean/MurrayFrobenius/`):** 46 audited theorems (`lean/AuditAxioms.lean`, `-DwarningAsError=true`, zero `sorry`/`admit`/`native_decide`, standard axioms subset of `{propext, Quot.sound}`), covering:
   - `CatalanSqrt.lean` (4 audited universal theorems): Segner convolution identity, self-adjointness and square identity of the $\mathbb{Z}[1/2]$ Catalan-binomial square root for all nilpotency indices $L \ge 1$, and abstract unipotent factorization $V^t V = \rho$.
   - `HomothetyCore.lean` (11 audited universal theorems): Murray's Lemmas 2, 4, 6, 12, product transpose law $(\ell_a \rho_b)^t = \ell_b \rho_{\sigma(a)}$, $(\sigma')^n = \mathrm{Id}$, exact $B$-self-adjointness $T^t = T$, Maschke intertwining $\sigma' W = W \sigma$, and $\mathfrak{m}$-adic filtration unipotent closure.
   - `Certificates.lean` (2 universal symbolic/arithmetic theorems + 29 finite-matrix/algebra kernel certificates): universal 4-parameter symbolic homothety for Murray's Example 17, irrationality of $\sqrt{2}$ ($\mathbb{Q}[C_2]$ obstruction), and exact kernel `rfl` certificates for $A_6(-1)$, $H_2(-1)$, $Q_2$, $Q_3$, char-2 $n \in \{1, 2\}$, and char-3 $M_3$ / rank jump $16 \ne 20$.
2. **Zero-float exact verification (`verify/verify_zero_float.py`):** AST `(0, 0, 0)` exact arithmetic over $\mathbb{Z}$, $\mathbb{Q}$, $\mathbb{F}_p$, and $\mathbb{Q}[\omega]/(\Phi_n)$, including the unrestricted 5-symbol Example 17 norm, direct symbolic equality with the printed closed-form matrix $V$, full $6 \times 6$ cyclotomic Gram matrices for $A_6(\omega)$, the strictly non-local characteristic-2 $n=1$ counterexample on $A_6(1)$, and exact $H_n(\omega)$ checks.
3. **50-digit `mpmath` verification (`verify/hp_check.py`):** Selected non-rational complex specializations (`HP_ALL_PASS`, residuals asserted $< 10^{-45}$ at 50-digit precision before JSON float serialization).
4. **Adversarial test suite (`tests/test_adversarial.py`):** 9 tests run with `pytest -W error`, including full basis-level coproduct, counit, antipode, and right-integral verification on $H_2(-1)$ and fixed rational Example 17 samples.
5. **Selected TeX-to-ledger parity (`verify/check_tex_parity.py`) & LF checksum manifest (`SHA256SUMS`).**

## Reproduction

```bash
pip install -r requirements.txt
sha256sum --check SHA256SUMS
python3 verify/verify_zero_float.py
python3 verify/hp_check.py
pytest -W error -v
python3 verify/check_tex_parity.py
cd lean && lake build && lake env lean AuditAxioms.lean
```

## License

MIT License (see `LICENSE`).
