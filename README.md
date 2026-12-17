# Archimedean Spin Locks, Double-Even Clifford Windows, and $\mathbb{Q}(\sqrt{-7})$ Bianchi Torsion Realizations of $\mathrm{O}_4^+(\mathbb{F}_\ell)$ Groups over $\mathbb{Q}$

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25321694.svg)](https://doi.org/10.5281/zenodo.25321694)

**Author:** Moonz Li ([ORCID: 0009-0000-6174-6349](https://orcid.org/0009-0000-6174-6349))  
**Permanent Zenodo Archive:** [https://doi.org/10.5281/zenodo.25321694](https://doi.org/10.5281/zenodo.25321694)

This repository contains the AMS-LaTeX manuscript, the standalone zero-dependency Python 3.9+ deterministic verification suite (`verify_all.py`), the zero-`sorry` Lean 4 kernel micro-formalization (`lean4/BianchiAsaiCore.lean`), and the precomputed JSON verification certificates (`results/verification_certificates.json`).

## Main Verified Results

1. **$\mathbb{P}^1(\mathbb{F}_\ell)$ Permutation Double-Cover Blindness & $\mathrm{SO}_8^+(\mathbb{F}_\ell)$ Spinor-Norm Spectroscopy (`Theorem 1.1`):**
   - Proves and verifies that under $\mathrm{PSL}_2(\mathbb{F}_\ell) \hookrightarrow A_{\ell+1}$, every involution is a product of $m_\ell = (\ell - (-1)^{(\ell-1)/2})/2$ disjoint transpositions and lifts to order $2$ in $2.A_{\ell+1}^+$ (rather than order $4$ in $\mathrm{SL}_2(\mathbb{F}_\ell)$) for all primes $\ell \equiv \pm 1 \pmod 8$.
   - Verifies via Zassenhaus-Cayley conjugation and Cartan-Dieudonn\'e reflection factorization across $5 \le \ell \le 43$ that untwisted weight-2 K3 motives ($(p_-,q_-)=(1,3)$) hit a $50\%$ spin-lifting ceiling ($6/12$ primes, $\ell \equiv 1 \pmod 4$), whereas double-even weight-8 sub-motives ($(p_-,q_-)=(2,2)$) pass universally ($12/12$ primes).
2. **Live Extraction of Five Pure $\mathbb{Q}(\sqrt{-7})$ Bianchi Torsion Eigenpackets & Unconditional $\mathrm{O}_4^+(\mathbb{F}_\ell)$ Realizations over $\mathbb{Q}$ (`Theorem 1.2`):**
   - Computes tree-gauged group cohomology and Euclidean Hecke operators on Fine's 4-relator presentation of $\mathrm{PSL}_2(\mathcal{O}_{-7})$ ($\mathcal{O}_{-7} = \mathbb{Z}[\omega]$), isolating 5 pure non-Eisenstein mod-$\ell$ torsion packets at $\ell \in \{23, 29\}$ (four at rational-cusp-free split levels $\Gamma_0(\mathfrak{p}_{463})$, $\Gamma_0(\mathfrak{p}_{571})$, $\Gamma_0(\mathfrak{p}_{827})$, plus an asymmetric conjugate pair at inert level $\Gamma_0((31))$).
   - Applies Scholze's torsion representation theorem, Dickson's subgroup classification, and Goursat's lemma ($\mathcal{I}_{\mathrm{PCSD}}(\mathfrak{p}_2) \not\equiv 0 \pmod{\ell}$) to the twisted Asai representation $R_f = \varepsilon_\ell^{-1} \otimes \mathrm{As}^+(\bar{\rho}_f)$, realizing the full split orthogonal groups $\mathrm{O}_4^+(\mathbb{F}_{23})$ (order `294,953,472`) and $\mathrm{O}_4^+(\mathbb{F}_{29})$ (order `1,186,819,200`) over $\mathbb{Q}$ and their commutator-wreath subgroups $(\mathrm{SL}_2(\mathbb{F}_\ell) \circ_{-I} \mathrm{SL}_2(\mathbb{F}_\ell)) \rtimes C_2$ over $\mathbb{Q}(\sqrt{161})$ and $\mathbb{Q}(\sqrt{29})$.
3. **3D Odd-Power Norm-Nebentypus Determinant Law & $\mathrm{GO}_4^+(\mathbb{F}_\ell)$ Central-Sign Stripping (`Theorems 1.3 & 1.4`):**
   - Verifies $N_{K/\mathbb{Q}}(-1) = +1$ and twisted cohomology $\dim H^1(\Gamma_0((23)), \chi_{\mathrm{norm}}^{-1}) = 10$ in char $0$ and char $23$, realizing $\mathrm{SL}_2(\mathbb{F}_{23})$ directly over $\mathbb{Q}(\sqrt{-7})$.
   - Verifies $1,000 / 1,000$ exact central-sign recoveries $\epsilon A \in \mathrm{SL}_2(\mathbb{F}_\ell)$ via isotropic subspace restriction on $\mathrm{GO}_4^+(\mathbb{F}_\ell)$ across $\ell \in \{17, 23, 29, 31\}$.

## Quick Reproduction

Requires **only Python 3.9+** (standard library only; zero `pip` packages needed):

```bash
python3 verify_all.py
```

All four theorem suites complete deterministically in ~23 seconds and regenerate `results/verification_certificates.json`.

To kernel-check the Lean 4 micro-formalization (requires Lean 4, zero Mathlib dependency):

```bash
lean lean4/BianchiAsaiCore.lean
```

## Repository Structure

- `verify_all.py` — Standalone deterministic Python 3.9+ verification suite.
- `lean4/BianchiAsaiCore.lean` — Zero-dependency, zero-`sorry` Lean 4 `rfl` formalization of Fine's 4 relators in $\mathrm{SL}_2(\mathcal{O}_{-7})$, $N_{K/\mathbb{Q}}(-1) = 1$, Asai $-P_{\mathrm{swap}}$ isometry on $Q_4$, and $\mathcal{I}_{\mathrm{PCSD}}(\mathfrak{p}_2) \neq 0$.
- `results/verification_certificates.json` — Deterministic output certificates.
- `paper/paper_C1_bianchi_torsion_asai_galois.tex` — AMS-LaTeX manuscript source.
- `paper/paper_C1_bianchi_torsion_asai_galois.pdf` — Compiled PDF manuscript.
- `paper/references.bib` — Primary-source-verified BibTeX database.

## License & Generative AI Disclosure

Code is licensed under the MIT License (`LICENSE`); manuscript and documentation metadata are archived under CC-BY-4.0 (`.zenodo.json`). See Section *"Data Availability and Generative AI Disclosure"* of the manuscript for the full computational and generative AI disclosure statement.
