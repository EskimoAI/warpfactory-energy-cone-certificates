# Exact Energy-Condition Certificates & `WarpFactory` Causal-Cone Audit

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24772630.svg)](https://doi.org/10.5281/zenodo.24772630)

Companion `Lean 4.36.0` formal proofs and NumPy verification script for:

> **Fixing an Unoriented Causal-Cone Sign Bug and Off-Axis Cherenkov Blind Spots in Numerical Warp-Drive Energy Condition Evaluators**  
> **Robin Anawak** — *Eskimo AI, Iqaluit, Nunavut, Canada*  
> *(Developed and verified with the assistance of Gemini 4 Carbon.)*

---

## Repository Contents

| File | Description |
| :--- | :--- |
| `EskimoAI_2026_WarpFactory_Energy_Condition_Certificates.tex` / `.pdf` | Full LaTeX source and compiled PDF technical note (`arXiv` / *Classical and Quantum Gravity* format). |
| `EnergyConditionCertificates.lean` | Standalone `Lean 4.36.0` formal verification of all 5 theorems (`0` external dependencies, `0` `sorry`s, `0` warnings). |
| `reproduce_warpfactory_audit.py` | Minimal single-file Python (`numpy`-only) script reproducing the `WarpFactory` unoriented `DEC` false positive (`+1.0` on `diag(-1,0,0,0)`), the `100`-ray Fibonacci Cherenkov blind spot, and the `497x` closed-form speedup benchmark across `5,000` random tensors. |

---

## Quick Verification (`< 2 seconds`)

```bash
# 1. Machine-check all 5 theorems in Lean 4.36.0 (zero external packages needed)
lean EnergyConditionCertificates.lean

# 2. Run the numerical reproduction and benchmark suite (requires only numpy)
python3 reproduce_warpfactory_audit.py

# 3. Recompile PDF from LaTeX source
pdflatex EskimoAI_2026_WarpFactory_Energy_Condition_Certificates.tex
pdflatex EskimoAI_2026_WarpFactory_Energy_Condition_Certificates.tex
```
