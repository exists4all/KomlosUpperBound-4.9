# Universal Komlós Discrepancy Bound ($C = 4.993405$)

[![Lean CI](https://github.com/exists4all/KomlosUpperBound-4.9/actions/workflows/lean.yml/badge.svg)](https://github.com/exists4all/KomlosUpperBound-4.9/actions/workflows/lean.yml)

Lean 4 formalization of a self-contained proof of a universal Komlós discrepancy bound with constant
$$C = \frac{998681}{200000} = 4.993405.$$

## Abstract

For every $d, n \in \mathbb{N}$, every $K > 0$, and every real matrix $A \in \mathbb{R}^{d \times n}$ whose columns have Euclidean norm at most $K$, there exists a signing $\varepsilon \in \lbrace -1, +1 \rbrace^n$ such that $\lVert A\varepsilon \rVert_\infty < C K$. In particular, every nonzero real matrix satisfies $\mathrm{disc}(A) < 4.993405 K(A)$.

The argument combines a support-functional sign-recovery theorem for finite ensembles of centrally symmetric convex bodies, a mass-preserving transformation on log-concave densities analyzed via finite differences, a product-cosine initialization reduced to a Gaussian scale mixture, and exact interval-arithmetic scalar bounds over a fixed $160 \times 240$ rational profile.

## Main Formalized Theorems

Located in `Main.lean` (from `Main/Assembly/MatrixTheorem.lean`):
- `komlos_4993405`
- `komlos_4993405_nonneg`

Both theorems depend only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`. All numerical certificates (`Main/Numeric/Cert/`) are checked inside Lean by kernel reduction / interval arithmetic. The proof was discovered through a hybrid agentic workflow using GPT Astra 6.2 and Gemini Hydrogen, with formalization conducted by Gemini Hydrogen and Helium.

## How to Build

Requires [`elan`](https://github.com/leanprover/elan).

```bash
git clone https://github.com/exists4all/KomlosUpperBound-4.9.git
cd KomlosUpperBound-4.9

# Fetch prebuilt Mathlib binaries (avoids compiling Mathlib from source)
MATHLIB_CACHE_GET_URL=https://cache.mathlib.org/mathlib4 lake exe cache get

# Build the project (note: takes ~1 hour on a 4-core runner due to certificate checks)
lake build
```

## Repository Layout

- `Main.lean`: Top-level entry point and axiom check for the main theorems.
- `Main/Foundation/`, `Main/Analysis/`: Core finite-difference, log-concavity, and variation lemmas.
- `Main/Profile/`, `Main/Propagation/`, `Main/Recovery/`: Profile operators, intertwining, potentials, and support-functional sign recovery.
- `Main/Init/`: Cosine and Gaussian scale-mixture initialization.
- `Main/Grid/`, `Main/Numeric/`: Interval arithmetic and verified $160 \times 240$ certificate checks.
- `Main/Assembly/MatrixTheorem.lean`: Final matrix discrepancy theorem.
- `miscellaneous/Proof.pdf`: Informal mathematical write-up.
- `miscellaneous/komlos_h160.txt`: Rational profile parameters.
