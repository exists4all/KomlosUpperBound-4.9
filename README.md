# Universal Komlós Discrepancy Bound ($C = 4.993405$)

Lean 4 formalization of a self-contained proof of a universal Komlós discrepancy bound with constant
$$C = \frac{998681}{200000} = 4.993405.$$

## Abstract

For every $d, n \in \mathbb{N}$, every $K > 0$, and every real matrix $A \in \mathbb{R}^{d \times n}$ whose columns have Euclidean norm at most $K$, there exists a signing $\varepsilon \in \{-1, +1\}^n$ such that $\|A\varepsilon\|_\infty < C K$. In particular, every nonzero real matrix satisfies $\operatorname{disc}(A) < 4.993405\,K(A)$.

The argument combines a support-functional sign-recovery theorem for finite ensembles of centrally symmetric convex bodies, a mass-preserving transformation on log-concave densities analyzed via finite differences, a product-cosine initialization reduced to a Gaussian scale mixture, and exact interval-arithmetic scalar bounds over a fixed $160 \times 240$ rational profile.

## Main Formalized Theorems

Located in `Main.lean` (from `Main/Assembly/MatrixTheorem.lean`):
- `komlos_4993405`
- `komlos_4993405_nonneg`

Both theorems depend only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`. All numerical certificates (`Main/Numeric/Cert/`) are checked inside Lean by kernel reduction / interval arithmetic. The proof was discovered through a hybrid agentic workflow using GPT Astra 6.2 and Gemini Hydrogen, with formalization conducted by Gemini Hydrogen and Helium.

## How to Build

Requires [`elan`](https://github.com/leanprover/elan).

```bash
git clone <YOUR_GITHUB_REPO_URL>
cd <YOUR_REPO_NAME>

# Fetch prebuilt Mathlib binaries (avoids compiling Mathlib from source)
MATHLIB_CACHE_GET_URL=https://cache.mathlib.org/mathlib4 lake exe cache get

# Build the project
lake build
