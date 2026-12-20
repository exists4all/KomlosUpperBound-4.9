# Komlós Upper Bound (Lean 4 Formalization)

Formalization of the Komlós conjecture upper bound in Lean 4 (`komlos_4993405`, `komlos_4993405_nonneg`).

## Prerequisites

- [`elan`](https://github.com/leanprover/elan) (Lean version manager)

## How to Build

```bash
git clone <YOUR_GITHUB_REPO_URL>
cd <YOUR_REPO_NAME>

# Fetch prebuilt Mathlib binaries (avoids compiling Mathlib from source)
MATHLIB_CACHE_GET_URL=https://cache.mathlib.org/mathlib4 lake exe cache get

# Build the project
lake build
```

## Project Structure

- `Main.lean`: Top-level entry point and main theorem statements.
- `Main/Analysis/`: Core analytical lemmas.
- `Main/Numeric/Cert/`: Interval arithmetic and verified certificate data (`PsiCache`, `ZCols`).
- `Main/Assembly/MatrixTheorem.lean`: Main theorem assembly.
- `scripts/`: Python scripts used to generate the certificate `.lean` files (all generated Lean files are already committed, so Python is not needed to build).
