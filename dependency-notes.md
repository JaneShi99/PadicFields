# Dependency notes

**Working setup, verified 2026-09-19:** Lean and mathlib **4.34.0**, with the
MassFormula compatibility patch in [massformula-lean4-34.patch](massformula-lean4-34.patch).

| Dependency | Repository | Exact version |
| --- | --- | --- |
| Lean | [leanprover/lean4](https://github.com/leanprover/lean4) | `v4.34.0` |
| mathlib | [leanprover-community/mathlib4](https://github.com/leanprover-community/mathlib4) | `v4.34.0` — `5ed2965256430c3649e86755f9576b54eca72435` |
| MassFormula | [0stellensatz/MassFormula](https://github.com/0stellensatz/MassFormula) | `e9c4983120f9c3477c28acd0dd03d38fdad57fec` |

Upstream MassFormula targets Lean/mathlib 4.32.2. The exact MassFormula commit above
is the base of our patch; it replaces the separate `massformula-base.txt`.

## What changed

- `lean-toolchain` selects `leanprover/lean4:v4.34.0`.
- `lakefile.toml` requires MassFormula from its repository at `master`, followed
  by mathlib at `v4.34.0`. Keep mathlib **last** so its shared dependency versions
  take precedence. `lake-manifest.json` locks the actual commits above.
- `PadicFields.lean` now imports `MassFormula` alongside `PadicFields.Basic`.
- The accompanying patch includes **all current MassFormula source edits**,
  including the earlier VS Code edits and the later automated fixes:

| Source file under `MassFormula/` | Compatibility changes |
| --- | --- |
| `EisensteinMonogenic.lean` | Remove the four explicit injectivity arguments from `isIntegral_algebraMap_iff`. |
| `Discriminant.lean` | Remove the same obsolete argument; use `Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := ↥𝒪[K]) Q`. |
| `RootLifting.lean` | Repeat those two fixes; rename `continuous_add_left` to `continuous_const_add`; change `TFAE.out 0 2` to `TFAE.out 1 3`; replace `integerNormalization_map_to_map` with `integerNormalization_spec` and adjust the nonzero proofs. |
| `First.lean` | In `countable_sigma`, use `Polynomial.mem_aroots'` and explicit injectivity of the field algebra map to avoid the typeclass-search timeout. |

## Fresh checkout: restore and build

The current checkout is already patched. On a **fresh checkout**, run from the
PadicFields directory with the saved `lake-manifest.json`:

```bash
lake exe cache get
test "$(git -C .lake/packages/MassFormula rev-parse HEAD)" = e9c4983120f9c3477c28acd0dd03d38fdad57fec &&
git -C .lake/packages/MassFormula apply --check "$PWD/massformula-lean4-34.patch" &&
git -C .lake/packages/MassFormula apply "$PWD/massformula-lean4-34.patch" &&
lake build
```

The chained commands stop if the commit differs or the patch does not apply.
Do not apply the patch twice. After setup, ordinary work only needs `lake build`.
Use `import MassFormula` in any individual Lean file that needs its results.

## Verification and keeping the fix

Both `lake build MassFormula` (8,938 jobs) and `lake build` (8,941 jobs) passed.
`python3 .lake/packages/MassFormula/__check__.py` returned `ok: MassFormula`.
The complete patch was also checked against the unmodified upstream source.
Linter/deprecation warnings remain. The seven intentional `sorry` placeholders
are in the separate `Challenge.lean` specification, excluded from the production
import tree.

Commit these two files, `README.md`, `PadicFields.lean`, `lean-toolchain`,
`lakefile.toml`, and `lake-manifest.json`. Changes inside `.lake/` are ignored
by PadicFields Git; the patch preserves them.

After further verified MassFormula source edits, refresh the patch:
```bash
git -C .lake/packages/MassFormula diff HEAD -- MassFormula/ > massformula-lean4-34.patch
```

A deliberate `lake update` may change the upstream commit and require a new port;
update this note's base commit and the patch together after verifying the build.
A future alternative is to put the fixes in a MassFormula fork, update and verify
that fork's own Lean/mathlib configuration, then pin PadicFields to its commit.
