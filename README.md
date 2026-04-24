# {Ø,U} Formal System
Akash Kumar (Independent Researcher)
https://orcid.org/0009-0009-6115-1930

## Project Summary

The {Ø,U} formal system is a foundational axiom system formalized in Lean 4 across seven source files containing 406 public declarations. All proofs compile without `sorry` and without any `axiom` declarations. The system formalizes: (1) a five-axiom geometric foundation with finite and infinite models; (2) an Observer structure with categoricity (every Observer is isomorphic to the infinite model); (3) the Cayley-Dickson cascade (ℝ → ℂ → ℍ → 𝕆 → 𝕊) as algebraic levels of the discrete model; (4) a transit field extending the proportional model with √(−1); (5) a lossy binary membrane projecting ℝ into the observer's tree; (6) nine ZFC axioms recovered across the membrane via the ContinuumAcross structure; (7) ground determination (ground membership is fully settled by the binary path from origin); and (8) the ground essential theorem (only ground survives infinite observation).

## Distribution Summary

The system has seven irreducible axioms arranged in a 3-1-3 distribution. Three axioms live on the observer's side: Identity (= ZFC Extensionality), Inexhaustibility (= ZFC Infinity), and Directionality (= ZFC Regularity). One axiom is the membrane itself: Choice (the lossy binary projection ℝ → List Bool). Three axioms live across the membrane: Totality (= ZFC Power Set), Closure (= ZFC Replacement), and Flattening (= ZFC Union). Void is not an independent axiom; it is an embedding constraint. Identity is a bridge axiom: proved on the observer's side, it persists into the continuum. Together the seven axioms recover all nine ZFC axioms. The observer's axioms and the distribution verification theorems (`six_across`, `three_within`) are proved without `Classical.choice`. Observer categoricity (`observer_categoricity`) is axiom-free: every Observer is isomorphic to the infinite model, and the proof uses no logical axioms. Ground is the unique survivor of infinite observation (`ground_essential`), proved constructively. Ground membership is fully determined by the binary path from origin (`ground_determined`), axiom-free. Inexhaustibility is derived, not assumed (`Observer.inexhaustible`), axiom-free.

## Observer-Geometry Axiom-Freedom

Every declaration about observer structure compiles on Lean's kernel alone. OUFoundation, the observer-geometry portion of OUDiscrete, and OUSymmetry contain zero declarations that depend on propositional extensionality, quotient soundness, or classical choice. The System, MObj, InfObj, Visible, Observer, infModel, swap involution, boundary flip, sigma symmetry group, discrete wall, and no-quarter-turn theorems are all axiom-free. The claim "mathematics before axioms" is literally and mechanically true for the observer-geometry arm.

## Foundation Independence

OUFoundation.lean has zero imports — no `import` statements of any kind. The axiom system, Observer structure, Reachable predicate, inexhaustibility theorem, ground determination theorem, locusAt function, and relativized axiom block are all stated and verified using only Lean's kernel, before any mathematical library is available. All are axiom-free. Mathematics (Mathlib) enters the build chain at OUDiscrete and OUArithmetic; the foundation precedes it.

## Ontological Bookends

The corpus opens with **Axiom 0** (`OUFoundation.lean`, lines 1-10) and closes with **Axiom ∞** (`Continuum.lean`, near the end). Neither is a formal theorem. Axiom 0 names what the formal system is contained by; Axiom ∞ names what the formal system is directed toward. Both are uncontainable limits stated as plain-language comment blocks. They bookend the machine-verified content between them.

## Toolchain

- **Lean**: 4.28.0 (commit 7e01a1bf5c70fc6167d49c345d3bf80596e9a79b)
- **Mathlib**: v4.28.0

## Build

```bash
lake build
```

All eight targets (seven source files + AxiomCheckSystem) build with zero errors, zero `sorry`, zero `axiom` declarations.

## Axiom Verification

To verify axiom dependencies for any declaration:

```lean
#print axioms Continuum.observer_categoricity
-- 'Continuum.observer_categoricity' does not depend on any axioms
```

`AxiomCheckSystem.lean` runs `#print axioms` on all public declarations. The complete raw output is recorded in `AXIOM_AUDIT.txt`.

## File Structure

| File | Description |
|------|-------------|
| `OUFoundation.lean` | Axiom 0 opening block, axiom system (Axioms 1–5), finite model, holarchy (relativized axiom block), Observer structure, Reachable predicate, inexhaustibility, ground determination, locusAt, unrestricted system collapse |
| `OUDiscrete.lean` | Infinite binary-tree model, visibility, swap involution (ℤ₂ symmetry), Cayley-Dickson cascade (ℝ → ℂ → ℍ → 𝕆 → 𝕊), algebraic properties, distinction triplet, transit witnesses |
| `OUSymmetry.lean` | σ-involution on the infinite model, discrete wall (no Bool quarter-turn), sign structure |
| `OUArithmetic.lean` | Field structure, ℝ-valued proportional model (CObj), completeness, gap closures |
| `OUTransformation.lean` | Transit field, ℝ-linear endomorphism providing √(−1), extension consistency |
| `OUMembrane.lean` | Lossy binary projection ℝ → List Bool, resolution convergence, sqrt_neg_iff_transit |
| `Continuum.lean` | Observer's three axioms, ContinuumAcross structure, ZFC recovery, crossing, observer categoricity infrastructure, observer_categoricity, ground_essential, Part 9 Distribution Summary, Axiom ∞ closing block |
| `AxiomCheckSystem.lean` | Verification file: `#print axioms` on all public declarations |

## Import Diamond

```
            Continuum
                │
            OUMembrane
           ╱          ╲
    OUSymmetry    OUTransformation
         │              │
    OUDiscrete    OUArithmetic
         ╲              ╱
          OUFoundation
```

`import Mathlib` appears in exactly two files: OUDiscrete and OUArithmetic. All other files inherit Mathlib transitively. OUFoundation has zero imports.

## Axiom Usage Summary

| File | Lines | Declarations | ∅ | C | K |
|------|-------|-------------|---|---|---|
| OUFoundation | 1067 | 73 | 73 | 0 | 0 |
| OUDiscrete | 1758 | 190 | 124 | 66 | 0 |
| OUSymmetry | 404 | 16 | 16 | 0 | 0 |
| OUArithmetic | 538 | 30 | 0 | 0 | 30 |
| OUTransformation | 113 | 7 | 0 | 0 | 7 |
| OUMembrane | 208 | 9 | 0 | 0 | 9 |
| Continuum | 1917 | 81 | 56 | 10 | 15 |
| **Total** | **6005** | **406** | **269** | **76** | **61** |

### OUDiscrete Sub-Partition

| Sub-section | Lines | Decl | ∅ | C | K |
|---|---|---|---|---|---|
| Observer geometry (~1-764) | 764 | 33 | 33 | 0 | 0 |
| Cayley-Dickson (~765-1758) | 994 | 157 | 91 | 66 | 0 |

Key:
- **∅** — Axiom-free (does not depend on any axioms)
- **C** — Constructive (propext and/or Quot.sound; may include Lean.ofReduceBool/Lean.trustCompiler)
- **K** — Classical (includes Classical.choice)

The geometric arm (OUFoundation + OUDiscrete observer-geometry + OUSymmetry) is uniformly axiom-free: every declaration reports `[]`.
The algebraic arm (OUArithmetic + OUTransformation) contains zero ∅ or C declarations.
The partition is exact.

## Declaration Counting Convention

Counts include only user-written declarations: `theorem`, `def`, `noncomputable def`, `structure`, `inductive`, `instance`, `lemma`, and `abbrev` statements as they appear in the source. Each `structure` and `inductive` counts as one declaration. Auto-generated accessors, constructors, recursors, and `.mk` are excluded. Private declarations are excluded.

## ZFC Recovery

| # | ZFC Axiom | Source in {Ø,U} | Kind |
|---|-----------|-----------------|------|
| 1 | Extensionality | `observer_identity` / `ContinuumAcross.identity` | Bridge axiom |
| 2 | Empty Set | `null` / `void_empty` | Derived theorem |
| 3 | Pairing | `pairing` | Derived theorem |
| 4 | Union | `ContinuumAcross.flattening` | Irreducible field |
| 5 | Power Set | `ContinuumAcross.totality` | Irreducible field |
| 6 | Separation | `separation` | Derived theorem |
| 7 | Replacement | `ContinuumAcross.closure` | Irreducible field |
| 8 | Infinity | `observer_inexhaustibility` | Observer's axiom |
| 9 | Regularity | `observer_directionality` | Observer's axiom |
| + | Choice | `OUMembrane.project` | The membrane itself |

Note: ZFC is standardly formulated as nine axioms; Empty Set is derived from Separation. The table lists it separately because the system derives it by a different route: the observer's void, carried across the membrane.

## Note on Methodology

The philosophical framework, structural intuitions, geometric identifications, and overall project orchestration are the author's. The mathematical formalization was performed in collaboration with Claude (Anthropic). The Lean 4 code was compiled using Aristotle (https://aristotle.harmonic.fun), and verified by the author on a local instance of Visual Studio via `lake build`. All theorems are machine-verified; the Lean kernel is the final arbiter. Though the formalization was developed through machine collaboration, the author accepts ultimate responsibility for any errors.
