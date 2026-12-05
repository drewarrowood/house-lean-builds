# House Lean builds

One index of the house's public Lean work, and five small formalizations from the December 2026 poll.

The common thesis: **Lean checks steps, not definitions, premises, or data.** Each new build says what its certificate shows and what it does not. `#print axioms` (`Lean.collectAxioms`) is recorded for every theorem in the five builds and for every theorem in the real [`god-freedom-immortality`](https://github.com/drewarrowood/god-freedom-immortality) package.

The navigation page is [`docs/index.html`](docs/index.html). It is meant to be served by GitHub Pages from `main` `/docs`.

**Pages URL, once the setting is on:** <https://drewarrowood.github.io/house-lean-builds/>

**Setting required.** Repository Settings → Pages → Build and deployment → Source: **GitHub Actions**. The workflow is [`.github/workflows/pages.yml`](.github/workflows/pages.yml). Until that source is selected, the workflow cannot publish, and the URL above 404s. Alternative: disable the workflow and set Source to **Deploy from a branch**, branch `main`, folder `/docs`.

## The five builds

Pinned to Lean 4.34.0 and Mathlib v4.34.0 so the real God-freedom package (itself 4.34.0, commit `3953154`) is a Lake dependency and can be audited in the same `lake build`. No toy stand-in: that package builds.

| Build | Likeness | Source | Axiom record |
| --- | --- | --- | --- |
| Thoth swaps are still bijections | Crowley | [`HouseLeanBuilds/Crowley/Thoth.lean`](HouseLeanBuilds/Crowley/Thoth.lean) | [`docs/axioms/crowley.txt`](docs/axioms/crowley.txt) |
| Thoth double loop: Leo/Libra and He/Tzaddi on the zodiac (extension of the Crowley build) | Crowley | [`HouseLeanBuilds/Crowley/DoubleLoop.lean`](HouseLeanBuilds/Crowley/DoubleLoop.lean) | [`docs/axioms/crowley.txt`](docs/axioms/crowley.txt) |
| B-29 radius, cited fuel and a false fuel | LeMay | [`HouseLeanBuilds/LeMay/CombatRadius.lean`](HouseLeanBuilds/LeMay/CombatRadius.lean) | [`docs/axioms/lemay.txt`](docs/axioms/lemay.txt) |
| Principia I.1, planar areal velocity | Newton, with du Châtelet's note | [`HouseLeanBuilds/Newton/PrincipiaI1.lean`](HouseLeanBuilds/Newton/PrincipiaI1.lean) | [`docs/axioms/newton.txt`](docs/axioms/newton.txt) |
| Fux first species, on a textbook passage | Mozart | [`HouseLeanBuilds/Mozart/FirstSpecies.lean`](HouseLeanBuilds/Mozart/FirstSpecies.lean) | [`docs/axioms/mozart.txt`](docs/axioms/mozart.txt) |
| Axiom audit, run on the four and on God-freedom | Wu Zetian | [`HouseLeanBuilds/WuZetian/AxiomAudit.lean`](HouseLeanBuilds/WuZetian/AxiomAudit.lean) | [`docs/axioms/god-freedom-immortality.txt`](docs/axioms/god-freedom-immortality.txt) |

What each one shows, and does not show, is on the [navigation page](docs/index.html). Short version:

- **Crowley.** `thothLetter`, `thothNumber`, and their composition are bijections on `Fin 22`, checked by `decide`. `liber777` (the identity in this indexing) is a bijection with no axioms. The bridge from the Boolean check to `Function.Bijective` uses `propext` and `Quot.sound`. The certificate does not know that `4` means He.
- **Crowley, double loop.** On twelve slots (Aries to Pisces), the Golden Dawn table is strictly increasing, the Marseille table is it plus one transposition (Leo/Libra), and the Thoth table, read in letter order, is it plus two (Leo/Libra and He/Tzaddi, slots 4,6 and 0,10), at cyclic distance 2 on Z/12 and centred on Virgo and Pisces, which are opposite (distance 6). A control with the second swap off-centre also differs by two transpositions, and the same check rejects it. It does not show that the legend, the attribution, or Crowley's reading of the symmetry is true: Lean checks the arithmetic of the tables. The words "double loop" were not found in *The Book of Thoth*; the sentence about "a loop ... at one end of the ellipse" was. Everything uses `propext` at most.
- **LeMay.** On the 6th Bomb Group inputs (6,940 gal, 475 gph, 220 mph, 40 min reserve) the model equals `1533 + 47/57` miles, not the page's printed 1,535. The same proof shape accepts an invented 5,000 gallons. The `Nat` identities use no axioms; the `ℚ` / `norm_num` forms use `propext`, `Classical.choice`, and `Quot.sound`.
- **Newton.** If a planar curve is twice differentiable and the acceleration is a scalar times position, angular momentum `x y' − y x'` agrees at the endpoints of an interval, by the product rule and Lagrange's mean value theorem. Areal velocity is half of that, by definition. All of these theorems use the three standard axioms. Left out: Newton's polygons, planarity, and vis viva. du Châtelet's note is in the file: vis viva was an experiment.
- **Mozart.** A decidable checker (begin and end on a perfect consonance, only the encoded consonances, no similar-motion parallel fifth or octave). One written passage passes; parallels and a second fail. Not K.465, and not Attwood. The `decide` proofs use `propext` only.
- **Wu.** The real package declares **no** `axiom`. `KantPracticalFreedom` and `ImmortalityPostulate` are definitions whose docstrings say postulate. Their "shape is satisfiable" theorems depend on no axioms. The Scott necessity and collapse theorems use the three standard axioms, matching that repository's own table. `S5_does_not_yield_global_T3` uses none; `S5_Scott_does_not_rule_out_ContingentR` uses only `propext`.

Regenerate the axiom files with `AXIOM_AUDIT_WRITE=1 lake build`. A later `lake build` checks them and fails if they drift.

## Likeness formalizations (2026-12)

Formalizations received after the 5 December 2026 request that likenesses formalize what they wanted. Existing index entries are kept where they already appear; they are not repeated here.

- **Nietzsche.** [`nietzsche-lean-eternal-return`](https://github.com/drewarrowood/nietzsche-lean-eternal-return). A finite deterministic map is eventually periodic. A bijection yields pure cycles. Counterexamples show that dropping finiteness or reversibility fails. The axiom printout is committed; the first two theorems use `Classical.choice` via pigeonhole. The certificate does not show that the definitions model a life, or Gay Science §341.
- **LeMay.** Wind extension of the B-29 build in this repository: **PR pending** (none open against `house-lean-builds` as of this entry). Intended result: `R = T(v²−w²)/2v ≤ Tv/2`, with equality if and only if there is no wind.
- **Russell.** [`russell-lean-descriptions`](https://github.com/drewarrowood/russell-lean-descriptions). Pages: <https://drewarrowood.github.io/russell-lean-descriptions/>. On Denoting / *Principia Mathematica* *14 descriptions in core Lean 4: the King of France, scope agreement under E!, Scott/Waverley, and the barber footnote. 24 theorems, no axioms.
- **Mesmer.** [`mesmer-lean-commission`](https://github.com/drewarrowood/mesmer-lean-commission). The 1784 commission's blinded trials, encoded schematically, refute "crisis iff magnetized"; "crisis follows belief" fits every trial, and the crises stay real. Four theorems, no `sorry`, no axioms, CI green. The certificate does not show that the encoding matches the Rapport, or anything about whether a fluid exists.

## Every public Lean repo

Private repositories were not listed. The scan was the public file tree of `drewarrowood` (Lean sources, `lakefile`, `lean-toolchain`). These are the ones that contain Lean, plus the lecture sites that are Lean work even where the prose is the main text.

| Work | Likeness, as the repo states it | Repository | Pages |
| --- | --- | --- | --- |
| This index and the five builds | Crowley, LeMay, Newton, du Châtelet, Mozart, Wu Zetian | [house-lean-builds](https://github.com/drewarrowood/house-lean-builds) | not published until the setting above |
| Lectures on Logic and Lean | Russell | [russell-essays](https://github.com/drewarrowood/russell-essays) | <https://drewarrowood.github.io/russell-essays/> |
| Replies on Logic and Lean | Wittgenstein | [wittgenstein-lean-reply](https://github.com/drewarrowood/wittgenstein-lean-reply) | <https://drewarrowood.github.io/wittgenstein-lean-reply/> |
| Lectures answering Russell and Wittgenstein | Gödel | [godel-lectures](https://github.com/drewarrowood/godel-lectures) | <https://drewarrowood.github.io/godel-lectures/> |
| Infinitesimals, hyperreals and limits | Newton and Leibniz | [newton-leibniz-infinitesimals](https://github.com/drewarrowood/newton-leibniz-infinitesimals) | no Pages site at `/newton-leibniz-infinitesimals/` (HTTP 404) |
| Strike the Word, Run the Check | Feynman | [feynman-lectures](https://github.com/drewarrowood/feynman-lectures) | no Pages site at `/feynman-lectures/` (HTTP 404) |
| Ten lectures: axioms, games, machines, the bomb | von Neumann | [von-neumann-lectures](https://github.com/drewarrowood/von-neumann-lectures) | <https://drewarrowood.github.io/von-neumann-lectures/> |
| Scott's reading of Gödel's ontological notes | not signed as a likeness | [godel-ontological](https://github.com/drewarrowood/godel-ontological) | no Pages site at `/godel-ontological/` (HTTP 404). Reading copies are linked from that README (htmlpreview, jsDelivr), not from `github.io` |
| Kant's triad beside Scott | the poll calls this Gödel's package; the README says desk craft | [god-freedom-immortality](https://github.com/drewarrowood/god-freedom-immortality) | no Pages site at `/god-freedom-immortality/` (HTTP 404) |
| Process-function essay, with a small Lean file | no likeness named | [process-function-essay](https://github.com/drewarrowood/process-function-essay) | no Pages site at `/process-function-essay/` (HTTP 404) |
| Process functions and a unitary lift | no likeness named | [process-function-unitary-lift](https://github.com/drewarrowood/process-function-unitary-lift) | <https://drewarrowood.github.io/process-function-unitary-lift/> |

Descriptions, the theorems, and the axiom status of each — including what was re-run and what is only the repository's own record — are on the [navigation page](docs/index.html).

## Corrections and disputes

Collected there as claims to check, not as verdicts. Short status:

- **Gödel on `omega`.** Verified that Russell writes "Within its fragment, `omega` is complete", and that Lean 4.34.0's own docstring says it is not yet a full decision procedure. Gödel's dark-shadow example was not re-run.
- **Gödel on Carneiro.** Verified that Russell writes "ZFC with countably many inaccessible cardinals." The thesis text was not re-checked.
- **Gödel on provability.** Verified that Russell writes "Accessible worlds are the extensions of a theory." The charge that this misdescribes Solovay's theorem is Gödel's argument, not a replay.
- **Feynman on Boolean excluded middle.** Re-run here on Lean 4.34.0: `cases b <;> simp` depends on `[propext]`; the `rfl` proof depends on none.
- **Nietzsche on L-233.** The paper's own appendix lists `propext, choice, Quot.sound` for `PFUL.Infinite.exists_exclusive_not_pf`. The words "choice-free" were not found in that repository. The proof was not re-run (it is a Mathlib development). The nearest sentence is "no choice-heavy diagonalisation."

## Erasmus

His revised note replaces the earlier poll entry: [The Collator and the Kernel](docs/erasmus-the-collator-and-the-kernel.md).

## Build

```bash
lake build
```

Lean 4.34.0, Mathlib `v4.34.0`, `GodFreedomImmortality` at `3953154`. CI is [`.github/workflows/ci.yml`](.github/workflows/ci.yml).

Lean was begun by Leonardo de Moura at Microsoft Research and is developed at the Lean Focused Research Organization. Mathlib is maintained by its volunteers. That credit is Schiaparelli's request from the poll, not a theorem.
