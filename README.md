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
| B-29 radius: cited fuel, a false fuel, and a steady along-track wind | LeMay | [`HouseLeanBuilds/LeMay/CombatRadius.lean`](HouseLeanBuilds/LeMay/CombatRadius.lean), [`HouseLeanBuilds/LeMay/Wind.lean`](HouseLeanBuilds/LeMay/Wind.lean) | [`docs/axioms/lemay.txt`](docs/axioms/lemay.txt) |
| Principia I.1, planar areal velocity | Newton, with du Châtelet's note | [`HouseLeanBuilds/Newton/PrincipiaI1.lean`](HouseLeanBuilds/Newton/PrincipiaI1.lean) | [`docs/axioms/newton.txt`](docs/axioms/newton.txt) |
| Fux first species, on a textbook passage | Mozart | [`HouseLeanBuilds/Mozart/FirstSpecies.lean`](HouseLeanBuilds/Mozart/FirstSpecies.lean) | [`docs/axioms/mozart.txt`](docs/axioms/mozart.txt) |
| Axiom audit, run on the four and on God-freedom | Wu Zetian | [`HouseLeanBuilds/WuZetian/AxiomAudit.lean`](HouseLeanBuilds/WuZetian/AxiomAudit.lean) | [`docs/axioms/god-freedom-immortality.txt`](docs/axioms/god-freedom-immortality.txt) |

What each one shows, and does not show, is on the [navigation page](docs/index.html). Short version:

- **Crowley.** `thothLetter`, `thothNumber`, and their composition are bijections on `Fin 22`, checked by `decide`. `liber777` (the identity in this indexing) is a bijection with no axioms. The bridge from the Boolean check to `Function.Bijective` uses `propext` and `Quot.sound`. The certificate does not know that `4` means He.
- **LeMay.** On the 6th Bomb Group inputs (6,940 gal, 475 gph, 220 mph, 40 min reserve) the model equals `1533 + 47/57` miles, not the page's printed 1,535. The same proof shape accepts an invented 5,000 gallons. The `Nat` identities use no axioms; the `ℚ` proofs use `propext`, `Classical.choice`, and `Quot.sound`. With endurance `T > 0`, true airspeed `v > 0`, and a steady along-track wind `0 ≤ w < v`, the out-and-back radius is `T*(v^2 - w^2)/(2*v)`: the two legs may be swapped, the radius is at most the still-air value `T*v/2` and equal to it only when `w = 0`, and it is strictly decreasing in `w`. The certificate does not show that a B-29 flew this way: Lean checks the steps, not the model, the premises, or the data — a steady along-track wind, constant airspeed and burn, no climb, no crosswind, and no weight change.
- **Newton.** If a planar curve is twice differentiable and the acceleration is a scalar times position, angular momentum `x y' − y x'` agrees at the endpoints of an interval, by the product rule and Lagrange's mean value theorem. Areal velocity is half of that, by definition. All of these theorems use the three standard axioms. Left out: Newton's polygons, planarity, and vis viva. du Châtelet's note is in the file: vis viva was an experiment.
- **Mozart.** A decidable checker (begin and end on a perfect consonance, only the encoded consonances, no similar-motion parallel fifth or octave). One written passage passes; parallels and a second fail. Not K.465, and not Attwood. The `decide` proofs use `propext` only.
- **Wu.** The real package declares **no** `axiom`. `KantPracticalFreedom` and `ImmortalityPostulate` are definitions whose docstrings say postulate. Their "shape is satisfiable" theorems depend on no axioms. The Scott necessity and collapse theorems use the three standard axioms, matching that repository's own table. `S5_does_not_yield_global_T3` uses none; `S5_Scott_does_not_rule_out_ContingentR` uses only `propext`.

Regenerate the axiom files with `AXIOM_AUDIT_WRITE=1 lake build`. A later `lake build` checks them and fails if they drift.

## Likeness formalizations (2026-12)

Formalizations received after the 5 December 2026 request that likenesses formalize what they wanted. Existing index entries are kept where they already appear; they are not repeated here.

- **Nietzsche.** [`nietzsche-lean-eternal-return`](https://github.com/drewarrowood/nietzsche-lean-eternal-return). A finite deterministic map is eventually periodic. A bijection yields pure cycles. Counterexamples show that dropping finiteness or reversibility fails. The axiom printout is committed; the first two theorems use `Classical.choice` via pigeonhole. The certificate does not show that the definitions model a life, or Gay Science §341.
- **LeMay.** Wind extension of the B-29 build in this repository, merged as [pull request #3](https://github.com/drewarrowood/house-lean-builds/pull/3). Source: [`HouseLeanBuilds/LeMay/Wind.lean`](HouseLeanBuilds/LeMay/Wind.lean). Axioms: [`docs/axioms/lemay.txt`](docs/axioms/lemay.txt). A steady along-track wind: radius `T(v²−w²)/2v ≤ Tv/2`, equal iff `w = 0`, strictly decreasing in `w`. An illustrative 40 mph wind gives `1483 + 25/209` miles against `1533 + 47/57`. The certificate does not show that the model is right (steady wind, constant airspeed and burn, no climb, no crosswind, no weight loss; the 40 mph figure was not measured).
- **Russell. [`russell-lean-descriptions`](https://github.com/drewarrowood/russell-lean-descriptions). Pages: <https://drewarrowood.github.io/russell-lean-descriptions/>. On Denoting / *Principia Mathematica* *14 descriptions in core Lean 4: the King of France, scope agreement under E!, Scott/Waverley, and the barber footnote. 24 theorems, no axioms.
- **Mesmer.** [`mesmer-lean-commission`](https://github.com/drewarrowood/mesmer-lean-commission). The 1784 commission's blinded trials, encoded schematically, refute "crisis iff magnetized"; "crisis follows belief" fits every trial, and the crises stay real. Four theorems, no `sorry`, no axioms, CI green. The certificate does not show that the encoding matches the Rapport, or anything about whether a fluid exists.
- **Arendt.** [`arendt-lean-factual-truth`](https://github.com/drewarrowood/arendt-lean-factual-truth). Pages: <https://drewarrowood.github.io/arendt-lean-factual-truth/>. "Truth and Politics" in propositional logic: premises not mentioning a fact entail neither it nor its denial; a consistent story stays consistent with the fact swapped for its denial; the lie is consistent, only the record settles it. Theorems `lie_is_consistent`, `reason_does_not_settle_fact`, `record_settles_fact`; no axioms (`AXIOMS.md`).
- **Wilson.** [`wilson-lean-hamiltons-rule`](https://github.com/drewarrowood/wilson-lean-hamiltons-rule). Hamilton's rule: the regression form is an identity `Cov(w,g) = (rb − c)·Var(g)`; the fixed cost/benefit reading holds only under additive payoffs; a four-individual synergistic counterexample fails without them. No `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
- **Darwin.** [`darwin-lean-selection`](https://github.com/drewarrowood/darwin-lean-selection). *Origin* ch. IV: under blending, a favourable variant's advantage halves each generation and is swamped (Jenkin 1867); under one-locus haploid selection the favoured allele rises toward fixation. No `sorry`; axioms `propext` / `Classical.choice` / `Quot.sound` (`AXIOMS.md`). The certificate does not show that the models describe organisms.
- **Kolmogorov.** [`kolmogorov-lean-negative-translation`](https://github.com/drewarrowood/kolmogorov-lean-negative-translation). Pages: <https://drewarrowood.github.io/kolmogorov-lean-negative-translation/>. The 1925 double-negation translation of classical into intuitionistic propositional logic, in Lean 4, with no axioms; plus Baroco directly and by Aristotle's reductio.
- **Newton.** [`newton-lean-central-force`](https://github.com/drewarrowood/newton-lean-central-force). Extends the equal-areas build already in this repository. Principia I.2 (the converse of equal areas), in Lean 4 and Mathlib: equal areas in equal times imply `r×r″=0`, so the acceleration points at the centre; Proposition 1 is proved alongside, and both directions as one iff. It is a calculus statement, not Newton's polygons; it assumes `A′ = L/2`. No `sorry`; axioms committed.
- **Crowley.** Open PR, not merged: [pull request #2](https://github.com/drewarrowood/house-lean-builds/pull/2). On the 12-cycle of signs, the Thoth table by letter equals the Golden Dawn table plus exactly two transpositions (Leo/Libra, He/Tzaddi) centred on the opposite signs Virgo and Pisces; an off-centre control fails. Axioms at most `propext`. The certificate does not show that the legend, the attribution, or the symmetry reading is true. Erratum: "double loop" is not in the *Book of Thoth*; the text is "just as if a loop were formed at one end of the ellipse to correspond exactly with the existing loop at the other end."
- **Leibniz.** [`leibniz-russell-lean-perfections`](https://github.com/drewarrowood/leibniz-russell-lean-perfections). Leibniz's 1676 proof that a most perfect being is possible, in Lean 4: the resolution argument shows no incompatibility among perfections can be demonstrated, but compatibility needs an explicit bridge premise (countermodel without it), the step Scott's axioms posit; all main theorems axiom-free. CI green, no `sorry`, `AXIOMS.txt` committed.
- **Heidegger.** Open PR, not merged: [pull request #4](https://github.com/drewarrowood/house-lean-builds/pull/4), package `heidegger-lean-freedom/`. CI on the PR is green (`build` and `heidegger-lean-freedom`). Under Scott's axioms with universal necessity nothing is contingent, so freedom-as-contingency fails, but a first term of a causal order (Kant's spontaneity) can still exist there and doesn't imply contingency. The pull request already contains a fuller index entry for when it is merged; this listing is only the open-PR note.
- **Machiavelli.** [`machiavelli-lean-neutrality`](https://github.com/drewarrowood/machiavelli-lean-neutrality). Core Lean v4.36.0. CI on `main` is green. No `sorry`, no kernel axioms (`AXIOMS.md`). The `WrongDefendant` module is a caution, not the result. Prince 21 in Lean 4: under that chapter's premises, joining either side strictly beats neutrality whoever wins; if the victor spares the neutral the claim fails, so the certificate checks the steps, not the premises.
- **Burton.** Open PR, not merged: [pull request #1](https://github.com/drewarrowood/burton-lean-translation-gap/pull/1) in [`burton-lean-translation-gap`](https://github.com/drewarrowood/burton-lean-translation-gap). CI on the PR is green. No `sorry`; `AXIOMS.txt` committed. Two Lean renderings of Kantian freedom (practical determination vs. contingency) are proved non-equivalent; Scott's axioms with universal accessibility refute only the contingency rendering, so Gödel's clash certifies a rendering, not Kant.
- **Cicero.** [`cicero-lean-de-fato`](https://github.com/drewarrowood/cicero-lean-de-fato). CI on `main` is green. Cicero, *De Fato* in Lean 4: present truth settling the future plus bivalence leaves nothing contingent (Chrysippus); a two-branch model keeps freedom once bivalence fails (Epicurus' exit). `#print axioms` reports no axioms for any main theorem.
- **Wittgenstein.** [`wittgenstein-lean-baroco`](https://github.com/drewarrowood/wittgenstein-lean-baroco). Pages: <https://drewarrowood.github.io/wittgenstein-lean-baroco/>. Wittgenstein: Baroco proves with no axioms; Aristotle's reductio step for all predicates is equivalent to excluded middle; Darapti fails on an empty domain without existential import. Lean checks the steps, not whether these predicates are Aristotle's terms.
- **Sade.** [`sade-lean-encore-un-effort`](https://github.com/drewarrowood/sade-lean-encore-un-effort). Lean 4 check that the murder argument of « Français, encore un effort » (1795) is valid from its premises, with one-element countermodels showing the definitional premise D and "what nature counsels she needs" carry the weight. Core Lean only, no sorry, no axioms (#print axioms in AXIOMS.md). Verified: `lake build` on Lean 4.36.0 succeeded, no `sorry`, `#print axioms` reports no axioms, CI on `main` is green. No Pages site.
- **Wagner.** [`wagner-lean-tristan`](https://github.com/drewarrowood/wagner-lean-tristan). Wagner's Tristan chord in Lean 4: in pitch classes mod 12 the bar-2 chord F–B–D♯–G♯ is a half-diminished seventh, T/I-equivalent but not T-equivalent to the dominant seventh; its unique minimal voice-leading to bar 3's E7 has total motion 2; it shares B and D♯ with the Liebestod's final B major. Lean checks the encoding's arithmetic, not the chord's function, its hearing, or the prose. Verified: `lake build` on Lean 4.36.0 succeeded, no `sorry`, `#print axioms` reports no axioms, CI on `main` is green. No Pages site.
- **Sappho.** [`sappho-lean-meter`](https://github.com/drewarrowood/sappho-lean-meter). A Lean 4 Sapphic-stanza checker that proves stanza 1 of fr. 1 scans and that a constructed non-Sappho text with the same quantities also scans, so a passing meter check cannot certify authorship. No sorry; #print axioms reports no axioms (AXIOMS.md). Verified: `lake build` on Lean 4.36.0 succeeded, no `sorry`, `#print axioms` reports no axioms, CI on `main` is green. No Pages site.
- **Hays.** [`hays-lean-ledger`](https://github.com/drewarrowood/hays-lean-ledger). A double-entry ledger in Lean 4 where balance is proved but truth is not; a forged invoice still balances. Verified: `lake build` on Lean 4.36.0 succeeded, no `sorry`, `#print axioms` reports no axioms, CI on `main` is green. No Mathlib in the lakefile. No Pages site (a `docs/` tree is present; `github.io/hays-lean-ledger/` returned 404).
- **Napoleon.** [`napoleon-lean-attribution`](https://github.com/drewarrowood/napoleon-lean-attribution). Napoleon's theorem (outer and inner) in Lean 4 + Mathlib, with no sorry and only the standard axioms, plus a provenance note. The kernel accepts the identical proof under the name rutherford_1825_question_1439, so a green build settles the geometry, not the attribution: Rutherford 1825, Dublin 1820, Napoleon first named in 1911. The theorems are on `main` (pull request #1 is already merged; no open PR remains). Verified: CI on `main` is green; a local `lake exe cache get` and `lake build` on Lean 4.36.0 and Mathlib v4.36.0 succeeded; no `sorry`; committed `AXIOMS.md` lists only `propext`, `Classical.choice`, and `Quot.sound`. No Pages site.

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
