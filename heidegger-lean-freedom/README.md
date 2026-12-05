# Freedom as spontaneity

Under Scott's axioms, with necessity read as truth at every world, no proposition is contingent, so no act is free as contingency; a first term of a separate causal order can exist in that same package, and being a first term does not make the act contingent.

The certificate does not show that Kant's freedom is spontaneity in this sense, or that Scott's axioms are true: Lean checks the steps, not the definitions, the premises, or the data.

That necessity is the universal reading, and the total relation is an S5 frame. A bare S5 frame is not enough. `s5_frame_alone_does_not_rule_out_contingency` is the two-cluster counterexample from [god-freedom-immortality](https://github.com/drewarrowood/god-freedom-immortality) at `3953154`, which this package imports and does not re-prove.

`lake build` on Lean 4.34.0. No Mathlib. Main theorems: `no_free_as_contingency_of_scott`, `scott_universal_frame_is_s5_and_collapses`, `s5_frame_alone_does_not_rule_out_contingency`, `scott_collapse_admits_a_first_term`, `collapse_does_not_imply_spontaneity_absent`, `spontaneity_does_not_imply_contingency`. The axiom printout is [AXIOMS.md](AXIOMS.md). Regenerate it with `sh scripts/print-axioms.sh > AXIOMS.md`.
