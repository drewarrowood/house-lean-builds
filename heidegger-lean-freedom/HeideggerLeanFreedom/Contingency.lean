import GodFreedomImmortality.Collapse

/-
# Freedom as contingency

Contingency here is the Gödel package's reading: a proposition true at this
world and false at an accessible one. An act is free in that sense when the
proposition that it occurs is contingent.

Scott's axioms yield modal collapse in the universal encoding, where `□ φ`
means `φ` is true at every world. The total accessibility relation is an S5
frame, so this is Scott on that S5 frame. It is not Scott on an arbitrary S5
frame. `s5_frame_alone_does_not_rule_out_contingency` is the two-cluster
counterexample already proved in `god-freedom-immortality`: A1–A3 and A5R
can hold, the frame can be S5, and a proposition can still be contingent.
Universal accessibility is the load-bearing hypothesis.

Nothing in this file says that Scott's axioms are true.
-/

open GodFreedomImmortality

namespace HeideggerLeanFreedom

/-- An act, read as the proposition that it occurs. -/
abbrev Act (W : Type) := W → Prop

/-- Free as contingency: the act occurs at `w` and fails at some world. -/
def FreeAsContingency {W : Type} (α : Act W) (w : W) : Prop :=
  Contingent α w

/-- From modal collapse alone, no proposition is contingent. -/
theorem no_contingent_proposition_of_collapse
    {W : Type} (hMC : ModalCollapse (W := W)) (φ : W → Prop) (w : W) :
    ¬ Contingent φ w :=
  Contingent_impossible_of_ModalCollapse hMC φ w

/-- From modal collapse alone, no act is free in the contingency sense. -/
theorem no_free_as_contingency_of_collapse
    {W : Type} (hMC : ModalCollapse (W := W)) (α : Act W) (w : W) :
    ¬ FreeAsContingency α w :=
  no_contingent_proposition_of_collapse hMC α w

/-- Scott A1–A3 and A5, in the encoding where `□` quantifies over every world,
yield collapse, so no proposition is contingent. -/
theorem no_contingent_proposition_of_scott
    {W Ind : Type} (Positive : Property W Ind → Prop)
    (hA1 : A1 Positive) (hA2 : A2 Positive)
    (hA3 : A3 Positive) (hA5 : A5 Positive)
    (φ : W → Prop) (w : W) :
    ¬ Contingent φ w :=
  Contingent_impossible_of_Scott Positive hA1 hA2 hA3 hA5 φ w

/-- The same Scott hypotheses: no act is free as contingency. -/
theorem no_free_as_contingency_of_scott
    {W Ind : Type} (Positive : Property W Ind → Prop)
    (hA1 : A1 Positive) (hA2 : A2 Positive)
    (hA3 : A3 Positive) (hA5 : A5 Positive)
    (α : Act W) (w : W) :
    ¬ FreeAsContingency α w :=
  no_contingent_proposition_of_scott Positive hA1 hA2 hA3 hA5 α w

/-- On a universal frame, Scott A1–A3 and A5R give an S5 frame, modal collapse
along that frame, and no `ContingentR` proposition. `Universal` is assumed,
not derived from `S5Frame`. -/
theorem scott_universal_frame_is_s5_and_collapses
    {W Ind : Type} (R : Access W) (hU : Universal R)
    (Positive : Property W Ind → Prop)
    (hA1 : A1 Positive) (hA2 : A2 Positive)
    (hA3 : A3 Positive) (hA5 : A5R R Positive) :
    S5Frame R ∧ ModalCollapseR R ∧
      ∀ (φ : W → Prop) (w : W), ¬ ContingentR R φ w :=
  ⟨Universal.s5 hU,
   ModalCollapseR_of_universal R hU Positive hA1 hA2 hA3 hA5,
   fun φ w =>
     ContingentR_impossible_of_universal R hU Positive hA1 hA2 hA3 hA5 φ w⟩

/-- A bare S5 frame does not rule contingency out. This is
`GodFreedomImmortality.S5_Scott_does_not_rule_out_ContingentR`: two clusters,
A1–A3 and A5R, and a proposition still contingent off the God-cluster. -/
theorem s5_frame_alone_does_not_rule_out_contingency :
    ∃ (W Ind : Type) (R : Access W) (Positive : Property W Ind → Prop)
      (φ : W → Prop) (w : W),
      S5Frame R ∧ ¬ Universal R ∧
      A1 Positive ∧ A2 Positive ∧ A3 Positive ∧ A5R R Positive ∧
      ContingentR R φ w ∧ ¬ ModalCollapseAt R w :=
  S5_Scott_does_not_rule_out_ContingentR

end HeideggerLeanFreedom
