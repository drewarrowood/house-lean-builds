import HeideggerLeanFreedom.Contingency

/-
# Freedom as spontaneity

A causal order is a relation on events. An event is spontaneous when it is
a first term: nothing in the order is a prior cause of it. That is this
file's encoding of a causality that begins of itself.

The order does not mention worlds. Collapse is a fact about worlds.
The theorems below keep the two apart: a Scott package that has already
collapsed can still contain a first term, collapse does not imply that
every causal order lacks a first term, and a first term need not be a
contingent occurrence.

This does not show that Kant's freedom is this relation.
-/

open GodFreedomImmortality

namespace HeideggerLeanFreedom

/-- `prior c e` means `c` is a prior cause of `e`. Not an accessibility relation. -/
abbrev CausalOrder (Event : Type) := Event → Event → Prop

/-- A first term of the causal order: no event stands prior to it. -/
def Spontaneous {Event : Type} (prior : CausalOrder Event) (e : Event) : Prop :=
  ∀ c : Event, ¬ prior c e

/-! ## A two-event series: an uncaused spark, then a sequel -/

inductive Series where
  | spark
  | sequel

/-- The only causal link is `spark` before `sequel`. Nothing points at `spark`. -/
inductive seriesPrior : Series → Series → Prop where
  | sparkSequel : seriesPrior .spark .sequel

theorem spark_spontaneous : Spontaneous seriesPrior .spark := by
  intro _ hc
  cases hc

theorem sequel_not_spontaneous : ¬ Spontaneous seriesPrior .sequel :=
  fun h => h .spark .sparkSequel

theorem spark_causes_sequel : seriesPrior .spark .sequel :=
  .sparkSequel

/-- The order is a series, not a slogan: one uncaused term, then one caused term. -/
theorem first_term_of_a_series :
    Spontaneous seriesPrior .spark ∧ seriesPrior .spark .sequel ∧
      ¬ Spontaneous seriesPrior .sequel :=
  ⟨spark_spontaneous, spark_causes_sequel, sequel_not_spontaneous⟩

/-- The spark occurs at the only world of a one-world carrier. The sequel does not. -/
def seriesOccurs (e : Series) : Unit → Prop :=
  fun _ => e = .spark

theorem spark_occurs_necessarily : necessary (seriesOccurs .spark) :=
  fun _ => rfl

theorem spark_not_contingent : ¬ Contingent (seriesOccurs .spark) () := by
  intro h
  obtain ⟨_, ⟨v, hv⟩⟩ := h
  cases v
  exact hv rfl

/-- Spontaneity does not imply contingency. The spark is a first term, it
occurs at every world of this carrier, and that occurrence is not contingent. -/
theorem spontaneity_does_not_imply_contingency :
    ∃ (W Event : Type) (prior : CausalOrder Event) (e : Event)
      (occurs : Event → W → Prop) (w : W),
      Spontaneous prior e ∧ occurs e w ∧ necessary (occurs e) ∧
        ¬ Contingent (occurs e) w :=
  ⟨Unit, Series, seriesPrior, .spark, seriesOccurs, (),
    spark_spontaneous, rfl, spark_occurs_necessarily, spark_not_contingent⟩

/-! ## Collapse beside a causal order -/

/-- One world: whatever is true is necessary. No Scott hypothesis. -/
theorem unit_collapse : ModalCollapse (W := Unit) := by
  intro φ w hφ v
  cases w
  cases v
  exact hφ

/-- Collapse does not imply that spontaneity is absent. The one-world frame
collapses, and the spark is still a first term. -/
theorem collapse_does_not_imply_spontaneity_absent :
    ¬ ∀ (W Event : Type) (prior : CausalOrder Event),
        ModalCollapse (W := W) → ∀ e : Event, ¬ Spontaneous prior e := by
  intro h
  exact h Unit Series seriesPrior unit_collapse .spark spark_spontaneous

inductive Loop where
  | a
  | b

/-- Each of `a` and `b` is a prior cause of the other. No first term. -/
inductive loopPrior : Loop → Loop → Prop where
  | ab : loopPrior .a .b
  | ba : loopPrior .b .a

theorem loop_no_first (e : Loop) : ¬ Spontaneous loopPrior e := by
  intro h
  cases e with
  | a => exact h .b .ba
  | b => exact h .a .ab

/-- Collapse does not produce a first term either. The same one-world collapse
sits beside a cycle in which every event has a prior cause. -/
theorem collapse_can_hold_with_no_first_term :
    ∃ (W Event : Type) (prior : CausalOrder Event),
      ModalCollapse (W := W) ∧ ∀ e : Event, ¬ Spontaneous prior e :=
  ⟨Unit, Loop, loopPrior, unit_collapse, loop_no_first⟩

/-! ## The same Scott package that kills contingency still has a first term -/

/-- Positivity on one world and one individual: holding of that individual. -/
def onePos : Property Unit Unit → Prop :=
  fun φ => φ () ()

theorem onePos_A1 : A1 onePos :=
  fun _ => Iff.rfl

theorem onePos_A2 : A2 onePos :=
  fun _ _ hφ hent => hent () () hφ

/-- God-likeness at the only world is "every positive property holds there",
and positivity is "holds there", so this is `φ () () → φ () ()`. -/
theorem onePos_A3 : A3 onePos := by
  intro φ hP
  exact hP

theorem onePos_A5 : A5 onePos := by
  intro φ hEss v
  cases v
  exact ⟨(), hEss.1⟩

theorem one_collapse : ModalCollapse (W := Unit) :=
  ModalCollapse_of_Scott onePos onePos_A1 onePos_A2 onePos_A3 onePos_A5

/-- Scott A1–A3 and A5 hold, hence nothing is contingent, and the spark is
still a first term whose occurrence is necessary. -/
theorem scott_collapse_admits_a_first_term :
    ∃ (W Ind Event : Type) (Positive : Property W Ind → Prop)
      (prior : CausalOrder Event) (e : Event)
      (occurs : Event → W → Prop) (w : W),
      A1 Positive ∧ A2 Positive ∧ A3 Positive ∧ A5 Positive ∧
        ModalCollapse (W := W) ∧
        (∀ (φ : W → Prop) (u : W), ¬ Contingent φ u) ∧
        Spontaneous prior e ∧ occurs e w ∧ necessary (occurs e) ∧
        ¬ Contingent (occurs e) w :=
  ⟨Unit, Unit, Series, onePos, seriesPrior, .spark, seriesOccurs, (),
    onePos_A1, onePos_A2, onePos_A3, onePos_A5, one_collapse,
    fun φ u => no_contingent_proposition_of_collapse one_collapse φ u,
    spark_spontaneous, rfl, spark_occurs_necessarily, spark_not_contingent⟩

end HeideggerLeanFreedom
