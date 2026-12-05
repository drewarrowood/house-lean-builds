import HouseLeanBuilds.Crowley.Thoth
import Mathlib.Data.List.Sort

/-!
# Crowley — the "double loop": Strength/Justice and He/Tzaddi

Claim under test (Crowley, *The Book of Thoth*, 1944): exchanging the cards of
He and Tzaddi balances the older Strength/Justice renumbering, so that the
two exchanges sit symmetrically in the zodiac.

## Source (read, with locators)

Text: archive.org item `the-book-of-thoth-aleister-crowley` (a conversion of
the 1944 text; the printed page numbers are not in the file, so the locators
are section names and archive.org PDF page indices). Excerpt and URLs:
`docs/crowley-thoth-source-excerpt.md` in this repository.

* Part One, "The Evidence for the Initiated Tradition of the Tarot", end of
  §4 (PDF p. 11): "Now Aries and Aquarius are on each side of Pisces, just as
  Leo and Libra are on each side of Virgo; that is to say, the correction in
  the Book of the Law gives a perfect symmetry in the zodiacal attribution,
  just as if a loop were formed at one end of the ellipse to correspond
  exactly with the existing loop at the other end."
* Part One, "The Roman Numbers of the Trumps" (PDF p. 44): "For Leo and Libra
  are, by this exchange, shown as revolved about Virgo, the sixth sign of the
  Zodiac, which balances the revolution of Aries and Aquarius about Pisces,
  the twelfth sign."
* Part Two, "IV. The Emperor" (PDF p. 94): "This card is attributed to the
  letter Tzaddi, and it refers to the sign of Aries in the Zodiac." "XVII. The
  Star" (PDF p. 141): "This card is attributed to the letter He', as has been
  explained elsewhere. It refers to the Zodiacal sign of Aquarius, the
  water-bearer."

The words "double loop" were **not located** in the text; they are our name
for the "loop ... at one end ... the existing loop at the other end" sentence.
The "accompanying diagram" the book mentions is an image that was not located
or viewed. Nothing below depends on it.

## Legend (not checked)

Zodiac, indexed 0..11 around the cycle Z/12:
0 Aries (He), 1 Taurus (Vau), 2 Gemini (Zayin), 3 Cancer (Cheth),
4 Leo (Teth), 5 Virgo (Yod), 6 Libra (Lamed), 7 Scorpio (Nun),
8 Sagittarius (Samekh), 9 Capricorn (Ayin), 10 Aquarius (Tzaddi),
11 Pisces (Qoph). The letters in brackets are the Golden Dawn / Liber 777
letters of the signs.

A "table" is the list of 12 trump numbers, one per slot, in that order.

* **GD/777.** 4,5,6,7,8,9,11,13,14,15,17,18. Leo is Strength VIII, Libra is
  Justice XI.
* **Marseille.** The GD letters with Justice VIII and Strength XI, so Leo is
  11 and Libra is 8; the rest as GD.
* **Thoth.** Read in letter order (He, Vau, Zayin, Cheth, Teth, Yod, Lamed,
  Nun, Samekh, Ayin, Tzaddi, Qoph): 17,5,6,7,11,9,8,13,14,15,4,18. Here He is
  the Star XVII and Tzaddi the Emperor IV; Leo is Lust XI and Libra
  Adjustment VIII (the book: "The card called Adjustment is marked VIII. The
  card called Lust is marked XI.", PDF p. 44).

A subtlety the check makes visible: read **by sign**, the Thoth cards keep their
signs (Emperor stays at Aries, Star at Aquarius), so the Thoth table by sign
is the Marseille table, with only the Leo/Libra exchange. The second
exchange, He/Tzaddi, appears only when the table is read **by letter**.
`thoth_by_sign_is_marseille` states this.

## What this certificate shows

The three tables agree with `Thoth.lean`. GD is strictly increasing.
Marseille is GD with exactly one transposition (Leo/Libra, slots 4 and 6).
Thoth is GD with exactly two (slots 4,6 and slots 0,10), and no single
transposition reaches it. On the cycle Z/12 each pair is at cyclic distance 2,
centred on Virgo (5) and on Pisces (11), and those two centres are at
distance 6, opposite. A control with the second swap off-centre also differs
from GD by two transpositions, yet the same check rejects it.

## What it does not show

Lean checks the arithmetic of the tables. It does not show that the legend is
true, that the attribution is Crowley's or the Golden Dawn's, that the cards
belong to those signs and letters, or that Crowley's reading of the
symmetry ("perfect symmetry", a loop at each end of an ellipse) is true. Other
two-swap tables with opposite centres would pass too; the symmetry is a fact
about slot numbers on a 12-cycle.
-/

namespace HouseLeanBuilds.Crowley.DoubleLoop

/-- A table: the 12 trump numbers, one per slot, slot 0 Aries .. slot 11 Pisces. -/
abbrev Table := List Nat

/-- GD / Liber 777: Leo (slot 4) is Strength VIII, Libra (slot 6) Justice XI. -/
def gdTable : Table := [4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 18]

/-- Marseille: Leo is 11 (Strength), Libra is 8 (Justice). -/
def marseilleTable : Table := [4, 5, 6, 7, 11, 9, 8, 13, 14, 15, 17, 18]

/-- Thoth, in letter order: He is XVII, Tzaddi is IV, Leo/Teth is Lust XI,
Libra/Lamed is Adjustment VIII. -/
def thothTable : Table := [17, 5, 6, 7, 11, 9, 8, 13, 14, 15, 4, 18]

/-- The sorted table: the GD table is the sorted order of the twelve numbers. -/
def sortedTable : Table := thothTable.insertionSort (· ≤ ·)

/-- Exchange the entries in slots `i` and `j`. -/
def swapAt (s : Table) (i j : Nat) : Table :=
  (s.set i (s.getD j 0)).set j (s.getD i 0)

/-- All slot pairs `i < j` below 12. -/
def pairs12 : List (Nat × Nat) :=
  (List.range 12).flatMap fun i =>
    (List.range 12).filterMap fun j => if i < j then some (i, j) else none

/-- `reach k a b`: `b` is obtained from `a` by exactly `k` transpositions. -/
def reach : Nat → Table → Table → Bool
  | 0, a, b => a == b
  | k + 1, a, b => pairs12.any fun p => reach k (swapAt a p.1 p.2) b

/-- Slots where a table differs from the sorted one. -/
def diffSlots (s : Table) : List Nat :=
  (List.range 12).filter fun i => s.getD i 0 != sortedTable.getD i 0

/-- The transpositions `(i, j)`, `i < j`, by which a table differs from sorted:
slot `i` holds what sorted keeps at `j` and conversely. -/
def swapPairs (s : Table) : List (Nat × Nat) :=
  pairs12.filter fun p =>
    s.getD p.1 0 == sortedTable.getD p.2 0 && s.getD p.2 0 == sortedTable.getD p.1 0

/-- Cyclic distance on Z/12, for slots below 12. -/
def cdist (a b : Nat) : Nat :=
  min ((a + 12 - b) % 12) ((b + 12 - a) % 12)

/-- The slot at cyclic distance 1 from both ends of a pair, if any. -/
def centre (p : Nat × Nat) : Option Nat :=
  (List.range 12).find? fun c => cdist c p.1 == 1 && cdist c p.2 == 1

/-- The symmetry check: the table is sorted plus exactly two disjoint
transpositions, each at cyclic distance 2, whose centres are opposite
(distance 6). -/
def doubleLoop (s : Table) : Bool :=
  let ps := swapPairs s
  ps.length == 2 && (diffSlots s).length == 4 &&
  ps.all (fun p => cdist p.1 p.2 == 2) &&
  (match ps.map centre with
   | [some c, some d] => cdist c d == 6
   | _ => false)

/-! ### The tables agree with `Thoth.lean` -/

/-- The twelve simple letters, as indices of `Thoth.lean`:
He, Vau, Zayin, Cheth, Teth, Yod, Lamed, Nun, Samekh, Ayin, Tzaddi, Qoph. -/
def simpleLetters : List Letter := [4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 18]

theorem gd_matches_thoth_lean :
    simpleLetters.map (fun l => (liber777Number l).val) = gdTable := by decide

theorem marseille_matches_thoth_lean :
    simpleLetters.map (fun l => (thothNumber l).val) = marseilleTable := by decide

theorem thoth_matches_thoth_lean :
    simpleLetters.map (fun l => (thothLetterToNumber l).val) = thothTable := by decide

/-- Signs keep their cards: read by sign, the card at each sign is the GD card
(`liber777`), and only the numbers VIII/XI change, which is the Marseille table. -/
theorem thoth_by_sign_is_marseille :
    simpleLetters.map (fun l => (thothNumber (liber777 l)).val) = marseilleTable := by
  decide

/-! ### (a) GD is strictly increasing -/

theorem sortedTable_eq_gd : sortedTable = gdTable := by decide

theorem gd_strictly_increasing : gdTable.Pairwise (· < ·) := by decide

/-! ### (b) Marseille: exactly one transposition, Leo/Libra -/

theorem marseille_is_one_swap : marseilleTable = swapAt gdTable 4 6 := by decide

theorem marseille_exactly_one_transposition :
    reach 0 gdTable marseilleTable = false ∧ reach 1 gdTable marseilleTable = true := by
  decide

theorem marseille_swap_pairs : swapPairs marseilleTable = [(4, 6)] := by decide

/-! ### (c) Thoth: exactly two transpositions, opposite centres -/

theorem thoth_is_two_swaps : thothTable = swapAt (swapAt gdTable 4 6) 0 10 := by decide

theorem thoth_exactly_two_transpositions :
    reach 0 gdTable thothTable = false ∧ reach 1 gdTable thothTable = false ∧
      reach 2 gdTable thothTable = true := by
  decide

theorem thoth_swap_pairs : swapPairs thothTable = [(0, 10), (4, 6)] := by decide

/-- Each swapped pair is at cyclic distance 2 on Z/12. -/
theorem thoth_pairs_distance_two : cdist 4 6 = 2 ∧ cdist 0 10 = 2 := by decide

/-- Leo/Libra are centred on Virgo (5), and only on Virgo; Aries/Aquarius on
Pisces (11), and only on Pisces. -/
theorem thoth_centres :
    centre (4, 6) = some 5 ∧ centre (0, 10) = some 11 ∧
      (∀ c : Fin 12, (cdist c 4 = 1 ∧ cdist c 6 = 1) ↔ c.val = 5) ∧
      (∀ c : Fin 12, (cdist c 0 = 1 ∧ cdist c 10 = 1) ↔ c.val = 11) := by
  decide

/-- The two centres, Virgo and Pisces, are opposite on the 12-cycle. -/
theorem thoth_centres_opposite : cdist 5 11 = 6 := by decide

theorem thoth_double_loop : doubleLoop thothTable = true := by decide

/-! ### (d) Controls the same check rejects -/

/-- Leo/Libra kept; second swap off-centre: Aries/Gemini (slots 0 and 2),
centred on Taurus (1). -/
def controlOffCentre : Table := swapAt (swapAt gdTable 4 6) 0 2

/-- Leo/Libra kept; second swap too wide: Aries/Capricorn (slots 0 and 9). -/
def controlWide : Table := swapAt (swapAt gdTable 4 6) 0 9

/-- The off-centre control is also two transpositions from sorted, so the
count alone does not tell it from the Thoth table. -/
theorem controlOffCentre_two_transpositions :
    reach 2 gdTable controlOffCentre = true := by decide

theorem controlOffCentre_pairs : swapPairs controlOffCentre = [(0, 2), (4, 6)] := by decide

theorem controlOffCentre_centre_distance :
    centre (0, 2) = some 1 ∧ cdist 5 1 = 4 := by decide

/-- The failing control: the check rejects an off-centre second swap. -/
theorem controlOffCentre_rejected : doubleLoop controlOffCentre = false := by decide

theorem controlWide_rejected : doubleLoop controlWide = false := by decide

/-- Neither GD, Marseille, nor the He/Tzaddi swap alone passes. -/
theorem single_and_zero_swap_rejected :
    doubleLoop gdTable = false ∧ doubleLoop marseilleTable = false ∧
      doubleLoop (swapAt gdTable 0 10) = false := by
  decide

end HouseLeanBuilds.Crowley.DoubleLoop
