import Mathlib.Logic.Function.Defs

/-!
# Crowley — Liber 777 and the Thoth swaps

Aleister Crowley's offer: check the Liber 777 / Thoth correspondences, and the
Thoth swaps, for consistency. The check asked for here is that the swapped
attribution is still a bijection between the 22 Hebrew letters and the 22 trumps.

## What this certificate shows

`thothLetter`, `thothNumber`, and `thothLetterToNumber` are bijections on
`Fin 22`. `decide` checks every pair. `collapsed` is not injective, so the
same check can fail.

## What it does not show

The indices are a legend written in the comments. Lean does not know that
`4` means He, that `17` means Tzaddi, or that either card is the Emperor or
the Star. It does not show that the attribution is the true one, the
traditional one, or Crowley's. A different legend on the same numbers would
check just the same.

Thoth renames (Magus, Adjustment, Lust, Art, Aeon, Universe) are comments.
The VIII/XI swap is encoded as exchanging the numbers 8 and 11. Whether
those numbers are the cards printed "VIII" and "XI" is part of the legend.

## The legend (not checked)

Letters, in the usual order: 0 Aleph, 1 Beth, 2 Gimel, 3 Daleth, 4 He,
5 Vau, 6 Zayin, 7 Cheth, 8 Teth, 9 Yod, 10 Kaph, 11 Lamed, 12 Mem, 13 Nun,
14 Samekh, 15 Ayin, 16 Pe, 17 Tzaddi, 18 Qoph, 19 Resh, 20 Shin, 21 Tau.

Trumps, indexed by the Golden Dawn / Liber 777 number: 0 Fool, 1 Magus,
2 Priestess, 3 Empress, 4 Emperor, 5 Hierophant, 6 Lovers, 7 Chariot,
8 Strength (Thoth's Lust), 9 Hermit, 10 Fortune, 11 Justice (Thoth's
Adjustment), 12 Hanged Man, 13 Death, 14 Art, 15 Devil, 16 Tower, 17 Star,
18 Moon, 19 Sun, 20 Aeon, 21 Universe.

In that indexing, Liber 777 sends each letter to the trump of the same
index: He → Emperor, Tzaddi → Star, Teth → Strength, Lamed → Justice.
The Thoth letter swap exchanges the images of 4 and 17 (He ↔ Tzaddi, so
Tzaddi → Emperor IV and He → Star XVII). The Thoth number swap exchanges
8 and 11: Strength (Lust) goes from VIII to XI and Justice (Adjustment) from XI
to VIII.
-/

namespace HouseLeanBuilds.Crowley

abbrev Letter := Fin 22

abbrev Trump := Fin 22

/-- Liber 777 in the indexing of the module comment: the identity. -/
def liber777 : Letter → Trump := id

/-- Thoth letter attribution: swap the images of He (4) and Tzaddi (17). -/
def thothLetter : Letter → Trump := fun i =>
  if i = 4 then 17 else if i = 17 then 4 else i

/-- Golden Dawn trump numbers, which are the indices themselves. -/
def liber777Number : Trump → Fin 22 := id

/-- Thoth trump numbers: exchange 8 (Strength / Lust) and 11 (Justice / Adjustment). -/
def thothNumber : Trump → Fin 22 := fun c =>
  if c = 8 then 11 else if c = 11 then 8 else c

/-- Letter, then Thoth trump, then Thoth number. -/
def thothLetterToNumber : Letter → Fin 22 := fun i =>
  thothNumber (thothLetter i)

/-- A broken table: He and Tzaddi both land on 17. The check rejects it. -/
def collapsed : Letter → Trump := fun i =>
  if i = 4 then 17 else i

/-- Every pair of inputs has equal outputs only when the inputs are equal. -/
def codesInj {n : Nat} (f : Fin n → Fin n) : Bool :=
  (List.finRange n).all fun i =>
    (List.finRange n).all fun j =>
      i == j || f i != f j

/-- Every output is hit. -/
def codesSurj {n : Nat} (f : Fin n → Fin n) : Bool :=
  (List.finRange n).all fun y =>
    (List.finRange n).any fun x =>
      f x == y

theorem injective_of_codesInj {n : Nat} (f : Fin n → Fin n)
    (h : codesInj f = true) : Function.Injective f := by
  intro i j hij
  have hall := List.all_eq_true.mp h
  have hi : ((List.finRange n).all fun j => (i == j || f i != f j)) = true := by
    simpa using hall i (List.mem_finRange i)
  have hpair := List.all_eq_true.mp hi j (List.mem_finRange j)
  have : i = j ∨ f i ≠ f j := by
    simpa [Bool.or_eq_true_iff, beq_iff_eq, bne_iff_ne] using hpair
  exact this.elim id fun hne => absurd hij hne

theorem surjective_of_codesSurj {n : Nat} (f : Fin n → Fin n)
    (h : codesSurj f = true) : Function.Surjective f := by
  intro y
  have hall := List.all_eq_true.mp h
  have hy : ((List.finRange n).any fun x => f x == y) = true := by
    simpa using hall y (List.mem_finRange y)
  rcases List.any_eq_true.mp hy with ⟨x, _, hx⟩
  exact ⟨x, by simpa [beq_iff_eq] using hx⟩

theorem bijective_of_codes {n : Nat} (f : Fin n → Fin n)
    (hinj : codesInj f = true) (hsurj : codesSurj f = true) :
    Function.Bijective f :=
  ⟨injective_of_codesInj f hinj, surjective_of_codesSurj f hsurj⟩

theorem liber777_bijective : Function.Bijective liber777 :=
  ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩

theorem thothLetter_codes : codesInj thothLetter = true ∧ codesSurj thothLetter = true := by
  decide

theorem thothLetter_bijective : Function.Bijective thothLetter :=
  bijective_of_codes thothLetter (by decide) (by decide)

theorem thothNumber_bijective : Function.Bijective thothNumber :=
  bijective_of_codes thothNumber (by decide) (by decide)

theorem thothLetterToNumber_bijective : Function.Bijective thothLetterToNumber :=
  bijective_of_codes thothLetterToNumber (by decide) (by decide)

/-- The letter tables differ exactly on He and Tzaddi. -/
theorem thoth_letter_swap_only :
    ((List.finRange 22).all fun i =>
      ((thothLetter i != liber777 i) == ((i == 4) || (i == 17)))) = true := by
  decide

/-- The number tables differ exactly on VIII and XI. -/
theorem thoth_number_swap_only :
    ((List.finRange 22).all fun c =>
      ((thothNumber c != liber777Number c) == ((c == 8) || (c == 11)))) = true := by
  decide

theorem collapsed_not_injective : codesInj collapsed = false := by
  decide

end HouseLeanBuilds.Crowley
