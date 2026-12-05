/-!
# Mozart — first-species counterpoint, as a checker

Wolfgang Amadeus Mozart's offer: Fux's first-species rules in Lean, strict
enough to accept a clean exercise and reject a dissonance or a parallel
fifth. He predicted the checker would catch slips, certify dead exercises,
and reject bars from the introduction of the "Dissonance" quartet, K.465.

## What was not transcribed

No bar of K.465 is encoded here, and none of Thomas Attwood's exercises.
A transcription from memory would be a claim the kernel cannot check.
The passages below were written for this file. They are textbook-shaped,
not Mozart's and not Fux's.

## The rules that are encoded

Pitches are integers (semitones; middle C may be read as 60, but nothing
checks that reading). The vertical interval is the absolute difference.
Its residue modulo 12 is the interval class.

* Consonance, two voices, Fux: unison and octave (0), thirds (3, 4),
  fifth (7), sixths (8, 9). The perfect fourth (5) is a dissonance here,
  as it is in two-part counterpoint. Seconds, sevenths, and the tritone are
  dissonances.
* The first and the last verticals are perfect consonances (class 0 or 7).
  Ending on a fifth is allowed by this encoding. Stricter Fux often wants
  the final to be a unison or an octave only. That stricter rule is not encoded.
* Parallel fifths: two consecutive verticals of class 7, both voices moving
  the same nonzero direction. Parallel octaves: the same for class 0
  (unison and octave counted as one family).
* Oblique motion into a repeated perfect interval is not marked parallel.
  Contrary motion from fifth to fifth, or octave to octave, is not marked
  parallel either. A stricter reading forbids those successions too.
* Hidden fifths (similar motion into a fifth from something else) are
  allowed. The passing example steps from a third into a fifth by similar
  motion, so that allowance is visible in a passage the checker accepts.
* Not encoded: melodic leaps, the tritone in the melody, climax, crossing
  as a fault, and the preference for contrary motion.

## What the certificate shows

`textbook_first_species` is `true`, by `decide`. The three rejects are
`false`. The certificate shows that this function accepts one list of
integers and rejects three others.

## What it does not show

It does not show that the function is Fux's rule, that the integers are
the notes they are labeled as, or that a passage which passes is beautiful,
stylistic, or by Mozart.
-/

namespace HouseLeanBuilds.Mozart

def interval (a b : Int) : Nat :=
  (a - b).natAbs

def pc (a b : Int) : Nat :=
  interval a b % 12

def consonant (a b : Int) : Bool :=
  match pc a b with
  | 0 | 3 | 4 | 7 | 8 | 9 => true
  | _ => false

def perfect (a b : Int) : Bool :=
  pc a b == 0 || pc a b == 7

def fifth (a b : Int) : Bool :=
  pc a b == 7

def octave (a b : Int) : Bool :=
  pc a b == 0

def dir (a b : Int) : Int :=
  if a < b then 1 else if b < a then -1 else 0

def similarMotion (a a' b b' : Int) : Bool :=
  let d1 := dir a a'
  let d2 := dir b b'
  d1 == d2 && d1 != 0

def parallelFifth (a a' b b' : Int) : Bool :=
  fifth a b && fifth a' b' && similarMotion a a' b b'

def parallelOctave (a a' b b' : Int) : Bool :=
  octave a b && octave a' b' && similarMotion a a' b b'

def allConsonant : List Int → List Int → Bool
  | [], [] => true
  | a :: as, b :: bs => consonant a b && allConsonant as bs
  | _, _ => false

def noParallelFifths : List Int → List Int → Bool
  | a :: a' :: as, b :: b' :: bs =>
      !parallelFifth a a' b b' && noParallelFifths (a' :: as) (b' :: bs)
  | _, _ => true

def noParallelOctaves : List Int → List Int → Bool
  | a :: a' :: as, b :: b' :: bs =>
      !parallelOctave a a' b b' && noParallelOctaves (a' :: as) (b' :: bs)
  | _, _ => true

def beginsPerfect (cf cp : List Int) : Bool :=
  match cf, cp with
  | a :: _, b :: _ => perfect a b
  | _, _ => false

def endsPerfect (cf cp : List Int) : Bool :=
  match cf.getLast?, cp.getLast? with
  | some a, some b => perfect a b
  | _, _ => false

/-- The three rules in the module comment, plus equal length at least 2. -/
def firstSpecies (cf cp : List Int) : Bool :=
  decide (cf.length = cp.length) && decide (2 ≤ cf.length) &&
    beginsPerfect cf cp && endsPerfect cf cp &&
    allConsonant cf cp && noParallelFifths cf cp && noParallelOctaves cf cp

/-
Textbook passage, written here. Cantus firmus C–D–E–G–A–G–F–E–C,
counterpoint an octave, a fifth, a third, a fifth, a third, a third, a
third, a third, an octave. Step 2 moves both voices up, from a third to a
fifth: a hidden fifth, allowed by the rules above.
-/
def textbookCF : List Int := [60, 62, 64, 67, 69, 67, 65, 64, 60]
def textbookCP : List Int := [72, 69, 67, 74, 72, 71, 69, 67, 72]

def parallelFifthsCF : List Int := [60, 62, 64]
def parallelFifthsCP : List Int := [67, 69, 71]

def parallelOctavesCF : List Int := [60, 62, 64]
def parallelOctavesCP : List Int := [72, 74, 76]

/-- A second in the middle. Not a bar of K.465. -/
def dissonanceCF : List Int := [60, 62, 60]
def dissonanceCP : List Int := [72, 63, 72]

theorem textbook_begins : beginsPerfect textbookCF textbookCP = true := by decide
theorem textbook_ends : endsPerfect textbookCF textbookCP = true := by decide
theorem textbook_consonant : allConsonant textbookCF textbookCP = true := by decide
theorem textbook_no_parallel_fifths : noParallelFifths textbookCF textbookCP = true := by decide
theorem textbook_no_parallel_octaves : noParallelOctaves textbookCF textbookCP = true := by decide
theorem textbook_first_species : firstSpecies textbookCF textbookCP = true := by decide

theorem parallel_fifths_rejected : firstSpecies parallelFifthsCF parallelFifthsCP = false := by
  decide

theorem parallel_octaves_rejected : firstSpecies parallelOctavesCF parallelOctavesCP = false := by
  decide

theorem dissonance_rejected : firstSpecies dissonanceCF dissonanceCP = false := by
  decide

end HouseLeanBuilds.Mozart
