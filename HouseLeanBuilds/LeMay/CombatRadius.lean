import Mathlib.Tactic.NormNum

/-!
# LeMay — a B-29 combat radius, twice

Curtis LeMay's offer: prove a combat-radius calculation for a cited fuel
figure and for a deliberately false one. Both proofs go through. The
certificate checks the arithmetic. It does not check the fuel.

## The model

One burn rate, one cruise speed, a reserve held back, and an out-and-back,
so the radius is half the distance the usable fuel will fly:

```
radiusMiles = ((fuelGal − burnGph · reserveMin / 60) · cruiseMph) / (2 · burnGph)
```

Omitted on purpose: wind, altitude, climb, formation, bomb load, and the
difference between a planning figure and a flight.

## The inputs, and where they come from

Cited, from The 6th Bomb Group, "B-29 Performance"
(<http://philcrowther.com/6thBG/6bgb29_perf.html>), a secondary compilation,
not a Boeing flight-test report:

* standard total fuel load: 6,940 US gallons
* the page's own burn model: 475 gallons per hour at 220 miles per hour
* reserve: 40 minutes

That page prints an estimated range of 3,070 miles and a combat radius of
1,535 miles. The exact value of the model on those inputs is
`1533 + 47/57` miles (about 1533.82), and the range is twice that,
`3067 + 37/57` miles. `cited_ne_rounded_headline` rejects the identification
of the model with the printed 1,535. The certificate is the exact model.

Context, not used as the fuel input:

* Joe Baugher, "Boeing B-29 Superfortress"
  (<https://www.aircraftinformation.info/JB_AIF/usaf_bombers/b29_3.html>):
  early capacity 8,168 US gallons; 9,438 with the wing-center tanks.
* Kent G. Budge, Pacific War Encyclopedia, article "B-29 Superfortress"
  (kgbudge.com, pwencycl). 8,198 gallons early, 9,548 later.
  The URL is given on the navigation page. It is not written here, because
  the path contains the two characters that close a Lean block comment.
* A 1950 characteristics sheet transcribed at
  <https://nuclearcompanion.com/data/boeing-b-29-superfortress-specifications-1950/>
  gives a different profile (basic-mission fuel 47,196 lb at 6 lb/gal, and a
  combat radius of 1,843 nautical miles). Different mission, different number.

## The false figure

`5000` is not a B-29 fuel load used above. It is invented so the arithmetic
has a second, visibly different, input. `false_radius` checks. That is the
point of the offer.
-/

namespace HouseLeanBuilds.LeMay

/-- Combat radius in miles for the single-rate model in the module comment. -/
def combatRadius (fuelGal : ℚ) : ℚ :=
  ((fuelGal - (475 : ℚ) * ((40 : ℚ) / 60)) * 220) / (2 * 475)

/-- 6,940 US gallons, the 6th Bomb Group "standard total fuel load". -/
def fuelCited : ℚ := 6940

/-- Invented. Not a figure from the sources above. -/
def fuelDeliberatelyFalse : ℚ := 5000

theorem cited_radius : combatRadius fuelCited = 1533 + 47 / 57 := by
  unfold combatRadius fuelCited
  norm_num

theorem false_radius : combatRadius fuelDeliberatelyFalse = 1084 + 32 / 57 := by
  unfold combatRadius fuelDeliberatelyFalse
  norm_num

theorem cited_ne_false : combatRadius fuelCited ≠ combatRadius fuelDeliberatelyFalse := by
  unfold combatRadius fuelCited fuelDeliberatelyFalse
  norm_num

/-- The page's printed 1,535 miles is not the exact value of its own inputs. -/
theorem cited_ne_rounded_headline : combatRadius fuelCited ≠ 1535 := by
  unfold combatRadius fuelCited
  norm_num

/-- The same cited identity, in `Nat`, so the arithmetic does not depend on `norm_num`.

`radius = numer / denom` with `numer = (fuel·60 − burn·reserveMin)·speed` and
`denom = 2·burn·60`. For 6,940 gallons, `numer = (1533·57 + 47)·1000` and
`denom = 57·1000`, so the radius is `(1533·57 + 47) / 57` miles. -/
theorem cited_nat :
    (6940 * 60 - 475 * 40) * 220 = (1533 * 57 + 47) * 1000 ∧
      2 * 475 * 60 = 57 * 1000 := by
  decide

theorem false_nat :
    (5000 * 60 - 475 * 40) * 220 = (1084 * 57 + 32) * 1000 ∧
      2 * 475 * 60 = 57 * 1000 := by
  decide

end HouseLeanBuilds.LeMay
