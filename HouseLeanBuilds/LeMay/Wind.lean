import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import HouseLeanBuilds.LeMay.CombatRadius

/-!
# LeMay — what a steady wind does to an out-and-back

`CombatRadius` leaves the wind out on purpose. This file puts one wind back
in, and only that: a wind of constant speed, parallel to the track.

High-altitude winds over Japan in 1944–45 troubled XXI Bomber Command.
Nothing here is a measurement of those winds.

## The model

`T > 0` is endurance in hours: usable fuel divided by one burn rate.
`v > 0` is true airspeed. `w` is the wind speed along the track, with
`0 ≤ w < v`. Outbound groundspeed is `v − w` and the return is `v + w`,
or the two legs swapped. The radius `R` is the distance `d` such that

```
d / (v − w) + d / (v + w) = T
```

Airspeed and burn do not change. There is no climb, no crosswind, and no
change of weight. Lean checks these steps. It does not check the model,
the premises, or the data.

## What is proved

* `windRadius_closed_form`, `windRadius_time`. That distance is
  `R = T * (v^2 − w^2) / (2 * v)`.
* `windRadius_symmetric`. Headwind out and tailwind back give the same
  radius as the swap.
* `windRadius_le_stillAir`. `R ≤ T * v / 2`, the still-air radius
  (`windRadius_stillAir`), with equality if and only if `w = 0`.
  A steady wind never lengthens an out-and-back. It only costs.
* `windRadius_strictAntiOn`. On `0 ≤ w < v`, `R` is strictly decreasing
  in `w`.

`stillAir_eq_combatRadius` says the case `w = 0` is the formula in
`CombatRadius`. The numbers use that file's cited inputs: 6,940 gallons,
475 gallons per hour, a 40 minute reserve, and 220 miles per hour.
`windIllustrative` is 40 miles per hour. It is a round figure, not a
sourced 1944–45 jet-stream measurement.
-/

namespace HouseLeanBuilds.LeMay

/-- Hours of usable fuel at one burn rate: `(fuel − burn · reserveMin / 60) / burn`. -/
def endurance (fuelGal burnGph reserveMin : ℚ) : ℚ :=
  (fuelGal - burnGph * (reserveMin / 60)) / burnGph

/-- Usable hours implied by the cited inputs of `combatRadius`. -/
def enduranceCited : ℚ :=
  endurance fuelCited 475 40

/-- True airspeed in the cited cruise model, miles per hour. -/
def airspeedCited : ℚ :=
  220

/-- Illustrative along-track wind, miles per hour.

Not a sourced 1944–45 jet-stream measurement. A round figure, so the
arithmetic can be read off the page. -/
def windIllustrative : ℚ :=
  40

/-- Out-and-back radius `T * (v^2 − w^2) / (2 * v)`. -/
def windRadius (T v w : ℚ) : ℚ :=
  T * (v ^ 2 - w ^ 2) / (2 * v)

/-- Distance whose legs at groundspeeds `gOut` and `gBack` consume endurance `T`. -/
def radiusOfLegs (T gOut gBack : ℚ) : ℚ :=
  T * gOut * gBack / (gOut + gBack)

/-- Swapping the two groundspeeds does not change the radius. -/
theorem radiusOfLegs_symm (T gOut gBack : ℚ) :
    radiusOfLegs T gOut gBack = radiusOfLegs T gBack gOut := by
  unfold radiusOfLegs
  rw [mul_right_comm T gOut gBack, add_comm gOut gBack]

/-- Headwind on the way out and tailwind on the way back give the same radius
as tailwind out and headwind back, and both equal `windRadius`. -/
theorem windRadius_symmetric (T v w : ℚ) :
    windRadius T v w = radiusOfLegs T (v - w) (v + w) ∧
      radiusOfLegs T (v - w) (v + w) = radiusOfLegs T (v + w) (v - w) := by
  constructor
  · unfold windRadius radiusOfLegs
    have hsum : (v - w) + (v + w) = 2 * v := by ring
    have hprod : (v - w) * (v + w) = v ^ 2 - w ^ 2 := by ring
    rw [hsum]
    have hassoc : T * (v - w) * (v + w) = T * ((v - w) * (v + w)) := by ring
    rw [hassoc, hprod]
  · exact radiusOfLegs_symm T (v - w) (v + w)

/-- The two-leg formula meets the endurance: `d / gOut + d / gBack = T`. -/
theorem radiusOfLegs_time (T gOut gBack : ℚ) (ho : gOut ≠ 0) (hb : gBack ≠ 0)
    (hs : gOut + gBack ≠ 0) :
    radiusOfLegs T gOut gBack / gOut + radiusOfLegs T gOut gBack / gBack = T := by
  unfold radiusOfLegs
  have hden : (gOut + gBack) * gOut ≠ 0 := mul_ne_zero hs ho
  have hden' : (gOut + gBack) * gBack ≠ 0 := mul_ne_zero hs hb
  have h1 :
      (T * gOut * gBack / (gOut + gBack)) / gOut = T * gBack / (gOut + gBack) := by
    rw [div_div, div_eq_div_iff hden hs]
    ring
  have h2 :
      (T * gOut * gBack / (gOut + gBack)) / gBack = T * gOut / (gOut + gBack) := by
    rw [div_div, div_eq_div_iff hden' hs]
    ring
  rw [h1, h2, ← add_div, div_eq_iff hs]
  ring

/-- `windRadius` is the distance flown out and back in endurance `T`. -/
theorem windRadius_time (T v w : ℚ) (hv : 0 < v) (hw0 : 0 ≤ w) (hw : w < v) :
    windRadius T v w / (v - w) + windRadius T v w / (v + w) = T := by
  have hsub : v - w ≠ 0 := by linarith
  have hadd : v + w ≠ 0 := by linarith
  have hsum : (v - w) + (v + w) ≠ 0 := by linarith
  rw [(windRadius_symmetric T v w).1]
  exact radiusOfLegs_time T (v - w) (v + w) hsub hadd hsum

/-- A distance that uses up the endurance is `T * (v^2 − w^2) / (2 * v)`. -/
theorem windRadius_closed_form (T v w d : ℚ) (hv : 0 < v) (hw0 : 0 ≤ w) (hw : w < v)
    (h : d / (v - w) + d / (v + w) = T) :
    d = windRadius T v w := by
  have hsub : v - w ≠ 0 := by linarith
  have hadd : v + w ≠ 0 := by linarith
  have h2 : (2 : ℚ) ≠ 0 := by norm_num
  have hden : (2 : ℚ) * v ≠ 0 := mul_ne_zero h2 (ne_of_gt hv)
  have hsq : v ^ 2 - w ^ 2 ≠ 0 := by
    have hprod : v ^ 2 - w ^ 2 = (v - w) * (v + w) := by ring
    rw [hprod]
    exact mul_ne_zero hsub hadd
  have hmul : d * (1 / (v - w) + 1 / (v + w)) = T := by
    calc
      d * (1 / (v - w) + 1 / (v + w))
          = d * (1 / (v - w)) + d * (1 / (v + w)) := by ring
      _ = d / (v - w) + d / (v + w) := by rw [← div_eq_mul_one_div, ← div_eq_mul_one_div]
      _ = T := h
  have hcoeff : 1 / (v - w) + 1 / (v + w) = (2 * v) / (v ^ 2 - w ^ 2) := by
    rw [one_div_add_one_div hsub hadd]
    have hsum : (v - w) + (v + w) = 2 * v := by ring
    have hprod : (v - w) * (v + w) = v ^ 2 - w ^ 2 := by ring
    rw [hsum, hprod]
  have hdiv : d * (2 * v) / (v ^ 2 - w ^ 2) = T := by
    calc
      d * (2 * v) / (v ^ 2 - w ^ 2) = d * ((2 * v) / (v ^ 2 - w ^ 2)) := by
        rw [← mul_div_assoc']
      _ = d * (1 / (v - w) + 1 / (v + w)) := by rw [← hcoeff]
      _ = T := hmul
  have hd : d * (2 * v) = T * (v ^ 2 - w ^ 2) := by
    have hscaled := congrArg (fun x : ℚ => x * (v ^ 2 - w ^ 2)) hdiv
    rwa [div_mul_cancel₀ _ hsq] at hscaled
  unfold windRadius
  rw [eq_div_iff hden]
  exact hd

/-- At zero wind the closed form is the still-air radius `T * v / 2`. -/
theorem windRadius_stillAir (T v : ℚ) (hv : v ≠ 0) :
    windRadius T v 0 = T * v / 2 := by
  unfold windRadius
  have h2 : (2 : ℚ) ≠ 0 := by norm_num
  rw [div_eq_div_iff (mul_ne_zero h2 hv) h2]
  ring

/-- A steady wind never helps an out-and-back: `R ≤ T * v / 2`, with equality
if and only if `w = 0`. The gap is `T * w^2 / (2 * v)`. -/
theorem windRadius_le_stillAir (T v w : ℚ) (hT : 0 < T) (hv : 0 < v) :
    windRadius T v w ≤ T * v / 2 ∧ (windRadius T v w = T * v / 2 ↔ w = 0) := by
  have h2 : (2 : ℚ) ≠ 0 := by norm_num
  have hden : (2 : ℚ) * v ≠ 0 := mul_ne_zero h2 (ne_of_gt hv)
  have hpos : 0 < (2 : ℚ) * v := mul_pos (by norm_num) hv
  unfold windRadius
  have hstill : T * v / 2 = T * v ^ 2 / ((2 : ℚ) * v) := by
    rw [div_eq_div_iff h2 hden]
    ring
  have hdiff :
      T * v / 2 - T * (v ^ 2 - w ^ 2) / ((2 : ℚ) * v) = T * w ^ 2 / ((2 : ℚ) * v) := by
    rw [hstill, ← sub_div]
    congr 1
    ring
  constructor
  · rw [← sub_nonneg, hdiff]
    exact div_nonneg (mul_nonneg (le_of_lt hT) (sq_nonneg w)) (le_of_lt hpos)
  · constructor
    · intro heq
      have hz : T * v / 2 - T * (v ^ 2 - w ^ 2) / ((2 : ℚ) * v) = 0 :=
        sub_eq_zero.mpr heq.symm
      rw [hdiff] at hz
      have hmul0 : T * w ^ 2 = 0 := by
        have hscaled := congrArg (fun x : ℚ => x * ((2 : ℚ) * v)) hz
        rwa [div_mul_cancel₀ _ hden, zero_mul] at hscaled
      rcases mul_eq_zero.mp hmul0 with hT0 | hwsq
      · exact absurd hT0 (ne_of_gt hT)
      · exact sq_eq_zero_iff.mp hwsq
    · intro hw
      subst hw
      rw [div_eq_div_iff hden h2]
      ring

/-- Inside the model, `0 ≤ w < v`, the radius is a positive distance. -/
theorem windRadius_pos (T v w : ℚ) (hT : 0 < T) (hv : 0 < v) (hw0 : 0 ≤ w) (hw : w < v) :
    0 < windRadius T v w := by
  unfold windRadius
  have hden : 0 < (2 : ℚ) * v := mul_pos (by norm_num) hv
  have hsq : w ^ 2 < v ^ 2 := by
    rw [sq_lt_sq, abs_of_nonneg hw0, abs_of_nonneg (le_of_lt hv)]
    exact hw
  have hnum : 0 < T * (v ^ 2 - w ^ 2) := mul_pos hT (by linarith)
  exact div_pos hnum hden

/-- On nonnegative winds, a stronger wind gives a strictly shorter radius. -/
theorem windRadius_strictAnti (T v w₁ w₂ : ℚ) (hT : 0 < T) (hv : 0 < v) (hw₁ : 0 ≤ w₁)
    (hw₂ : 0 ≤ w₂) (hlt : w₁ < w₂) :
    windRadius T v w₂ < windRadius T v w₁ := by
  unfold windRadius
  have hden : 0 < (2 : ℚ) * v := mul_pos (by norm_num) hv
  have hsq : w₁ ^ 2 < w₂ ^ 2 := by
    rw [sq_lt_sq, abs_of_nonneg hw₁, abs_of_nonneg hw₂]
    exact hlt
  have hnum : T * (v ^ 2 - w₂ ^ 2) < T * (v ^ 2 - w₁ ^ 2) :=
    mul_lt_mul_of_pos_left (by linarith) hT
  exact div_lt_div_of_pos_right hnum hden

/-- `R` is strictly decreasing in `w` on `[0, v)`. -/
theorem windRadius_strictAntiOn (T v : ℚ) (hT : 0 < T) (hv : 0 < v) :
    StrictAntiOn (windRadius T v) (Set.Ico (0 : ℚ) v) := by
  intro w₁ hw₁ w₂ hw₂ hlt
  exact windRadius_strictAnti T v w₁ w₂ hT hv hw₁.1 hw₂.1 hlt

/-- Zero wind in this file is the radius `combatRadius` already computes. -/
theorem stillAir_eq_combatRadius (fuel : ℚ) :
    windRadius (endurance fuel 475 40) airspeedCited 0 = combatRadius fuel := by
  unfold windRadius endurance combatRadius airspeedCited
  have h475 : (475 : ℚ) ≠ 0 := by norm_num
  have h220 : (220 : ℚ) ≠ 0 := by norm_num
  have h2 : (2 : ℚ) ≠ 0 := by norm_num
  have h60 : (60 : ℚ) ≠ 0 := by norm_num
  field_simp [h475, h220, h2, h60]
  ring

/-- Cited endurance, from 6,940 gal minus 40 minutes at 475 gph. -/
theorem enduranceCited_eq : enduranceCited = 3974 / 285 := by
  unfold enduranceCited endurance fuelCited
  norm_num

/-- The cited inputs at zero wind are the radius already proved in `CombatRadius`. -/
theorem cited_stillAir_radius :
    windRadius enduranceCited airspeedCited 0 = 1533 + 47 / 57 := by
  have h0 : windRadius enduranceCited airspeedCited 0 = combatRadius fuelCited :=
    stillAir_eq_combatRadius fuelCited
  rw [h0]
  exact cited_radius

/-- The illustrative 40 mph wind, on the cited endurance and 220 mph airspeed.

The wind is not a 1944–45 measurement. See `windIllustrative`. -/
theorem illustrative_wind_radius :
    windRadius enduranceCited airspeedCited windIllustrative = 1483 + 25 / 209 := by
  unfold windRadius enduranceCited endurance airspeedCited windIllustrative fuelCited
  norm_num

/-- The same illustrative point satisfies the out-and-back time equation. -/
theorem illustrative_wind_time :
    windRadius enduranceCited airspeedCited windIllustrative /
        (airspeedCited - windIllustrative) +
      windRadius enduranceCited airspeedCited windIllustrative /
        (airspeedCited + windIllustrative) =
      enduranceCited := by
  exact windRadius_time enduranceCited airspeedCited windIllustrative
    (by unfold airspeedCited; norm_num)
    (by unfold windIllustrative; norm_num)
    (by unfold airspeedCited windIllustrative; norm_num)

/-- Forty illustrative miles per hour of wind shortens the cited still-air radius. -/
theorem illustrative_wind_lt_cited :
    windRadius enduranceCited airspeedCited windIllustrative < combatRadius fuelCited := by
  have hT : 0 < enduranceCited := by
    rw [enduranceCited_eq]
    norm_num
  have hv : 0 < airspeedCited := by
    unfold airspeedCited
    norm_num
  have hlt :=
    windRadius_strictAnti enduranceCited airspeedCited 0 windIllustrative hT hv le_rfl
      (by unfold windIllustrative; norm_num) (by unfold windIllustrative; norm_num)
  have h0 : windRadius enduranceCited airspeedCited 0 = combatRadius fuelCited :=
    stillAir_eq_combatRadius fuelCited
  rwa [h0] at hlt

/-- `3974 / 285 = (6940·60 − 475·40) / (475·60)`, the cited endurance, in `Nat`. -/
theorem endurance_cited_nat :
    (6940 * 60 - 475 * 40) * 285 = 3974 * (475 * 60) := by
  decide

/-- The illustrative radius in `Nat`: `T · (220·220 − 40·40) / (2 · 220) = 1483 + 25/209`,
with `T = (6940·60 − 475·40) / (475·60)`. -/
theorem illustrative_wind_nat :
    (6940 * 60 - 475 * 40) * (220 * 220 - 40 * 40) * 209 =
      (2 * 220 * 475 * 60) * (1483 * 209 + 25) := by
  decide

end HouseLeanBuilds.LeMay
