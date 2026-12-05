import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Newton — Principia, Book I, Proposition 1, with Émilie du Châtelet's note

Isaac Newton's offer, and Émilie du Châtelet's: a modest Lean reading of
"equal areas in equal times" under a central force, and a list of the
Mathlib facts it consumes. Vis viva, she asked to say, was settled by
experiment, not by this deduction.

## The statement that is proved

Let a planar motion have coordinates `x, y : ℝ → ℝ`. Write `′` for
Mathlib's `deriv`. The angular momentum is

```
L(t) = x(t) · y′(t) − y(t) · x′(t)
```

and the areal velocity in this file is `L(t) / 2`. That factor of one half
is the usual identification `dA = ½(x dy − y dx)`. It is a definition here.
It is not a theorem about Jordan measure.

The acceleration is central at `t` when there is a scalar `μ` with
`x″(t) = μ · x(t)` and `y″(t) = μ · y(t)`. Attraction and repulsion both
count. At the origin this requires the acceleration itself to vanish.

**Theorem** (`angMom_eq_of_central`). If `a < b`, the coordinates are twice
differentiable on the open interval, `L` (computed with `deriv`) is
continuous on the closed interval, and the acceleration is central on the
open interval, then `L(a) = L(b)`. Therefore the areal velocities at the
endpoints agree (`arealVelocity_eq_of_central`).

The derivative computation gives both directions locally:
`L′(t) = x y″ − y x″`, so a central acceleration makes `L′` vanish, and a
vanishing cross product off the origin makes the acceleration central
(`central_of_cross`). The global form of Newton's Proposition 2 — constant
areas imply a central force — is not assembled here. What is proved toward
it is the pointwise converse, away from the center.

## Mathlib facts consumed

Called by name in the proofs:

* `DifferentiableAt.hasDerivAt` — `HasDerivAt` is a limit: the difference
  quotient tends to the derivative (`Mathlib.Analysis.Calculus.Deriv.Basic`,
  reached through `Deriv.Mul` and `Deriv.Add`).
* `HasDerivAt.mul` — the product rule (`Mathlib.Analysis.Calculus.Deriv.Mul`),
  from the Fréchet product rule.
* `HasDerivAt.sub` — (`Mathlib.Analysis.Calculus.Deriv.Add`).
* `HasDerivAt.deriv` — `deriv` agrees with a derivative that `HasDerivAt` supplies.
* `exists_deriv_eq_slope` — Lagrange's mean value theorem
  (`Mathlib.Analysis.Calculus.Deriv.MeanValue`). This is the limit fact that
  turns `L′ = 0` into `L(a) = L(b)`. Its proof in Mathlib goes through
  Cauchy's form and a vanishing-derivative lemma at an interior extremum,
  so it uses the completeness of `ℝ`.
* `ring`, for the two cancellations: the cross terms `x′ y′ − y′ x′`, and
  `x (μ y) − y (μ x)`.
* `div_eq_zero_iff`, `sub_ne_zero`, `ne_of_lt`, `sub_eq_zero`, for reading
  a zero slope as equal endpoint values.
* In the pointwise converse: `mul_div_cancel₀` and `div_mul_cancel₀` are not
  required by name if `field_simp` closes the goal; whatever the build
  records under `#print axioms` is the footprint, and the module docstring
  is not that printout. The audit file is.

`#print axioms` on the main theorems is recorded by
`HouseLeanBuilds.WuZetian` into `docs/axioms/newton.txt`. Expect the
standard three (`propext`, `Classical.choice`, `Quot.sound`) or some of
them: `ℝ` is a quotient, and the mean value theorem picks a point. A
`decide` proof of a finite table does not have this footprint. That
difference is part of the result.

## What is left out

* Newton's own argument: equal-time inertial segments, equal triangular
  areas, a central impulse that does not change the area, then a limit of
  polygons. This file is the smooth reading.
* The planarity clause of Proposition 1. The motion is given as a plane
  curve. Nothing proves it stays in a plane.
* Corners, impacts, and any path that is not twice differentiable on the
  open interval. Continuity of `L` up to the endpoints is a hypothesis,
  because `deriv` at an endpoint where the derivative was not assumed would
  be a junk value.
* The global converse (Proposition 2) as a single theorem.
* Vis viva. See the note below.
* The hyperreal development in
  <https://github.com/drewarrowood/newton-leibniz-infinitesimals>.
  This file is not a port of that one, and it does not compare proof length.

## Émilie du Châtelet's note

The certificate is a deduction inside a smooth model. It does not settle
what the quantity of motion is. In the commentary published with her French
Principia (*Principes mathématiques de la philosophie naturelle*, 1759) and
in the *Institutions de physique*, the conserved quantity in elastic
collision — vis viva, proportional to `mv²` — is not settled by renaming
Newton's definitions. The experiments (Willem 's Gravesande's balls in clay,
among others) are what she treated as deciding it. Nothing in this file
formalizes vis viva, a collision, or a measurement. A passing build says
nothing about them.
-/

open Set

noncomputable section

namespace HouseLeanBuilds.Newton

/-- Pointwise twice differentiability: each coordinate and its first derivative
are differentiable, so `deriv` at `t` is the actual derivative. -/
structure TwiceDiffAt (x y : ℝ → ℝ) (t : ℝ) : Prop where
  dx : DifferentiableAt ℝ x t
  dy : DifferentiableAt ℝ y t
  dvx : DifferentiableAt ℝ (deriv x) t
  dvy : DifferentiableAt ℝ (deriv y) t

/-- Central acceleration: the second derivative is a scalar times the position. -/
def CentralAt (x y : ℝ → ℝ) (t : ℝ) : Prop :=
  ∃ μ : ℝ, deriv (deriv x) t = μ * x t ∧ deriv (deriv y) t = μ * y t

/-- Planar angular momentum `x y′ − y x′`. -/
def angMom (x y : ℝ → ℝ) : ℝ → ℝ :=
  fun t => x t * deriv y t - y t * deriv x t

/-- Areal velocity, half the angular momentum. The one-half is the sector-speed
convention `dA = ½(x dy − y dx)`, taken as a definition. -/
def arealVelocity (x y : ℝ → ℝ) : ℝ → ℝ :=
  fun t => angMom x y t / 2

theorem hasDerivAt_angMom {x y : ℝ → ℝ} {t : ℝ} (h : TwiceDiffAt x y t) :
    HasDerivAt (angMom x y)
      (x t * deriv (deriv y) t - y t * deriv (deriv x) t) t := by
  have hx := h.dx.hasDerivAt
  have hy := h.dy.hasDerivAt
  have hvx := h.dvx.hasDerivAt
  have hvy := h.dvy.hasDerivAt
  suffices HasDerivAt (angMom x y)
      ((deriv x t * deriv y t + x t * deriv (deriv y) t) -
        (deriv y t * deriv x t + y t * deriv (deriv x) t)) t by
    convert this using 1
    ring
  unfold angMom
  exact (hx.mul hvy).sub (hy.mul hvx)

theorem deriv_angMom {x y : ℝ → ℝ} {t : ℝ} (h : TwiceDiffAt x y t) :
    deriv (angMom x y) t =
      x t * deriv (deriv y) t - y t * deriv (deriv x) t :=
  (hasDerivAt_angMom h).deriv

theorem deriv_angMom_of_central {x y : ℝ → ℝ} {t : ℝ}
    (h : TwiceDiffAt x y t) (hc : CentralAt x y t) :
    deriv (angMom x y) t = 0 := by
  rcases hc with ⟨μ, hx, hy⟩
  rw [deriv_angMom h, hx, hy]
  ring

/-- Off the origin, a vanishing cross product of position and acceleration
is a central acceleration. This is the pointwise form of the converse. -/
theorem central_of_cross {x y : ℝ → ℝ} {t : ℝ}
    (hcross : x t * deriv (deriv y) t - y t * deriv (deriv x) t = 0)
    (hpos : x t ^ 2 + y t ^ 2 ≠ 0) : CentralAt x y t := by
  have hxy : x t * deriv (deriv y) t = y t * deriv (deriv x) t := sub_eq_zero.mp hcross
  let xx := x t
  let yy := y t
  let ax := deriv (deriv x) t
  let ay := deriv (deriv y) t
  have hxy' : xx * ay = yy * ax := by simpa [xx, yy, ax, ay] using hxy
  let μ := (xx * ax + yy * ay) / (xx ^ 2 + yy ^ 2)
  refine ⟨μ, ?_, ?_⟩
  · have hmul : ax * (xx ^ 2 + yy ^ 2) = (xx * ax + yy * ay) * xx := by
      calc
        ax * (xx ^ 2 + yy ^ 2) = ax * xx ^ 2 + ax * yy ^ 2 := by ring
        _ = xx * ax * xx + (yy * ax) * yy := by ring
        _ = xx * ax * xx + (xx * ay) * yy := by rw [← hxy']
        _ = (xx * ax + yy * ay) * xx := by ring
    have : ax = μ * xx := by
      unfold μ
      rw [div_mul_eq_mul_div₀]
      apply mul_right_cancel₀ hpos
      rw [div_mul_cancel₀ _ hpos]
      exact hmul
    simpa [xx] using this
  · have hmul : ay * (xx ^ 2 + yy ^ 2) = (xx * ax + yy * ay) * yy := by
      calc
        ay * (xx ^ 2 + yy ^ 2) = ay * xx ^ 2 + ay * yy ^ 2 := by ring
        _ = (xx * ay) * xx + yy * ay * yy := by ring
        _ = (yy * ax) * xx + yy * ay * yy := by rw [hxy']
        _ = (xx * ax + yy * ay) * yy := by ring
    have : ay = μ * yy := by
      unfold μ
      rw [div_mul_eq_mul_div₀]
      apply mul_right_cancel₀ hpos
      rw [div_mul_cancel₀ _ hpos]
      exact hmul
    simpa [yy] using this

theorem angMom_eq_of_central {x y : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hC2 : ∀ t ∈ Ioo a b, TwiceDiffAt x y t)
    (hcont : ContinuousOn (angMom x y) (Icc a b))
    (hcent : ∀ t ∈ Ioo a b, CentralAt x y t) :
    angMom x y a = angMom x y b := by
  have hdiff : DifferentiableOn ℝ (angMom x y) (Ioo a b) := by
    intro t ht
    exact (hasDerivAt_angMom (hC2 t ht)).differentiableAt.differentiableWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (angMom x y) hab hcont hdiff
  have hzero : deriv (angMom x y) c = 0 :=
    deriv_angMom_of_central (hC2 c hc) (hcent c hc)
  have hdiv : (angMom x y b - angMom x y a) / (b - a) = 0 := by
    simpa [hzero] using hslope.symm
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (ne_of_lt hab).symm
  have hsub : angMom x y b - angMom x y a = 0 :=
    (div_eq_zero_iff.mp hdiv).resolve_right hba
  exact (sub_eq_zero.mp hsub).symm

theorem arealVelocity_eq_of_central {x y : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hC2 : ∀ t ∈ Ioo a b, TwiceDiffAt x y t)
    (hcont : ContinuousOn (angMom x y) (Icc a b))
    (hcent : ∀ t ∈ Ioo a b, CentralAt x y t) :
    arealVelocity x y a = arealVelocity x y b := by
  unfold arealVelocity
  rw [angMom_eq_of_central hab hC2 hcont hcent]

end HouseLeanBuilds.Newton

end
