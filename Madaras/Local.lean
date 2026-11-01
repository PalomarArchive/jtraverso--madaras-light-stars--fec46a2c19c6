/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib

/-!
# The local inequalities for light `3`-stars

A face gives each corner at a `3`-vertex the weight `w(a, b)`, where `a` and `b` are the degrees of
the two neighbours of that vertex along the face, capped at five:

| `w` | `3` | `4` | `5` |
|---|---|---|---|
| `3` | `1/5` | `1/4` | `3/10` |
| `4` | `1/4` | `1/2` | `1/4` |
| `5` | `3/10` | `1/4` | `2/15` |

All values are stored multiplied by `60`. A face of length `ℓ ∈ {5, 6, 7}` gives at most `ℓ - 4`
(`face5_check`, `face6_check`, `face7_check`), and a `3`-vertex without a light star receives at
least `1` from its three corners and its neighbours of degree at least five, which send `1/5` each
(`vertex_check`). All checks are by `decide`.
-/

@[expose] public section

namespace Madaras

/-- Degrees capped at five. -/
def cap5 (a : ℕ) : ℕ := if 5 ≤ a then 5 else a

/-- `60 w(a, b)` for capped degrees `a, b ∈ {3, 4, 5}`. -/
def w60 (a b : ℕ) : ℕ :=
  if a = 3 ∧ b = 3 then 12
  else if (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 3) then 15
  else if (a = 3 ∧ b = 5) ∨ (a = 5 ∧ b = 3) then 18
  else if a = 4 ∧ b = 4 then 30
  else if (a = 4 ∧ b = 5) ∨ (a = 5 ∧ b = 4) then 15
  else if a = 5 ∧ b = 5 then 8
  else 0

/-- `60 ×` the gift of a face to the corner at a vertex of capped degree `b` whose neighbours
along the face have capped degrees `a` and `c`. -/
def g60 (a b c : ℕ) : ℕ := if b = 3 then w60 a c else 0

/-- No light star at a `3`-vertex whose neighbours have capped degrees `a, b, c`. -/
def okStar (a b c : ℕ) : Bool :=
  !((a = 3 ∧ b = 3 ∧ c ≤ 4) || (a = 3 ∧ c = 3 ∧ b ≤ 4) || (b = 3 ∧ c = 3 ∧ a ≤ 4))

/-- `1` for a neighbour of degree at least five. -/
def big (a : ℕ) : ℕ := if a = 5 then 1 else 0

theorem face5_check : ∀ a b c d e : Fin 3,
    g60 (a + 3) (b + 3) (c + 3) + g60 (b + 3) (c + 3) (d + 3) + g60 (c + 3) (d + 3) (e + 3) +
      g60 (d + 3) (e + 3) (a + 3) + g60 (e + 3) (a + 3) (b + 3) ≤ 60 := by
  decide

theorem face6_check : ∀ a b c d e f : Fin 3,
    g60 (a + 3) (b + 3) (c + 3) + g60 (b + 3) (c + 3) (d + 3) + g60 (c + 3) (d + 3) (e + 3) +
      g60 (d + 3) (e + 3) (f + 3) + g60 (e + 3) (f + 3) (a + 3) + g60 (f + 3) (a + 3) (b + 3)
        ≤ 120 := by
  decide

set_option maxRecDepth 10000 in
theorem face7_check : ∀ a b c d e f g : Fin 3,
    g60 (a + 3) (b + 3) (c + 3) + g60 (b + 3) (c + 3) (d + 3) + g60 (c + 3) (d + 3) (e + 3) +
      g60 (d + 3) (e + 3) (f + 3) + g60 (e + 3) (f + 3) (g + 3) + g60 (f + 3) (g + 3) (a + 3) +
        g60 (g + 3) (a + 3) (b + 3) ≤ 180 := by
  decide

theorem vertex_check : ∀ a b c : Fin 3, okStar (a + 3) (b + 3) (c + 3) = true →
    60 ≤ w60 (a + 3) (b + 3) + w60 (b + 3) (c + 3) + w60 (c + 3) (a + 3) +
      12 * (big (a + 3) + big (b + 3) + big (c + 3)) := by
  decide

theorem g60_le (a b c : ℕ) : g60 a b c ≤ 30 := by
  unfold g60 w60
  split_ifs <;> omega

theorem cap5_ge {a : ℕ} (h : 3 ≤ a) : 3 ≤ cap5 a := by unfold cap5; split_ifs <;> omega

theorem cap5_le (a : ℕ) : cap5 a ≤ 5 := by unfold cap5; split_ifs <;> omega

theorem cap5_eq_three {a : ℕ} : cap5 a = 3 ↔ a = 3 := by unfold cap5; split_ifs <;> omega

theorem cap5_eq_five {a : ℕ} : cap5 a = 5 ↔ 5 ≤ a := by unfold cap5; split_ifs <;> omega

/-- A capped degree as an element of `Fin 3` shifted by three. -/
theorem toFin3 {a : ℕ} (h : 3 ≤ a) : ∃ x : Fin 3, (x : ℕ) + 3 = cap5 a :=
  ⟨⟨cap5 a - 3, by have := cap5_le a; omega⟩, by have := cap5_ge h; simp; omega⟩

end Madaras
