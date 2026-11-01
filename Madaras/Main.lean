/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Madaras.Discharging

/-!
# Madaras (2004), Theorem 1.1

`light_star3`: in every plane map of a finite simple graph of minimum degree at least three whose
faces all have length at least five, some vertex of degree three has two neighbours of degree three
and a third neighbour of degree at most four.
-/

@[expose] public section

namespace Madaras

open Equiv Equiv.Perm LeanPool.K5MinorFreeChoosability Kotzig Borodin

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- No face of length at most four gives faces of length at least five. -/
theorem five_le_fLen (M : PlaneMap G)
    (hF : ∀ (d : G.Dart) (k : ℕ), 0 < k → k ≤ 4 → (M.facePerm ^ k) d ≠ d) (x : G.Dart) :
    5 ≤ fLen M x := by
  by_contra h
  push Not at h
  have hpos : 0 < fLen M x := card_cls_pos _ x
  exact hF x (fLen M x) hpos (by omega) (pow_card_cls M.facePerm x)

/-- **Madaras (2004), Theorem 1.1.** -/
theorem light_star3 [Nonempty V] (M : PlaneMap G) (hδ : ∀ v, 3 ≤ G.degree v)
    (hF : ∀ (d : G.Dart) (k : ℕ), 0 < k → k ≤ 4 → (M.facePerm ^ k) d ≠ d) :
    ∃ x a b c : V, G.Adj x a ∧ G.Adj x b ∧ G.Adj x c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      G.degree x = 3 ∧ G.degree a = 3 ∧ G.degree b = 3 ∧ G.degree c ≤ 4 := by
  by_contra hcon
  refine exists_light_star3 M hδ (five_le_fLen M hF) (fun x a b c hxa hxb hxc hab hac hbc hx h => ?_)
  exact hcon ⟨x, a, b, c, hxa, hxb, hxc, hab, hac, hbc, hx, h⟩

end Madaras
