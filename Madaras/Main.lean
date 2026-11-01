/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Madaras.Faces

/-!
# Madaras (2004), Theorems 1.1 and 1.3

`light_star3`: in every plane map of a finite simple graph of minimum degree at least three whose
faces all have length at least five, some vertex of degree three has two neighbours of degree three
and a third neighbour of degree at most four.

`light_pair`: in the same setting, some face of length five shares an edge with a face of length
at most six such that all vertices of both faces have degree at most nine.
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

/-- **Madaras (2004), Theorem 1.3.** -/
theorem light_pair [Nonempty V] (M : PlaneMap G) (hδ : ∀ v, 3 ≤ G.degree v)
    (hF : ∀ (d : G.Dart) (k : ℕ), 0 < k → k ≤ 4 → (M.facePerm ^ k) d ≠ d) :
    ∃ d : G.Dart, (M.facePerm ^ 5) d = d ∧
      (∃ k : ℕ, 0 < k ∧ k ≤ 6 ∧ (M.facePerm ^ k) d.symm = d.symm) ∧
      (∀ k : ℕ, G.degree ((M.facePerm ^ k) d).fst ≤ 9) ∧
      (∀ k : ℕ, G.degree ((M.facePerm ^ k) d.symm).fst ≤ 9) := by
  by_contra hcon
  refine exists_light_pair M hδ (five_le_fLen M hF) (fun x h5 h6 hA hB => hcon ⟨x, ?_, ?_, ?_, ?_⟩)
  · have := pow_card_cls M.facePerm x
    unfold fLen at h5
    rwa [h5] at this
  · exact ⟨fLen M x.symm, card_cls_pos _ _, h6, pow_card_cls M.facePerm x.symm⟩
  · exact fun k => hA _ (mem_cls.2 ⟨(k : ℤ), by simp⟩)
  · exact fun k => hB _ (mem_cls.2 ⟨(k : ℤ), by simp⟩)

end Madaras
