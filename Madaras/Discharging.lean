/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Lebesgue.Discharging
public import Madaras.Local

/-!
# Light `3`-stars in plane maps of minimum face length five

Let `M` be a plane map of a finite simple graph of minimum degree at least three whose faces have
length at least five. The charges `deg v - 4` on vertices and `ℓ - 4` on faces sum to `-8 K < 0`
(two thirds of `Kotzig.sum_charge`, dart by dart). Move charge as follows:

* every face gives each corner at a `3`-vertex the weight `w(a, b)` of `Madaras.Local`, where `a`
  and `b` are the degrees of the two neighbours along the face;
* every vertex of degree at least five gives `1/5` to each `3`-neighbour.

Faces stay nonnegative (`face_orbit_nonneg`), vertices of degree at least four stay nonnegative,
and a `3`-vertex none of whose neighbour triples is `(3, 3, ≤ 4)` ends with at least `0`
(`vertex_nonneg`). Hence some `3`-vertex has two `3`-neighbours and a third neighbour of degree at
most four (`exists_light_star3`).
-/

@[expose] public section

namespace Madaras

open Equiv Equiv.Perm LeanPool.K5MinorFreeChoosability Kotzig Borodin Lebesgue

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- No light star: no `3`-vertex has three distinct neighbours of degrees `3`, `3` and `≤ 4`. -/
def NoStar3 : Prop :=
  ∀ x a b c : V, G.Adj x a → G.Adj x b → G.Adj x c → a ≠ b → a ≠ c → b ≠ c →
    G.degree x = 3 → ¬ (G.degree a = 3 ∧ G.degree b = 3 ∧ G.degree c ≤ 4)

variable (M : PlaneMap G)

/-- The gift of the face of `x` to the corner at the head of `x` (between `x.fst` and
`(facePerm x).snd`). -/
noncomputable def gift (x : G.Dart) : ℚ :=
  (g60 (cap5 (G.degree x.fst)) (cap5 (G.degree x.snd)) (cap5 (G.degree (M.facePerm x).snd)) : ℚ) / 60

/-- What the tail of `d` gives to its head. -/
noncomputable def give (d : G.Dart) : ℚ :=
  if 5 ≤ G.degree d.fst ∧ G.degree d.snd = 3 then 1 / 5 else 0

theorem gift_nonneg (x : G.Dart) : 0 ≤ gift M x := by unfold gift; positivity

theorem gift_le (x : G.Dart) : gift M x ≤ 1 / 2 := by
  unfold gift
  have := g60_le (cap5 (G.degree x.fst)) (cap5 (G.degree x.snd))
    (cap5 (G.degree (M.facePerm x).snd))
  rw [div_le_iff₀ (by norm_num)]
  have : ((g60 (cap5 (G.degree x.fst)) (cap5 (G.degree x.snd))
    (cap5 (G.degree (M.facePerm x).snd)) : ℕ) : ℚ) ≤ 30 := by exact_mod_cast this
  linarith

/-! ### The total charge -/

theorem sum_charge4 :
    ∑ d : G.Dart, ((1 - 4 / (G.degree d.fst : ℚ)) + (1 - 4 / (fLen M d : ℚ))) =
      -8 * (numComponents M.rot (dartSymm G) : ℚ) := by
  have h := sum_charge M
  have : ∀ d : G.Dart, ((1 - 4 / (G.degree d.fst : ℚ)) + (1 - 4 / (fLen M d : ℚ))) =
      2 / 3 * ((1 - 6 / (G.degree d.fst : ℚ)) + (2 - 6 / (fLen M d : ℚ))) := fun d => by ring
  rw [Finset.sum_congr rfl (fun d _ => this d), ← Finset.mul_sum, h]
  ring

theorem sum_split :
    ∑ d : G.Dart, ((1 - 4 / (G.degree d.fst : ℚ)) + (1 - 4 / (fLen M d : ℚ))) =
      ∑ d : G.Dart, ((1 - 4 / (G.degree d.fst : ℚ)) + give d.symm - give d + gift M d.symm) +
      ∑ x : G.Dart, ((1 - 4 / (fLen M x : ℚ)) - gift M x) := by
  have h1 : ∑ d : G.Dart, give d.symm = ∑ d : G.Dart, give d :=
    Equiv.sum_comp (dartSymm G) give
  have h2 : ∑ d : G.Dart, gift M d.symm = ∑ d : G.Dart, gift M d :=
    Equiv.sum_comp (dartSymm G) (gift M)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [h1, h2]
  ring

/-! ### Faces -/

/-- An orbit of a permutation, enumerated by the powers. -/
theorem cls_eq_image {α : Type*} [Fintype α] [DecidableEq α] (π : Perm α) (y : α) :
    cls (SameCycle.setoid π) y = (Finset.range (cls (SameCycle.setoid π) y).card).image
      (fun i => (π ^ i) y) ∧
    Set.InjOn (fun i => (π ^ i) y) (Finset.range (cls (SameCycle.setoid π) y).card : Set ℕ) := by
  set L := (cls (SameCycle.setoid π) y).card with hL
  have hL0 : 0 < L := card_cls_pos _ y
  have hpow : (π ^ L) y = y := pow_card_cls π y
  have hsub : cls (SameCycle.setoid π) y ⊆ (Finset.range L).image (fun i => (π ^ i) y) := by
    intro z hz
    obtain ⟨n, hn⟩ := (mem_cls.1 hz).exists_nat_pow_eq
    refine Finset.mem_image.2 ⟨n % L, Finset.mem_range.2 (Nat.mod_lt _ hL0), ?_⟩
    rw [← hn]
    conv_rhs => rw [← Nat.mod_add_div n L]
    rw [pow_add, Perm.mul_apply, pow_mul, Perm.pow_apply_eq_self_of_apply_eq_self hpow]
  have himg_sub : (Finset.range L).image (fun i => (π ^ i) y) ⊆ cls (SameCycle.setoid π) y := by
    intro z hz
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
    exact mem_cls.2 ⟨i, by simp⟩
  have heq := Finset.Subset.antisymm hsub himg_sub
  refine ⟨heq, ?_⟩
  have hcard : ((Finset.range L).image (fun i => (π ^ i) y)).card = (Finset.range L).card := by
    rw [← heq, Finset.card_range]
  exact Finset.card_image_iff.1 hcard

theorem face_orbit_nonneg (hδ : ∀ v, 3 ≤ G.degree v) (hF : ∀ x : G.Dart, 5 ≤ fLen M x)
    (x : G.Dart) :
    0 ≤ ∑ y ∈ cls (SameCycle.setoid M.facePerm) x, ((1 - 4 / (fLen M y : ℚ)) - gift M y) := by
  set O := cls (SameCycle.setoid M.facePerm) x with hO
  have hlen : ∀ y ∈ O, fLen M y = O.card := fun y hy => by
    unfold fLen
    rw [← cls_eq (mem_cls.1 hy)]
  have hℓ5 : 5 ≤ O.card := hF x
  have hpos : (0 : ℚ) < O.card := by exact_mod_cast (by omega : 0 < O.card)
  have hsplit : ∑ y ∈ O, ((1 - 4 / (fLen M y : ℚ)) - gift M y) =
      ((O.card : ℚ) - 4) - ∑ y ∈ O, gift M y := by
    rw [Finset.sum_sub_distrib, Finset.sum_congr rfl (fun y hy => show (1 - 4 / (fLen M y : ℚ)) =
      1 - 4 / (O.card : ℚ) by rw [hlen y hy]), Finset.sum_const, nsmul_eq_mul]
    field_simp
  rw [hsplit, sub_nonneg]
  rcases Nat.lt_or_ge 7 O.card with h8 | h7
  · -- long faces: every gift is at most `1/2`
    calc ∑ y ∈ O, gift M y ≤ ∑ _y ∈ O, (1 / 2 : ℚ) := Finset.sum_le_sum (fun y _ => gift_le M y)
      _ = O.card / 2 := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ O.card - 4 := by
          have : (8 : ℚ) ≤ O.card := by exact_mod_cast h8
          linarith
  · -- faces of length `5`, `6`, `7`: the cyclic sequence of degrees
    obtain ⟨himg, hinj⟩ := cls_eq_image M.facePerm x
    rw [← hO] at himg hinj
    set L := O.card with hL
    set s : ℕ → ℕ := fun i => cap5 (G.degree ((M.facePerm ^ i) x).fst) with hs
    have hper : (M.facePerm ^ L) x = x := pow_card_cls M.facePerm x
    have hsnd : ∀ i, ((M.facePerm ^ i) x).snd = ((M.facePerm ^ (i + 1)) x).fst := fun i => by
      rw [pow_succ', Perm.mul_apply, fst_facePerm]
    have hgift : ∀ i, gift M ((M.facePerm ^ i) x) = (g60 (s i) (s (i + 1)) (s (i + 2)) : ℚ) / 60 :=
      fun i => by
        unfold gift
        rw [hsnd i, show M.facePerm ((M.facePerm ^ i) x) = (M.facePerm ^ (i + 1)) x by
          rw [pow_succ', Perm.mul_apply], hsnd (i + 1)]
    have hsL : ∀ i, s (i + L) = s i := fun i => by
      simp only [hs]
      rw [pow_add, Perm.mul_apply, hper]
    have hsum : ∑ y ∈ O, gift M y = ∑ i ∈ Finset.range L, (g60 (s i) (s (i + 1)) (s (i + 2)) : ℚ) / 60 := by
      rw [show O = _ from himg, Finset.sum_image hinj]
      exact Finset.sum_congr rfl (fun i _ => hgift i)
    rw [hsum, ← Finset.sum_div, div_le_iff₀ (by norm_num)]
    have hs3 : ∀ i, 3 ≤ s i := fun i => cap5_ge (hδ _)
    have hs5 : ∀ i, s i ≤ 5 := fun i => cap5_le _
    have hfin : ∀ i, ∃ a : Fin 3, (a : ℕ) + 3 = s i := fun i =>
      ⟨⟨s i - 3, by have := hs5 i; omega⟩, by have := hs3 i; simp; omega⟩
    obtain ⟨a, ha⟩ := hfin 0
    obtain ⟨b, hb⟩ := hfin 1
    obtain ⟨c, hc⟩ := hfin 2
    obtain ⟨d, hd⟩ := hfin 3
    obtain ⟨e, he⟩ := hfin 4
    obtain ⟨f, hf⟩ := hfin 5
    obtain ⟨g, hg⟩ := hfin 6
    rcases (show L = 5 ∨ L = 6 ∨ L = 7 by omega) with h | h | h
    · have hw := face5_check a b c d e
      have p0 : s 5 = s 0 := by have := hsL 0; rw [h] at this; simpa using this
      have p1 : s 6 = s 1 := by have := hsL 1; rw [h] at this; simpa [add_comm] using this
      rw [ha, hb, hc, hd, he] at hw
      rw [h]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, p0, p1]
      have : (((g60 (s 0) (s 1) (s 2) +
          g60 (s 1) (s 2) (s 3) +
          g60 (s 2) (s 3) (s 4) +
          g60 (s 3) (s 4) (s 0) +
          g60 (s 4) (s 0) (s 1)) : ℕ) : ℚ) ≤ 60 := by
        exact_mod_cast hw
      push_cast at this ⊢
      linarith
    · have hw := face6_check a b c d e f
      have p0 : s 6 = s 0 := by have := hsL 0; rw [h] at this; simpa using this
      have p1 : s 7 = s 1 := by have := hsL 1; rw [h] at this; simpa [add_comm] using this
      rw [ha, hb, hc, hd, he, hf] at hw
      rw [h]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, p0, p1]
      have : (((g60 (s 0) (s 1) (s 2) +
          g60 (s 1) (s 2) (s 3) +
          g60 (s 2) (s 3) (s 4) +
          g60 (s 3) (s 4) (s 5) +
          g60 (s 4) (s 5) (s 0) +
          g60 (s 5) (s 0) (s 1)) : ℕ) : ℚ) ≤ 120 := by
        exact_mod_cast hw
      push_cast at this ⊢
      linarith
    · have hw := face7_check a b c d e f g
      have p0 : s 7 = s 0 := by have := hsL 0; rw [h] at this; simpa using this
      have p1 : s 8 = s 1 := by have := hsL 1; rw [h] at this; simpa [add_comm] using this
      rw [ha, hb, hc, hd, he, hf, hg] at hw
      rw [h]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, p0, p1]
      have : (((g60 (s 0) (s 1) (s 2) +
          g60 (s 1) (s 2) (s 3) +
          g60 (s 2) (s 3) (s 4) +
          g60 (s 3) (s 4) (s 5) +
          g60 (s 4) (s 5) (s 6) +
          g60 (s 5) (s 6) (s 0) +
          g60 (s 6) (s 0) (s 1)) : ℕ) : ℚ) ≤ 180 := by
        exact_mod_cast hw
      push_cast at this ⊢
      linarith

/-! ### Vertices -/

theorem vertex_nonneg (hδ : ∀ v, 3 ≤ G.degree v) (hns : NoStar3 (G := G)) (v : V) :
    0 ≤ ∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v),
      ((1 - 4 / (G.degree d.fst : ℚ)) + give d.symm - give d + gift M d.symm) := by
  set F := Finset.univ.filter (fun d : G.Dart => d.fst = v) with hF
  have hFk : F.card = G.degree v := G.dart_fst_fiber_card_eq_degree v
  have hmemF : ∀ d ∈ F, d.fst = v := fun d hd => (Finset.mem_filter.1 hd).2
  have hk3 : 3 ≤ G.degree v := hδ v
  rcases Nat.lt_or_ge 3 (G.degree v) with h4 | h3
  · -- vertices of degree at least four: every term is nonnegative
    refine Finset.sum_nonneg (fun d hd => ?_)
    have hdv := hmemF d hd
    have hgs : give d.symm = 0 := by
      unfold give
      rw [if_neg]
      rintro ⟨-, h⟩
      rw [show d.symm.snd = v from hdv] at h
      omega
    have hgf : gift M d.symm = 0 := by
      unfold gift g60
      rw [show d.symm.snd = v from hdv, if_neg]
      · simp
      · rw [cap5_eq_three]; omega
    rw [hgs, hgf, hdv]
    have hkq : (4 : ℚ) ≤ G.degree v := by exact_mod_cast h4
    unfold give
    rw [hdv]
    split_ifs with hc
    · have h5 : (5 : ℚ) ≤ G.degree v := by exact_mod_cast hc.1
      have : 4 / (G.degree v : ℚ) ≤ 4 / 5 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      linarith
    · have : 4 / (G.degree v : ℚ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
  · -- a `3`-vertex
    have hv3 : G.degree v = 3 := le_antisymm h3 hk3
    obtain ⟨e, hsucc, hper, hfst, hinj, himg⟩ := enum M v (by omega)
    rw [hv3] at hper hinj himg
    rw [show F = _ from himg.symm, Finset.sum_image hinj]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have hterm : ∀ n, (1 - 4 / (G.degree (e n).fst : ℚ)) + give (e n).symm - give (e n) +
        gift M (e n).symm =
        -1 / 3 + (w60 (cap5 (G.degree (e n).snd)) (cap5 (G.degree (e (n + 1)).snd)) : ℚ) / 60 +
          (if 5 ≤ G.degree (e n).snd then 1 / 5 else 0) := by
      intro n
      have hf := hfst n
      have hφ : M.facePerm (e n).symm = e (n + 1) := by rw [hsucc, rot_eq]
      have h1 : give (e n) = 0 := by
        unfold give; rw [hf, hv3, if_neg (by omega)]
      have h2 : give (e n).symm = if 5 ≤ G.degree (e n).snd then 1 / 5 else 0 := by
        unfold give
        rw [show (e n).symm.fst = (e n).snd from rfl, show (e n).symm.snd = v from hf, hv3]
        simp
      have h3' : gift M (e n).symm =
          (w60 (cap5 (G.degree (e n).snd)) (cap5 (G.degree (e (n + 1)).snd)) : ℚ) / 60 := by
        unfold gift g60
        rw [hφ, show (e n).symm.fst = (e n).snd from rfl, show (e n).symm.snd = v from hf, hv3]
        simp [cap5]
      rw [h1, h2, h3', hf, hv3]
      norm_num
      ring
    rw [hterm 0, hterm 1, hterm 2, show e (2 + 1) = e 0 from hper]
    -- the three neighbours
    have hne : ∀ i j, i < 3 → j < 3 → i ≠ j → (e i).snd ≠ (e j).snd := by
      intro i j hi hj hij h
      apply hij
      apply hinj (by simpa using hi) (by simpa using hj)
      exact (SimpleGraph.Dart.ext_iff _ _).2 (Prod.ext (by rw [hfst, hfst]) h)
    have hadj : ∀ i, G.Adj v (e i).snd := fun i => by rw [← hfst i]; exact (e i).adj
    have hd3 : ∀ i, 3 ≤ G.degree (e i).snd := fun i => hδ _
    obtain ⟨a, ha⟩ := toFin3 (hd3 0)
    obtain ⟨b, hb⟩ := toFin3 (hd3 1)
    obtain ⟨c, hc⟩ := toFin3 (hd3 2)
    have hok : okStar (a + 3) (b + 3) (c + 3) = true := by
      have n01 := hne 0 1 (by norm_num) (by norm_num) (by norm_num)
      have n02 := hne 0 2 (by norm_num) (by norm_num) (by norm_num)
      have n12 := hne 1 2 (by norm_num) (by norm_num) (by norm_num)
      have s1 := hns v _ _ _ (hadj 0) (hadj 1) (hadj 2) n01 n02 n12 hv3
      have s2 := hns v _ _ _ (hadj 0) (hadj 2) (hadj 1) n02 n01 (Ne.symm n12) hv3
      have s3 := hns v _ _ _ (hadj 1) (hadj 2) (hadj 0) n12 (Ne.symm n01) (Ne.symm n02) hv3
      have ca := ha; have cb := hb; have cc := hc
      unfold okStar
      rw [ha, hb, hc]
      have e0 := hd3 0; have e1 := hd3 1; have e2 := hd3 2
      unfold cap5
      split_ifs <;> simp_all <;> omega
    have hw := vertex_check a b c hok
    rw [ha, hb, hc] at hw
    have hbig : ∀ i, ((if 5 ≤ G.degree (e i).snd then (1 : ℚ) / 5 else 0)) =
        (big (cap5 (G.degree (e i).snd)) : ℚ) / 5 := fun i => by
      unfold big
      by_cases h : 5 ≤ G.degree (e i).snd
      · rw [if_pos h, if_pos (cap5_eq_five.2 h)]; norm_num
      · rw [if_neg h, if_neg (fun h' => h (cap5_eq_five.1 h'))]; norm_num
    rw [hbig 0, hbig 1, hbig 2]
    have : (60 : ℚ) ≤ ((w60 (cap5 (G.degree (e 0).snd)) (cap5 (G.degree (e 1).snd)) +
        w60 (cap5 (G.degree (e 1).snd)) (cap5 (G.degree (e 2).snd)) +
        w60 (cap5 (G.degree (e 2).snd)) (cap5 (G.degree (e 0).snd)) +
        12 * (big (cap5 (G.degree (e 0).snd)) + big (cap5 (G.degree (e 1).snd)) +
          big (cap5 (G.degree (e 2).snd))) : ℕ) : ℚ) := by exact_mod_cast hw
    push_cast at this
    linarith

/-! ### The light star -/

theorem exists_light_star3 [Nonempty V] (hδ : ∀ v, 3 ≤ G.degree v)
    (hF : ∀ x : G.Dart, 5 ≤ fLen M x) : ¬ NoStar3 (G := G) := by
  intro hns
  obtain ⟨v0⟩ := ‹Nonempty V›
  obtain ⟨u, hu⟩ : ∃ u, G.Adj v0 u := by
    have hpos : 0 < (G.neighborFinset v0).card := by
      rw [G.card_neighborFinset_eq_degree]
      have := hδ v0
      omega
    obtain ⟨u, hu⟩ := Finset.card_pos.1 hpos
    exact ⟨u, by simpa using hu⟩
  have hK : (1 : ℚ) ≤ numComponents M.rot (dartSymm G) := by
    exact_mod_cast one_le_numComponents M ⟨(v0, u), hu⟩
  have hsum := sum_charge4 M
  rw [sum_split M] at hsum
  have hV : 0 ≤ ∑ d : G.Dart, ((1 - 4 / (G.degree d.fst : ℚ)) + give d.symm - give d +
      gift M d.symm) := by
    rw [← Finset.sum_fiberwise Finset.univ (fun d : G.Dart => d.fst)]
    exact Finset.sum_nonneg (fun v _ => vertex_nonneg M hδ hns v)
  have hFc : 0 ≤ ∑ x : G.Dart, ((1 - 4 / (fLen M x : ℚ)) - gift M x) := by
    rw [← sum_avg_cls (SameCycle.setoid M.facePerm)]
    exact Finset.sum_nonneg (fun x _ => div_nonneg (face_orbit_nonneg M hδ hF x)
      (Nat.cast_nonneg _))
  linarith

end Madaras
