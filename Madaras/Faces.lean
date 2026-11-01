/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Madaras.Discharging

/-!
# A light pair of adjacent faces (Madaras 2004, Theorem 1.3)

Let `M` be a plane map of a finite simple graph of minimum degree at least three whose faces have
length at least five, and suppose that no face of length five is adjacent (across an edge) to a
face of length at most six with all vertices of both faces of degree at most nine (`NoPair`).

Start from the charges `2 deg v - 6` and `ℓ - 6` (total `-12 K < 0`). Every vertex gives its
whole charge to its corners, `2 - 6 / deg v` each. Call a face *poor* if it has length five, all its
vertices have degree at most five and at most one of them has degree at least four. Every face
gives `1/5` across each of its edges to the face on the other side when that face is poor.

* A poor face receives `1/5` across each of its five edges and gives nothing, since two poor faces
  are never adjacent.
* At a corner of degree three, the faces across the two sides of the corner are adjacent, so they
  are not both poor; at a corner of degree at least six neither is poor. Sharing each `1/5` between
  the two ends of its edge, every corner of a face of length at least seven keeps a positive amount.
* A face of length five or six adjacent to a poor face has a vertex of degree at least ten, which
  pays for the other corners.

Hence every face ends nonnegative, a contradiction (`exists_light_pair`).
-/

@[expose] public section

namespace Madaras

open Equiv Equiv.Perm LeanPool.K5MinorFreeChoosability Kotzig Borodin Lebesgue

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable (M : PlaneMap G)

set_option linter.unusedSectionVars false

/-- The face of `x`, as a finset of darts. -/
noncomputable def face (x : G.Dart) : Finset G.Dart := cls (SameCycle.setoid M.facePerm) x

/-- No face of length five is adjacent to a face of length at most six with all vertices of both
faces of degree at most nine. -/
def NoPair : Prop :=
  ∀ x : G.Dart, fLen M x = 5 → fLen M x.symm ≤ 6 → (∀ z ∈ face M x, G.degree z.fst ≤ 9) →
    (∀ z ∈ face M x.symm, G.degree z.fst ≤ 9) → False

open Classical in
/-- A poor face: length five, all vertices of degree at most five, at most one of degree at least
four. -/
def Poor (y : G.Dart) : Prop :=
  fLen M y = 5 ∧ (∀ z ∈ face M y, G.degree z.fst ≤ 5) ∧
    ((face M y).filter (fun z => 4 ≤ G.degree z.fst)).card ≤ 1

open Classical in
/-- What the face of `x` gives across `x` to the face of `x.symm`. -/
noncomputable def tr (x : G.Dart) : ℚ := if Poor M x.symm then 1 / 5 else 0

/-- The charge of a corner of degree `k`. -/
noncomputable def cc (k : ℕ) : ℚ := 2 - 6 / k

theorem tr_nonneg (x : G.Dart) : 0 ≤ tr M x := by unfold tr; split_ifs <;> norm_num

theorem tr_le (x : G.Dart) : tr M x ≤ 1 / 5 := by unfold tr; split_ifs <;> norm_num

theorem cc_nonneg {k : ℕ} (hk : 3 ≤ k) : 0 ≤ cc k := by
  unfold cc
  have : (3 : ℚ) ≤ k := by exact_mod_cast hk
  rw [sub_nonneg, div_le_iff₀ (by linarith)]
  linarith

theorem cc_ge {k : ℕ} {m : ℕ} (hm : 3 ≤ m) (hk : m ≤ k) : 2 - 6 / (m : ℚ) ≤ cc k := by
  unfold cc
  have hm' : (3 : ℚ) ≤ m := by exact_mod_cast hm
  have hk' : (m : ℚ) ≤ k := by exact_mod_cast hk
  have : 6 / (k : ℚ) ≤ 6 / m := div_le_div_of_nonneg_left (by norm_num) (by linarith) hk'
  linarith

/-! ### Faces as orbits -/

theorem face_eq {x y : G.Dart} (h : y ∈ face M x) : face M y = face M x :=
  (cls_eq (mem_cls.1 h)).symm

theorem mem_face_facePerm (x : G.Dart) : M.facePerm x ∈ face M x := mem_cls.2 ⟨1, by simp⟩

theorem mem_face_self (x : G.Dart) : x ∈ face M x := mem_cls.2 (SameCycle.refl _ _)

theorem facePerm_mem {x y : G.Dart} (h : y ∈ face M x) : M.facePerm y ∈ face M x := by
  rw [← face_eq M h]; exact mem_face_facePerm M y

theorem fLen_of_mem {x y : G.Dart} (h : y ∈ face M x) : fLen M y = fLen M x := by
  unfold fLen; exact congrArg Finset.card (face_eq M h)

theorem poor_iff_of_mem {x y : G.Dart} (h : y ∈ face M x) : Poor M y ↔ Poor M x := by
  unfold Poor; rw [fLen_of_mem M h, face_eq M h]

/-- Summing over a face is invariant under the face permutation. -/
theorem sum_face_facePerm (x : G.Dart) (g : G.Dart → ℚ) :
    ∑ y ∈ face M x, g (M.facePerm y) = ∑ y ∈ face M x, g y := by
  have himg : (face M x).image M.facePerm = face M x := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
      exact facePerm_mem M hy
    · rw [Finset.card_image_of_injective _ M.facePerm.injective]
  conv_rhs => rw [← himg]
  rw [Finset.sum_image (fun a _ b _ h => M.facePerm.injective h)]

/-- The vertex at the head of a dart of a face is a vertex of that face. -/
theorem snd_mem {x y : G.Dart} (h : y ∈ face M x) :
    ∃ z ∈ face M x, z.fst = y.snd :=
  ⟨M.facePerm y, facePerm_mem M h, fst_facePerm M y⟩

/-! ### Two poor faces are never adjacent -/

theorem poor_le_nine {y : G.Dart} (h : Poor M y) : ∀ z ∈ face M y, G.degree z.fst ≤ 9 :=
  fun z hz => (h.2.1 z hz).trans (by norm_num)

theorem not_poor_poor (hn : NoPair M) (t : G.Dart) (h1 : Poor M t) (h2 : Poor M t.symm) : False :=
  hn t h1.1 (by rw [h2.1]; norm_num) (poor_le_nine M h1) (poor_le_nine M h2)

/-- Across a dart of a poor face lies no poor face. -/
theorem tr_poor (hn : NoPair M) {y : G.Dart} (h : Poor M y) : tr M y = 0 := by
  unfold tr
  rw [if_neg]
  intro h2
  exact not_poor_poor M hn y h h2

/-- The head of a dart `y` lies on the face across `y`. -/
theorem snd_mem_symm (y : G.Dart) : ∃ z ∈ face M y.symm, z.fst = y.snd :=
  ⟨y.symm, mem_face_self M _, rfl⟩

/-- The head of a dart `y` lies on the face across `facePerm y`. -/
theorem snd_mem_symm_next (y : G.Dart) : ∃ z ∈ face M (M.facePerm y).symm, z.fst = y.snd := by
  refine ⟨M.facePerm (M.facePerm y).symm, mem_face_facePerm M _, ?_⟩
  rw [fst_facePerm]
  change (M.facePerm y).fst = y.snd
  rw [fst_facePerm]

theorem deg_le_five_of_tr {y : G.Dart} (h : 0 < tr M y) : G.degree y.snd ≤ 5 := by
  unfold tr at h
  split_ifs at h with hp
  · obtain ⟨z, hz, hzs⟩ := snd_mem_symm M y
    rw [← hzs]; exact hp.2.1 z hz
  · norm_num at h

theorem deg_le_five_of_tr_next {y : G.Dart} (h : 0 < tr M (M.facePerm y)) :
    G.degree y.snd ≤ 5 := by
  unfold tr at h
  split_ifs at h with hp
  · obtain ⟨z, hz, hzs⟩ := snd_mem_symm_next M y
    rw [← hzs]; exact hp.2.1 z hz
  · norm_num at h

/-- At a corner of degree three, the faces across its two sides are adjacent. -/
theorem not_both_tr (hn : NoPair M) {y : G.Dart} (h3 : G.degree y.snd = 3)
    (h1 : 0 < tr M y) (h2 : 0 < tr M (M.facePerm y)) : False := by
  have hp1 : Poor M y.symm := by
    unfold tr at h1; split_ifs at h1 with hp <;> first | exact hp | norm_num at h1
  have hp2 : Poor M (M.facePerm y).symm := by
    unfold tr at h2; split_ifs at h2 with hp <;> first | exact hp | norm_num at h2
  set t := M.rot (M.facePerm y) with ht
  -- the three darts at `y.snd` are `y.symm`, `facePerm y`, `t`, and `rot t = y.symm`
  have hφy : M.facePerm y = M.rot y.symm := M.facePerm_apply y
  have hrot3 : M.rot t = y.symm := by
    have hc := pow_card_cls M.rot y.symm
    rw [card_cls_rot M y.symm, show y.symm.fst = y.snd from rfl, h3] at hc
    rw [ht, hφy]
    simpa [pow_three, Perm.mul_apply] using hc
  -- the face across `y` is the face of `t.symm`; the face across `facePerm y` is that of `t`
  have hA : t.symm ∈ face M y.symm := by
    refine mem_cls.2 ⟨-1, ?_⟩
    have : M.facePerm t.symm = y.symm := by rw [M.facePerm_apply, SimpleGraph.Dart.symm_symm, hrot3]
    rw [zpow_neg_one, ← this]; simp
  have hB : t ∈ face M (M.facePerm y).symm := by
    refine mem_cls.2 ⟨1, ?_⟩
    rw [zpow_one, M.facePerm_apply, SimpleGraph.Dart.symm_symm]
  have hpt : Poor M t := (poor_iff_of_mem M hB).2 hp2
  have hpts : Poor M t.symm := (poor_iff_of_mem M hA).2 hp1
  exact not_poor_poor M hn t hpt hpts

/-! ### The face sums -/

/-- The corner bound: `mm 3 = -1/10`, `mm k = 3/10` for `4 ≤ k ≤ 9`, `mm k = 7/5` for `k ≥ 10`. -/
noncomputable def mm (k : ℕ) : ℚ := if k = 3 then -1 / 10 else if 10 ≤ k then 7 / 5 else 3 / 10

theorem corner_bound (hn : NoPair M) (hδ : ∀ v, 3 ≤ G.degree v) (y : G.Dart) :
    mm (G.degree y.snd) ≤ cc (G.degree y.snd) - (tr M y + tr M (M.facePerm y)) / 2 := by
  have h3 := hδ y.snd
  have t1 := tr_nonneg M y; have t2 := tr_nonneg M (M.facePerm y)
  have u1 := tr_le M y; have u2 := tr_le M (M.facePerm y)
  unfold mm
  split_ifs with ha hb
  · -- degree three: at most one side pays
    rw [ha]; unfold cc; norm_num
    rcases eq_or_lt_of_le t1 with e1 | e1
    · rw [← e1]; linarith
    · rcases eq_or_lt_of_le t2 with e2 | e2
      · rw [← e2]; linarith
      · exact absurd (not_both_tr M hn ha e1 e2) id
  · -- degree at least ten: no side pays
    have e1 : tr M y = 0 := by
      rcases eq_or_lt_of_le t1 with e | e
      · exact e.symm
      · have := deg_le_five_of_tr M e; omega
    have e2 : tr M (M.facePerm y) = 0 := by
      rcases eq_or_lt_of_le t2 with e | e
      · exact e.symm
      · have := deg_le_five_of_tr_next M e; omega
    rw [e1, e2]
    have := cc_ge (m := 10) (by norm_num) hb
    norm_num at this ⊢
    linarith
  · have := cc_ge (m := 4) (by norm_num) (show 4 ≤ G.degree y.snd by omega)
    norm_num at this
    linarith

theorem face_nonneg (hn : NoPair M) (hδ : ∀ v, 3 ≤ G.degree v) (hF : ∀ x : G.Dart, 5 ≤ fLen M x)
    (x : G.Dart) :
    0 ≤ ∑ y ∈ face M x, ((1 - 6 / (fLen M y : ℚ)) + cc (G.degree y.snd) - tr M y +
      tr M y.symm) := by
  set O := face M x with hO
  have hlen : ∀ y ∈ O, fLen M y = O.card := fun y hy => by
    rw [fLen_of_mem M hy]; rfl
  have hL5 : 5 ≤ O.card := hF x
  have hLq : (5 : ℚ) ≤ O.card := by exact_mod_cast hL5
  have hconst : ∀ y ∈ O, (1 - 6 / (fLen M y : ℚ)) = 1 - 6 / (O.card : ℚ) := fun y hy => by
    rw [hlen y hy]
  -- the shares
  have hshare : ∑ y ∈ O, tr M y = ∑ y ∈ O, (tr M y + tr M (M.facePerm y)) / 2 := by
    have := sum_face_facePerm M x (tr M)
    rw [← hO] at this
    rw [← Finset.sum_div, Finset.sum_add_distrib, this]
    ring
  -- heads and tails
  have hheads : ∀ g : ℕ → ℚ, ∑ y ∈ O, g (G.degree y.snd) = ∑ y ∈ O, g (G.degree y.fst) := by
    intro g
    have := sum_face_facePerm M x (fun y => g (G.degree y.fst))
    rw [← hO] at this
    rw [← this]
    exact Finset.sum_congr rfl (fun y _ => by rw [fst_facePerm])
  by_cases hp : Poor M x
  · -- a poor face receives `1/5` across every edge
    have hval : ∀ y ∈ O, ((1 - 6 / (fLen M y : ℚ)) + cc (G.degree y.snd) - tr M y + tr M y.symm) =
        cc (G.degree y.snd) := by
      intro y hy
      have hpy : Poor M y := (poor_iff_of_mem M hy).2 hp
      rw [tr_poor M hn hpy, hlen y hy, show O.card = 5 from (hlen x (mem_face_self M x)).symm.trans hp.1]
      unfold tr
      rw [if_pos (by rwa [SimpleGraph.Dart.symm_symm])]
      norm_num
    rw [Finset.sum_congr rfl hval]
    exact Finset.sum_nonneg (fun y _ => cc_nonneg (hδ _))
  · -- other faces
    have e : (O.card : ℚ) * (1 - 6 / O.card) = O.card - 6 := by field_simp
    have hmm : ∀ y ∈ O, (-1 / 10 : ℚ) ≤ mm (G.degree y.fst) := fun y _ => by
      unfold mm; split_ifs <;> norm_num
    have hsum : ∑ y ∈ O, ((1 - 6 / (fLen M y : ℚ)) + cc (G.degree y.snd) - tr M y + tr M y.symm) ≥
        ∑ y ∈ O, ((1 - 6 / (O.card : ℚ)) + mm (G.degree y.snd)) := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, hshare,
        Finset.sum_add_distrib]
      have h1 : ∑ y ∈ O, (1 - 6 / (fLen M y : ℚ)) = ∑ y ∈ O, (1 - 6 / (O.card : ℚ)) :=
        Finset.sum_congr rfl hconst
      have h2 : ∑ y ∈ O, mm (G.degree y.snd) ≤
          ∑ y ∈ O, (cc (G.degree y.snd) - (tr M y + tr M (M.facePerm y)) / 2) :=
        Finset.sum_le_sum (fun y _ => corner_bound M hn hδ y)
      have h3 : 0 ≤ ∑ y ∈ O, tr M y.symm := Finset.sum_nonneg (fun y _ => tr_nonneg M _)
      rw [Finset.sum_sub_distrib] at h2
      linarith
    rcases Nat.lt_or_ge 6 O.card with h7 | h6
    · -- faces of length at least seven
      refine le_trans ?_ hsum
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hheads mm, e]
      have h7q : (7 : ℚ) ≤ O.card := by exact_mod_cast h7
      have := Finset.sum_le_sum hmm
      rw [Finset.sum_const, nsmul_eq_mul] at this
      nlinarith
    · by_cases htr : ∃ y ∈ O, 0 < tr M y
      · -- a face of length five or six next to a poor face
        refine le_trans ?_ hsum
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hheads mm, e]
        obtain ⟨y0, hy0, hpos⟩ := htr
        have hp0 : Poor M y0.symm := by
          unfold tr at hpos; split_ifs at hpos with h <;> first | exact h | norm_num at hpos
        -- the face of `x` has a vertex of degree at least ten
        obtain ⟨w, hw, hw10⟩ : ∃ w ∈ O, 10 ≤ G.degree w.fst := by
          by_contra hno
          push Not at hno
          refine hn y0.symm hp0.1 ?_ (poor_le_nine M hp0) ?_
          · rw [SimpleGraph.Dart.symm_symm, fLen_of_mem M hy0]
            exact (hlen x (mem_face_self M x)).trans_le h6
          · rw [SimpleGraph.Dart.symm_symm, face_eq M hy0]
            exact fun z hz => by have := hno z hz; omega
        have hsplit := Finset.sum_erase_add O (fun y => mm (G.degree y.fst)) hw
        have hrest : ∑ _y ∈ O.erase w, (-1 / 10 : ℚ) ≤ ∑ y ∈ O.erase w, mm (G.degree y.fst) :=
          Finset.sum_le_sum (fun y hy => hmm y (Finset.mem_of_mem_erase hy))
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hw] at hrest
        have hwv : mm (G.degree w.fst) = 7 / 5 := by
          unfold mm; rw [if_neg (by omega), if_pos hw10]
        have hc1 : ((O.card - 1 : ℕ) : ℚ) = O.card - 1 := by
          rw [Nat.cast_sub (by omega)]; simp
        rw [hc1] at hrest
        have h6q : (O.card : ℚ) ≤ 6 := by exact_mod_cast h6
        linarith
      · -- no poor neighbour
        push Not at htr
        have h0 : ∀ y ∈ O, tr M y = 0 := fun y hy => le_antisymm (htr y hy) (tr_nonneg M y)
        have hlow : ∑ y ∈ O, ((1 - 6 / (O.card : ℚ)) + cc (G.degree y.snd)) ≤
            ∑ y ∈ O, ((1 - 6 / (fLen M y : ℚ)) + cc (G.degree y.snd) - tr M y + tr M y.symm) := by
          apply Finset.sum_le_sum
          intro y hy
          rw [hconst y hy, h0 y hy]
          linarith [tr_nonneg M y.symm]
        refine le_trans ?_ hlow
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, e, hheads cc]
        have hcc : ∀ y ∈ O, 0 ≤ cc (G.degree y.fst) := fun y _ => cc_nonneg (hδ _)
        have hS := Finset.sum_nonneg hcc
        rcases Nat.lt_or_ge 5 O.card with h6' | h5
        · have : (O.card : ℚ) = 6 := by exact_mod_cast (show O.card = 6 by omega)
          rw [this]; linarith
        · have hc5 : O.card = 5 := by omega
          have hq5 : (O.card : ℚ) = 5 := by exact_mod_cast hc5
          rw [hq5]
          have hp' := hp
          unfold Poor at hp'
          simp only [not_and, not_le] at hp'
          have hx5 : fLen M x = 5 := (hlen x (mem_face_self M x)).trans hc5
          by_cases hall : ∀ z ∈ O, G.degree z.fst ≤ 5
          · -- two vertices of degree at least four
            have hcard := hp' hx5 hall
            have hsub := Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.filter_subset (fun z => 4 ≤ G.degree z.fst) O)
              (fun y hy _ => hcc y hy)
            have hnl := Finset.card_nsmul_le_sum (O.filter (fun z => 4 ≤ G.degree z.fst))
              (fun y => cc (G.degree y.fst)) (1 / 2) (fun y hy => by
                have := cc_ge (m := 4) (by norm_num) (Finset.mem_filter.1 hy).2
                norm_num at this ⊢; linarith)
            rw [nsmul_eq_mul] at hnl
            have h2 : (2 : ℚ) ≤ (O.filter (fun z => 4 ≤ G.degree z.fst)).card := by
              exact_mod_cast hcard
            linarith
          · -- a vertex of degree at least six
            push Not at hall
            obtain ⟨w, hw, hw6⟩ := hall
            have h1 := Finset.single_le_sum hcc hw
            have := cc_ge (m := 6) (by norm_num) (show 6 ≤ G.degree w.fst by omega)
            norm_num at this
            linarith

/-! ### The light pair -/

theorem sum_split2 :
    ∑ d : G.Dart, ((1 - 6 / (G.degree d.fst : ℚ)) + (2 - 6 / (fLen M d : ℚ))) =
      ∑ y : G.Dart, ((1 - 6 / (fLen M y : ℚ)) + cc (G.degree y.snd) - tr M y + tr M y.symm) := by
  have h1 : ∑ y : G.Dart, tr M y.symm = ∑ y : G.Dart, tr M y :=
    Equiv.sum_comp (dartSymm G) (tr M)
  have h2 : ∑ y : G.Dart, cc (G.degree y.snd) = ∑ y : G.Dart, cc (G.degree y.fst) :=
    Equiv.sum_comp (dartSymm G) (fun y => cc (G.degree y.fst))
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [h1, h2]
  unfold cc
  simp only [Finset.sum_sub_distrib]
  ring

theorem exists_light_pair [Nonempty V] (hδ : ∀ v, 3 ≤ G.degree v)
    (hF : ∀ x : G.Dart, 5 ≤ fLen M x) : ¬ NoPair M := by
  intro hn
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
  have hsum := sum_charge M
  rw [sum_split2 M] at hsum
  have hFc : 0 ≤ ∑ y : G.Dart,
      ((1 - 6 / (fLen M y : ℚ)) + cc (G.degree y.snd) - tr M y + tr M y.symm) := by
    rw [← sum_avg_cls (SameCycle.setoid M.facePerm)]
    exact Finset.sum_nonneg (fun x _ => div_nonneg (face_nonneg M hn hδ hF x)
      (Nat.cast_nonneg _))
  linarith

end Madaras
