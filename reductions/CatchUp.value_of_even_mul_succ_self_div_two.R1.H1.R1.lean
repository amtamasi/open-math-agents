import OMAReductions.R_CatchUp_value_of_even_mul_succ_self_div_two_R1

/-! Opening one reduces to three fixed deficits on consecutive tails.
After an answer b at least four, the opener takes the reserved 2 and
remains on move. The resulting state agrees with the continuation of
an opening b on the tail [3,N] at deficit three. -/

-- Reduction CatchUp.value_of_even_mul_succ_self_div_two.R1.H1.R1
-- Credit: @amtamasi
-- Score translation, move lemmas and the finite list evaluator are adapted
-- from @louis-co's Catch-Up PR #117541 and their reuse in PR #121044.

namespace OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R1_H1_R1

open CatchUp

/-- The ordinary tail from 3 at deficit 3 covers every answer b ≥ 4. -/
def H1 : Prop := ∀ N : ℕ, Even (N*(N+1)/2) → 11≤N →
  valueAux (Finset.Icc 3 N) 0 3 false ≠ .win

/-- Answer 2 leaves a defense whenever the tail from 4 at deficit 2 is nonwinning. -/
def H2 : Prop := ∀ N : ℕ, Even (N*(N+1)/2) → 11≤N →
  valueAux (Finset.Icc 4 N) 0 2 false ≠ .win

/-- Answer 3 leaves a defense whenever the tied tail from 4 is nonwinning. -/
def H3 : Prop := ∀ N : ℕ, Even (N*(N+1)/2) → 11≤N →
  valueAux (Finset.Icc 4 N) 0 0 false ≠ .win

private lemma valueAux_add_right (S : Finset ℕ) :
    ∀ (s_me s_opp k : ℕ) (isFirst : Bool),
      valueAux S (s_me + k) (s_opp + k) isFirst = valueAux S s_me s_opp isFirst := by
  induction S using Finset.strongInduction with
  | H S ih =>
    intro s_me s_opp k isFirst
    rw [valueAux, valueAux]
    by_cases hE : S = ∅
    · simp [hE]
    · simp only [hE, ↓reduceIte]
      have hsum : (s_me + k + S.sum (fun x => x) < s_opp + k) ↔
          (s_me + S.sum (fun x => x) < s_opp) := by omega
      by_cases hlt : s_me + S.sum (fun x => x) < s_opp
      · have hlt' : s_me + k + S.sum (fun x => x) < s_opp + k := hsum.mpr hlt
        simp [hlt, hlt']
      · have hlt' : ¬ (s_me + k + S.sum (fun x => x) < s_opp + k) := by omega
        simp only [hlt, hlt', ↓reduceIte]
        congr 1
        apply List.map_congr_left
        intro x _
        have hlt_card : S.erase x.1 ⊂ S := Finset.erase_ssubset x.2
        cases isFirst with
        | true =>
          simp only [↓reduceIte]
          have hme : s_me + k + x.1 = (s_me + x.1) + k := by omega
          rw [hme, ih (S.erase x.1) hlt_card s_opp (s_me + x.1) k false]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hge : (s_me + k + x.1 ≥ s_opp + k) ↔ (s_me + x.1 ≥ s_opp) := by omega
          by_cases hc : s_me + x.1 ≥ s_opp
          · have hc' : s_me + k + x.1 ≥ s_opp + k := hge.mpr hc
            simp only [hc, hc', ↓reduceIte]
            have hme : s_me + k + x.1 = (s_me + x.1) + k := by omega
            rw [hme, ih (S.erase x.1) hlt_card s_opp (s_me + x.1) k false]
          · have hc' : ¬ (s_me + k + x.1 ≥ s_opp + k) := by omega
            simp only [hc, hc', ↓reduceIte]
            have hme : s_me + k + x.1 = (s_me + x.1) + k := by omega
            rw [hme, ih (S.erase x.1) hlt_card (s_me + x.1) s_opp k false]

private lemma valueAux_shift_sub (S : Finset ℕ) (s_me s_opp : ℕ) (h : s_me ≤ s_opp)
    (isFirst : Bool) :
    valueAux S s_me s_opp isFirst = valueAux S 0 (s_opp - s_me) isFirst := by
  have h1 : s_me = 0 + s_me := by omega
  have h2 : s_opp = (s_opp - s_me) + s_me := by omega
  conv_lhs => rw [h1, h2]
  exact valueAux_add_right S 0 (s_opp - s_me) s_me isFirst

private lemma foldl_eq_win_of_spec {f : Outcome → Outcome → Outcome}
    (hf : ∀ a b, f a b = .win ↔ a = .win ∨ b = .win) (os : List Outcome) (acc : Outcome) :
    os.foldl f acc = .win ↔ (acc = .win ∨ .win ∈ os) := by
  induction os generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.mem_cons, ih, hf]
    tauto

private lemma best_eq_win_iff (os : List Outcome) :
    Outcome.best os = .win ↔ .win ∈ os := by
  unfold Outcome.best
  rw [foldl_eq_win_of_spec (by intro a b; cases a <;> cases b <;> simp)]
  simp

private lemma foldl_eq_loss_of_spec {f : Outcome → Outcome → Outcome}
    (hf : ∀ a b, f a b = .loss ↔ a = .loss ∧ b = .loss) (os : List Outcome) (acc : Outcome) :
    os.foldl f acc = .loss ↔ (acc = .loss ∧ ∀ o ∈ os, o = .loss) := by
  induction os generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp, ih, hf]
    tauto

private lemma best_eq_loss_iff (os : List Outcome) :
    Outcome.best os = .loss ↔ ∀ o ∈ os, o = .loss := by
  unfold Outcome.best
  rw [foldl_eq_loss_of_spec (by intro a b; cases a <;> cases b <;> simp)]
  simp

private lemma neg_eq_loss_iff {o : Outcome} : o.neg = .loss ↔ o = .win := by
  cases o <;> simp [Outcome.neg]

private lemma neg_eq_win_iff {o : Outcome} : o.neg = .win ↔ o = .loss := by
  cases o <;> simp [Outcome.neg]

private lemma loss_underpick {S : Finset ℕ} {d x : ℕ}
    (hL : valueAux S 0 d false = .loss) (hx : x ∈ S) (hlt : x < d) :
    valueAux (S.erase x) 0 (d - x) false = .loss := by
  rw [valueAux] at hL
  have hne : S ≠ ∅ := Finset.ne_empty_of_mem hx
  simp only [hne, ↓reduceIte] at hL
  by_cases hsum : 0 + S.sum (fun y => y) < d
  · rw [valueAux]
    by_cases hE : S.erase x = ∅
    · simp only [hE, ↓reduceIte]
      have hgt : d - x > 0 := by omega
      simp [hgt]
    · simp only [hE, ↓reduceIte]
      have hsum' : 0 + (S.erase x).sum (fun y => y) < d - x := by
        have hadd := Finset.add_sum_erase S (fun y => y) hx
        omega
      simp only [hsum', ↓reduceIte]
  · simp only [hsum, ↓reduceIte] at hL
    rw [best_eq_loss_iff] at hL
    have hmem : (⟨x, hx⟩ : {y // y ∈ S}) ∈ S.attach.toList := by simp
    have hout := hL _ (List.mem_map_of_mem hmem)
    simp only [Bool.false_eq_true, ↓reduceIte] at hout
    have hnotge : ¬ (0 + x ≥ d) := by omega
    simp only [hnotge, ↓reduceIte] at hout
    rw [valueAux_shift_sub (S.erase x) (0 + x) d (by omega) false] at hout
    simpa using hout

private lemma loss_catch_pick {S : Finset ℕ} {d x : ℕ}
    (hL : valueAux S 0 d false = .loss) (hx : x ∈ S) (hge : d ≤ x) :
    valueAux (S.erase x) 0 (x - d) false = .win := by
  rw [valueAux] at hL
  have hne : S ≠ ∅ := Finset.ne_empty_of_mem hx
  have hnotlt : ¬ (0 + S.sum (fun y => y) < d) := by
    have hle : x ≤ S.sum (fun y => y) :=
      Finset.single_le_sum (f := fun y => y) (fun _ _ => Nat.zero_le _) hx
    omega
  simp only [hne, ↓reduceIte, hnotlt] at hL
  rw [best_eq_loss_iff] at hL
  have hmem : (⟨x, hx⟩ : {y // y ∈ S}) ∈ S.attach.toList := by simp
  have hout := hL _ (List.mem_map_of_mem hmem)
  simp only [Bool.false_eq_true, ↓reduceIte] at hout
  have hge' : 0 + x ≥ d := by omega
  simp only [hge', ↓reduceIte, neg_eq_loss_iff] at hout
  rw [valueAux_shift_sub (S.erase x) d (0 + x) (by omega) false] at hout
  simpa using hout

private lemma win_of_catch_pick_loss {S : Finset ℕ} {d x : ℕ}
    (hx : x ∈ S) (hge : d ≤ x) (hL : valueAux (S.erase x) 0 (x - d) false = .loss) :
    valueAux S 0 d false = .win := by
  rw [valueAux]
  have hne : S ≠ ∅ := Finset.ne_empty_of_mem hx
  have hnotlt : ¬ (0 + S.sum (fun y => y) < d) := by
    have hle : x ≤ S.sum (fun y => y) :=
      Finset.single_le_sum (f := fun y => y) (fun _ _ => Nat.zero_le _) hx
    omega
  simp only [hne, ↓reduceIte, hnotlt]
  rw [best_eq_win_iff]
  apply List.mem_map.mpr
  refine ⟨⟨x, hx⟩, by simp, ?_⟩
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hge' : 0 + x ≥ d := by omega
  simp only [hge', ↓reduceIte, neg_eq_win_iff]
  rw [valueAux_shift_sub (S.erase x) d (0 + x) (by omega) false]
  simpa using hL

private theorem winning_pick {S : Finset ℕ} {d : ℕ} (win : valueAux S 0 d false = .win) :
    ∃ x ∈ S, if x < d then valueAux (S.erase x) 0 (d-x) false = .win
      else valueAux (S.erase x) 0 (x-d) false = .loss := by
  rw [valueAux] at win
  by_cases empty : S = ∅
  · simp only [empty,↓reduceIte] at win
    split at win <;> first | contradiction | split at win <;> contradiction
  by_cases short : 0 + S.sum (fun x => x) < d
  · simp only [empty,short,↓reduceIte] at win
    contradiction
  simp only [empty,short,↓reduceIte,best_eq_win_iff] at win
  obtain ⟨⟨x,hx⟩,_,out⟩ := List.mem_map.mp win
  refine ⟨x,hx,?_⟩
  simp only [Bool.false_eq_true,↓reduceIte] at out
  by_cases under : x < d
  · have hn : ¬(0+x ≥ d) := by omega
    simp only [hn,↓reduceIte] at out
    rw [valueAux_shift_sub _ (0+x) d (by omega) false] at out
    simpa [under] using out
  · have ge : 0+x ≥ d := by omega
    simp only [ge,↓reduceIte,neg_eq_win_iff] at out
    rw [valueAux_shift_sub _ d (0+x) (by omega) false] at out
    simpa [under] using out

private lemma best_perm {os os' : List Outcome} (h : os.Perm os') :
    Outcome.best os = Outcome.best os' := by
  unfold Outcome.best
  refine List.Perm.foldl_eq (rcomm := ⟨?_⟩) h _
  intro a b c; cases a <;> cases b <;> cases c <;> rfl

/-- The evaluator, with `fuel` equal to the length of the duplicate-free list `l`, computes
`valueAux` on `l.toFinset`. -/
private theorem evalL_eq_valueAux (fuel : ℕ) :
    ∀ (l : List ℕ), l.Nodup → l.length = fuel → ∀ (s_me s_opp : ℕ) (isFirst : Bool),
      (Nat.rec (motive := fun _ => List ℕ → ℕ → ℕ → Bool → Outcome)
        (fun _ s_me s_opp _ =>
          if s_me > s_opp then Outcome.win else if s_opp > s_me then .loss else .draw)
        (fun _ ev l s_me s_opp isFirst =>
          if s_me + l.sum < s_opp then Outcome.loss
          else Outcome.best (l.map (fun x =>
            if isFirst then (ev (l.erase x) s_opp (s_me + x) false).neg
            else if s_me + x ≥ s_opp then (ev (l.erase x) s_opp (s_me + x) false).neg
            else ev (l.erase x) (s_me + x) s_opp false)))
        fuel) l s_me s_opp isFirst = valueAux l.toFinset s_me s_opp isFirst := by
  induction fuel with
  | zero =>
    intro l _ hlen s_me s_opp isFirst
    rw [List.length_eq_zero_iff] at hlen
    subst hlen
    rw [valueAux]
    simp
  | succ n ih =>
    intro l hnd hlen s_me s_opp isFirst
    have hne : l.toFinset ≠ ∅ := by
      rw [Ne, List.toFinset_eq_empty_iff]
      rintro rfl
      simp at hlen
    have hsum : l.toFinset.sum (fun x => x) = l.sum := by
      rw [List.sum_toFinset _ hnd, List.map_id']
    rw [valueAux]
    simp only [hne, ↓reduceIte, hsum]
    by_cases hlt : s_me + l.sum < s_opp
    · simp only [hlt, ↓reduceIte]
    · simp only [hlt, ↓reduceIte]
      apply best_perm
      have hperm : (l.toFinset.attach.toList.map Subtype.val).Perm l := by
        apply (List.perm_ext_iff_of_nodup ?_ hnd).mpr
        · intro a; simp
        · exact (Finset.nodup_toList _).map Subtype.val_injective
      refine (hperm.symm.map _).trans (List.Perm.of_eq ?_)
      rw [List.map_map]
      apply List.map_congr_left
      rintro ⟨x, hx⟩ _
      have hxl : x ∈ l := List.mem_toFinset.mp hx
      have hnd' : (l.erase x).Nodup := hnd.erase x
      have hlen' : (l.erase x).length = n := by
        rw [List.length_erase_of_mem hxl]; omega
      have hfs : (l.erase x).toFinset = l.toFinset.erase x := by
        ext y
        simp [hnd.mem_erase_iff]
      simp only [Function.comp_apply, ih _ hnd' hlen', hfs]

private theorem strip {a N : ℕ} : (Finset.Icc a N).erase a=Finset.Icc (a+1) N := by
  ext j; simp only [Finset.mem_erase,Finset.mem_Icc]; omega

/-- In the opening-one guarantee the same reserved 2 covers every
answer b≥4 by reducing to the ordinary interval at deficit 3. -/
private theorem opener_fixed {N : ℕ} (hn : 3≤N) (three : valueAux (Finset.Icc 3 N) 0 3 false≠.win)
    (two : valueAux (Finset.Icc 4 N) 0 2 false≠.win) (zero : valueAux (Finset.Icc 4 N) 0 0 false≠.win) :
    valueAux ((Finset.Icc 1 N).erase 1) 0 1 false≠.win := by
  rw [strip]; intro won; obtain ⟨b,bm,pick⟩ := winning_pick won
  have bounds := Finset.mem_Icc.mp bm
  rw [if_neg (by omega)] at pick
  by_cases small : b=2
  · subst b
    have m : 3 ∈ (Finset.Icc 2 N).erase 2 := Finset.mem_erase.mpr ⟨by decide,Finset.mem_Icc.mpr (by omega)⟩
    have w := loss_catch_pick pick m (by decide)
    rw [strip,strip] at w
    exact two w
  · have r : 2 ∈ (Finset.Icc 2 N).erase b :=
      Finset.mem_erase.mpr ⟨Ne.symm small,Finset.mem_Icc.mpr (by omega)⟩
    by_cases eq : b=3
    · subst b
      have w := loss_catch_pick pick r (by decide)
      rw [Finset.erase_right_comm,strip,strip] at w; exact zero w
    · have l := loss_underpick pick r (by omega)
      rw [Finset.erase_right_comm,strip,show b-1-2=b-3 by omega] at l
      exact three (win_of_catch_pick_loss (Finset.mem_Icc.mpr (by omega) : b ∈ Finset.Icc 3 N) (by omega) l)

private theorem small (N : ℕ) (parity : Even (N*(N+1)/2)) (pos : 1≤N) (small : N<11) :
    valueAux ((Finset.Icc 1 N).erase 1) 0 1 false≠.win := by
  have elig : N=3 ∨ N=4 ∨ N=7 ∨ N=8 := by
    have hn : N≤10 := by omega
    interval_cases N <;> first | decide | (exfalso; revert parity; decide)
  rcases elig with rfl|rfl|rfl|rfl
  · rw [show (Finset.Icc 1 3).erase 1=([2, 3] : List ℕ).toFinset by decide,
      ←evalL_eq_valueAux 2 [2, 3] (by decide) rfl]
    decide
  · rw [show (Finset.Icc 1 4).erase 1=([2, 3, 4] : List ℕ).toFinset by decide,
      ←evalL_eq_valueAux 3 [2, 3, 4] (by decide) rfl]
    decide
  · rw [show (Finset.Icc 1 7).erase 1=([2, 3, 4, 5, 6, 7] : List ℕ).toFinset by decide,
      ←evalL_eq_valueAux 6 [2, 3, 4, 5, 6, 7] (by decide) rfl]
    decide
  · rw [show (Finset.Icc 1 8).erase 1=([2, 3, 4, 5, 6, 7, 8] : List ℕ).toFinset by decide,
      ←evalL_eq_valueAux 7 [2, 3, 4, 5, 6, 7, 8] (by decide) rfl]
    decide

theorem main : H1 → H2 → H3 → OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R1.H1 := by
  intro h1 h2 h3 N parity pos
  by_cases large : 11≤N
  · exact opener_fixed (by omega) (h1 N parity large) (h2 N parity large) (h3 N parity large)
  · exact small N parity pos (by omega)

end OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R1_H1_R1
