import OMAReductions.R_Erdos23_erdos_23_variants_n5_R2_H2_R3_H2_R1_H2_R1

/-! A hard graph in this degree range has at most 91 edges. Board note #627725
gives independence of its degree-nine vertices and the upper bound 92.
At equality the eight high vertices form an independent set. Every other
vertex has either four or eight high neighbours. The four-element masks
belong to a single complementary pair, giving a pentagon colouring.
The colour restoration is from the merged n5.R2 reduction. The five-colour
cut and interval count adapt the arguments of PRs #7245, #123238 and #28599.
The known 25-vertex result uses Balogh, Clemen and Lidický and McKay's catalogue. -/
-- uses note #627725
namespace OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R3_H2_R1_H2_R1_H1_R1
open Finset SimpleGraph
open scoped Classical
set_option maxHeartbeats 5000000 in
lemma hard_degree_bound : ∀ G : SimpleGraph (Fin 22),
    Maximal (fun K : SimpleGraph (Fin 22) => K.CliqueFree 3) G →
    (∀ i,7≤G.degree i ∧ G.degree i≤9) →
    (∀ c : Fin 22 → Bool,34≤∑ i,∑ j,if G.Adj i j ∧ c i=c j then (1:ℕ) else 0) →
    (∀ i j,G.degree i=9 → G.degree j=9 → ¬G.Adj i j) ∧ G.edgeFinset.card≤91 := by
  classical
  let cost (G : SimpleGraph (Fin 22)) (S : Finset (Fin 22)) (c : (Fin 22) → Bool) : ℕ :=
    ∑ i∈S,∑ j∈S,if G.Adj i j ∧ c i=c j then 1 else 0

  have grow (G : SimpleGraph (Fin 22)) (cap : ∀ v,G.degree v≤9) (D S : Finset (Fin 22)) (sub : D⊆S)
      (b : (Fin 22) → Bool) (proper : ∀ i∈D,∀ j∈D,G.Adj i j → b i≠b j) :
      ∃ c,cost G S c≤8*(S\D).card := by
    classical
    induction S using Finset.strongInduction with
    | H S ih =>
      by_cases eq : S=D
      · subst S
        refine ⟨b,?_⟩
        have z : cost G D b=0 := by
          apply sum_eq_zero
          intro i hi
          apply sum_eq_zero
          intro j hj
          exact if_neg (fun h => proper _ hi _ hj h.1 h.2)
        simp [z]
      obtain ⟨x,hx⟩ := sdiff_nonempty.mpr (fun h => eq (Subset.antisymm h sub))
      obtain ⟨xs,xd⟩ := mem_sdiff.mp hx
      have sub' : D⊆S.erase x := fun i hi => mem_erase.mpr ⟨fun h => xd (h ▸ hi),sub hi⟩
      obtain ⟨f,hf⟩ := ih _ (erase_ssubset xs) sub'
      let w (i j : (Fin 22)) : ℕ := if G.Adj i j then 1 else 0
      have sym (i j : (Fin 22)) : w i j=w j i := by simp [w,G.adj_comm i j]
      have row : (∑ j∈S.erase x,w x j)≤9 := by
        have bd := sum_le_univ_sum_of_nonneg (s:=S.erase x) (f:=w x) (fun _ => Nat.zero_le _)
        have all : (∑ j,w x j)=G.degree x := by simp [w,←G.card_neighborFinset_eq_degree,G.neighborFinset_eq_filter]
        exact bd.trans (all.le.trans (cap x))
      obtain ⟨g,hg⟩ := OMA.R_Erdos23_erdos_23_variants_n5_R2.extend_color S xs w sym (by simp [w]) f
      have form (c : (Fin 22) → Bool) (i j : (Fin 22)) : (if c i=c j then w i j else 0)=
          (if G.Adj i j ∧ c i=c j then 1 else 0) := by by_cases h : c i=c j <;> simp [w,h]
      simp_rw [form] at hg
      change cost G S g≤cost G (S.erase x) f+2*((∑ j∈S.erase x,w x j)/2) at hg
      have rem : S.erase x\D=(S\D).erase x := by ext i; simp [and_assoc]
      rw [rem,card_erase_of_mem hx] at hf
      have pos := card_pos.mpr ⟨x,hx⟩
      exact ⟨g,by omega⟩

  have independent9 (G : SimpleGraph (Fin 22)) (tri : G.CliqueFree 3) (cap : ∀ i,G.degree i≤9)
      (hard : ∀ c,34≤cost G univ c) (x y : (Fin 22)) (dx : G.degree x=9) (dy : G.degree y=9) : ¬G.Adj x y := by
    classical
    intro xy
    let A := G.neighborFinset x
    let B := G.neighborFinset y
    have dis : Disjoint A B := Finset.disjoint_left.mpr fun z h k => tri _ (is3Clique_triple_iff.mpr
      ⟨xy,(G.mem_neighborFinset _ _).mp h,(G.mem_neighborFinset _ _).mp k⟩)
    have proper (i : (Fin 22)) (hi : i∈A∪B) (j : (Fin 22)) (hj : j∈A∪B) (ij : G.Adj i j) :
        decide (i∈A)≠decide (j∈A) := by
      intro eq
      have iff : i∈A ↔ j∈A := by simpa using eq
      by_cases ia : i∈A
      · exact tri _ (is3Clique_triple_iff.mpr ⟨(G.mem_neighborFinset _ _).mp ia,(G.mem_neighborFinset _ _).mp (iff.mp ia),ij⟩)
      have ib := (mem_union.mp hi).resolve_left ia
      have jb := (mem_union.mp hj).resolve_left (mt iff.mpr ia)
      exact tri _ (is3Clique_triple_iff.mpr ⟨(G.mem_neighborFinset _ _).mp ib,(G.mem_neighborFinset _ _).mp jb,ij⟩)
    obtain ⟨c,hc⟩ := grow G cap (A∪B) univ (subset_univ _) (fun i => decide (i∈A)) proper
    have n : (A∪B).card=18 := by rw [card_union_of_disjoint dis]; simp [A,B,dx,dy]
    rw [card_sdiff_of_subset (subset_univ _),n,card_univ,Fintype.card_fin] at hc
    have := hard c
    omega

  let inside (G : SimpleGraph (Fin 22)) (S : Finset (Fin 22)) : ℕ :=
    ∑ i,∑ j,if i<j ∧ i∈S ∧ j∈S ∧ G.Adj i j then 1 else 0

  have hard_side (G : SimpleGraph (Fin 22)) (bad : ∀ c,34≤cost G univ c) (S : Finset (Fin 22)) :
      17+(∑ i∈S,G.degree i)≤G.edgeFinset.card+2*inside G S := by
    classical
    let hit (i j : (Fin 22)) := if i∈S ∧ G.Adj i j then 1 else (0:ℕ)
    let loss (i j : (Fin 22)) := if G.Adj i j ∧ decide (i∈S)=decide (j∈S) then 1 else (0:ℕ)
    let intE (i j : (Fin 22)) := if i<j ∧ i∈S ∧ j∈S ∧ G.Adj i j then 1 else (0:ℕ)
    have count i j : hit i j + hit j i + loss i j =
        (if G.Adj i j then 1 else 0)+2*intE i j+2*intE j i := by
      by_cases e : G.Adj i j
      · have ne := e.ne
        rcases lt_or_gt_of_ne ne with h|h <;> by_cases l : i∈S <;> by_cases r : j∈S <;>
          simp [hit,loss,intE,e,e.symm,h,not_lt_of_gt h,l,r]
      · simp [hit,loss,intE,e,mt SimpleGraph.Adj.symm e]
    have row i : (∑ j,hit i j) = if i∈S then G.degree i else 0 := by
      by_cases h : i∈S
      · simp only [hit,h,true_and,if_true]
        rw [←card_filter,←G.neighborFinset_eq_filter,G.card_neighborFinset_eq_degree]
      · simp [hit,h]
    have mass : (∑ i,∑ j,hit i j) = ∑ i ∈ S,G.degree i := by
      simp_rw [row]
      rw [←sum_filter,filter_mem_eq_inter,univ_inter]
    have all := sum_congr (s₁:=(univ : Finset (Fin 22))) rfl fun i _ =>
      sum_congr (s₁:=(univ : Finset (Fin 22))) rfl fun j _ => count i j
    simp only [sum_add_distrib,←mul_sum] at all
    rw [sum_comm (f:=fun i j => hit j i),sum_comm (f:=fun i j => intE j i),mass,OMA.R_Erdos23_erdos_23_variants_n5_R2.edge_sum] at all
    have lb := bad (fun i => decide (i∈S))
    change 34≤∑ i,∑ j,loss i j at lb
    change _ = _+2*inside G S+2*inside G S at all
    omega

  let independent (G : SimpleGraph (Fin 22)) (S : Finset (Fin 22)) := ∀ i∈S,∀ j∈S,¬G.Adj i j
  let links (G : SimpleGraph (Fin 22)) (S : Finset (Fin 22)) (v : (Fin 22)) :=
    (S.filter fun i => G.Adj v i).card

  have split_edge (a b c d : Prop) [Decidable a] [Decidable b] [Decidable c] [Decidable d]
      (aa : ¬(a ∧ c)) (bb : ¬(b ∧ d)) :
      (if (a ∨ b) ∧ (c ∨ d) then 1 else (0:ℕ)) =
        (if b ∧ c then 1 else 0)+(if d ∧ a then 1 else 0) := by
    by_cases a <;> by_cases b <;> by_cases c <;> by_cases d <;> simp_all

  have switch_bound (G : SimpleGraph (Fin 22)) (bad : ∀ c,34≤cost G univ c) (A B : Finset (Fin 22))
      (dis : Disjoint A B) (indA : independent G A) (indB : independent G B) :
      17+(∑ i∈A,G.degree i)+(∑ i∈B,G.degree i) ≤ G.edgeFinset.card+2*∑ i∈B,links G A i := by
    classical
    let p (i j : (Fin 22)) : ℕ := if i<j ∧ i∈A∪B ∧ j∈A∪B ∧ G.Adj i j then 1 else 0
    let q (i j : (Fin 22)) : ℕ := if i∈B ∧ j∈A ∧ G.Adj i j then 1 else 0
    have pt (i j : (Fin 22)) : p i j+p j i=q i j+q j i := by
      by_cases e : G.Adj i j
      · have ne := e.ne
        have ai : ¬(i∈A ∧ j∈A) := fun h => indA _ h.1 _ h.2 e
        have bi : ¬(i∈B ∧ j∈B) := fun h => indB _ h.1 _ h.2 e
        have split := split_edge _ _ _ _ ai bi
        rcases lt_or_gt_of_ne ne with h|h
        · simpa [p,q,e,e.symm,h,not_lt_of_gt h] using split
        · simpa [p,q,e,e.symm,h,not_lt_of_gt h,and_comm] using split
      · simp [p,q,e,mt SimpleGraph.Adj.symm e]
    have eq := sum_congr (s₁:=(univ : Finset (Fin 22))) rfl fun i _ =>
      sum_congr (s₁:=(univ : Finset (Fin 22))) rfl fun j _ => pt i j
    simp only [sum_add_distrib] at eq
    rw [sum_comm (f:=fun i j => p j i),sum_comm (f:=fun i j => q j i)] at eq
    have row (i : (Fin 22)) : (∑ j,q i j)=if i∈B then links G A i else 0 := by
      by_cases ib : i∈B
      · simp only [q,ib,true_and,if_true,links,←card_filter]
        apply congrArg Finset.card
        ext j
        simp
      · simp [q,ib]
    have counted : (∑ i,∑ j,q i j)=∑ i∈B,links G A i := by
      simp_rw [row]
      rw [←sum_filter,filter_mem_eq_inter,univ_inter]
    rw [counted] at eq
    have cap := hard_side G bad (A∪B)
    rw [sum_union dis] at cap
    change (∑ i,∑ j,p i j)+_= _ at eq
    change 17+_≤_+2*(∑ i,∑ j,p i j) at cap
    omega

  have small_pair (a : Fin 5 → ℕ) (total : ∑ i,a i=22) : ∃ i,a i*a (i+1)≤16 := by
    obtain ⟨r,_,least⟩ := exists_min_image univ a univ_nonempty
    let b (i : Fin 5) := a (r+i)
    have rot : (∑ i,b i)=22 := (Fintype.sum_equiv (Equiv.addLeft r) b a (fun _ => rfl)).trans total
    rw [Fin.sum_univ_five] at rot
    have lb (i : Fin 5) : b 0≤b i := by simpa [b] using least (r+i) (mem_univ _)
    by_contra! none
    have pair (i : Fin 5) : 16<b i*b (i+1) := by simpa [b,add_assoc] using none (r+i)
    have first : 16<b 0*b 1 := pair 0
    have mid : 16<b 2*b 3 := pair 2
    have last : 16<b 4*b 0 := pair 4
    have l1 := lb 1
    have l2 := lb 2
    have l3 := lb 3
    have l4 := lb 4
    have min4 : b 0≤4 := by omega
    have bc : b 2+b 3≤8 := by
      generalize b 0=m at *
      interval_cases m <;> omega
    have lim (u v : ℕ) (le : u≤v) (sum : u+v≤8) : u*v≤16 := by
      have ub : u≤4 := by omega
      interval_cases u <;> omega
    rcases le_total (b 2) (b 3) with h|h
    · exact Nat.not_lt_of_ge (lim _ _ h bc) mid
    · have z := lim _ _ h (by omega)
      rw [Nat.mul_comm] at z
      omega

  have cycleCut (G : SimpleGraph (Fin 22)) (g : Fin 22 → Fin 5)
      (maps : ∀ i j, G.Adj i j → g j=g i+1 ∨ g i=g j+1) :
      ∃ f : Fin 22 → Bool, (∑ i,∑ j,if G.Adj i j ∧ f i=f j then 1 else 0) ≤ (32:ℕ) := by
    classical
    let size (a : Fin 5) := (univ.filter (fun i : Fin 22 => g i=a)).card
    have total : (∑ a,size a) = 22 := by
      have eq := card_eq_sum_card_fiberwise (f:=g) (s:=univ) (t:=univ) (fun i _ => mem_univ (g i))
      simpa [size] using eq.symm
    obtain ⟨q,product⟩ := small_pair size total
    have colors : ∀ a : Fin 5, ∃ b : Fin 5 → Bool, ∀ i j : Fin 5,
        (j=i+1 ∨ i=j+1) → b i=b j → (i=a ∧ j=a+1) ∨ (i=a+1 ∧ j=a) := by decide +kernel
    obtain ⟨b,hb⟩ := colors q
    let tag (a : Fin 5) (i : Fin 22) : ℕ := if g i=a then 1 else 0
    have tags (a : Fin 5) : (∑ i,tag a i) = size a := by simp [tag,size]
    have box (a b : Fin 5) : (∑ i,∑ j,tag a i*tag b j) = size a*size b := by
      simp_rw [← mul_sum,tags,← sum_mul,tags]
    have bound (i j : Fin 22) :
        (if G.Adj i j ∧ b (g i)=b (g j) then (1:ℕ) else 0) ≤
        tag q i*tag (q+1) j+tag (q+1) i*tag q j := by
      by_cases h : G.Adj i j ∧ b (g i)=b (g j)
      · rw [if_pos h]
        rcases hb _ _ (maps i j h.1) h.2 with ⟨hi,hj⟩ | ⟨hi,hj⟩ <;> simp [tag,hi,hj]
      · simp [h]
    have sumBound := sum_le_sum (s:=univ) (fun i _ => sum_le_sum (s:=univ) (fun j _ => bound i j))
    simp only [sum_add_distrib,box] at sumBound
    rw [mul_comm (size (q+1))] at sumBound
    exact ⟨fun i => b (g i),sumBound.trans (by omega)⟩

  let highSet (G : SimpleGraph (Fin 22)) := univ.filter fun i => G.degree i=9
  let mask (G : SimpleGraph (Fin 22)) (v : (Fin 22)) := (highSet G).filter fun i => G.Adj v i

  have types (G : SimpleGraph (Fin 22)) (mx : Maximal (fun L : SimpleGraph (Fin 22) => L.CliqueFree 3) G)
      (prof : ∀ i,G.degree i=8 ∨ G.degree i=9) (bad : ∀ c,34≤cost G univ c) (sz : G.edgeFinset.card=92) :
      (highSet G).card=8 ∧ (∀ v∉highSet G,(mask G v).card=4 ∨ (mask G v).card=8) := by
    classical
    let H := highSet G
    let k (v : (Fin 22)) := (mask G v).card
    have cnt := sum_congr (s₁:=(univ : Finset (Fin 22))) rfl (fun i _ => show
        G.degree i=8+(if G.degree i=9 then 1 else 0) by rcases prof i with h|h <;> simp [h])
    simp only [G.sum_degrees_eq_twice_card_edges,sum_add_distrib,←card_filter,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul] at cnt
    change 2*G.edgeFinset.card=22*8+H.card at cnt
    have n : H.card=8 := by omega
    have ind : independent G H := fun i hi j hj =>
      independent9 G mx.1 (fun v => (prof v).elim (fun e => e ▸ (by decide)) (fun e => e.le)) bad i j (mem_filter.mp hi).2 (mem_filter.mp hj).2
    have low (v : (Fin 22)) (hv : v∉H) : G.degree v=8 :=
      (prof v).resolve_right (fun h => hv (mem_filter.mpr ⟨mem_univ _,h⟩))
    have sumH : (∑ i∈H,G.degree i)=72 := by
      rw [sum_congr rfl (fun i hi => (mem_filter.mp hi).2 : ∀ i∈H,G.degree i=9),sum_const,n]
      decide
    have switched (B : Finset (Fin 22)) (dis : Disjoint H B) (ib : independent G B) :
        8*B.card ≤ 3 + 2*∑ i∈B,k i := by
      have cap := switch_bound G bad H B dis ind ib
      have row (v : (Fin 22)) (hv : v∈B) := low v (fun hh => disjoint_left.mp dis hh hv)
      rw [sumH,sum_congr rfl row,sum_const,Nat.nsmul_eq_mul,sz] at cap
      change _ ≤ 92+2*∑ i∈B,k i at cap
      omega
    have three (v : (Fin 22)) (hv : v∉H) : 3≤k v := by
      have r := switched {v} (by simpa using hv) (by simp [independent])
      simp only [card_singleton,sum_singleton] at r
      omega
    have friends (u v : (Fin 22)) (hu : u∉H) (hv : v∉H) (ne : u≠v) (ku : k u=3) (kv : k v=3) : G.Adj u v := by
      by_contra e
      have ib : independent G {u,v} := by
        intro x hx y hy
        simp only [mem_insert,mem_singleton] at hx hy
        rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> first | exact e | exact mt SimpleGraph.Adj.symm e | exact G.loopless.irrefl _
      have r := switched {u,v} (by simp [Finset.disjoint_insert_right,hu,hv]) ib
      simp [ne,ku,kv] at r
    have disjointMasks (v w : (Fin 22)) (e : G.Adj v w) : Disjoint (mask G v) (mask G w) :=
      disjoint_left.mpr fun i a b => mx.1 _ (is3Clique_triple_iff.mpr ⟨e,(mem_filter.mp a).2,(mem_filter.mp b).2⟩)
    have pairCap (v w : (Fin 22)) (e : G.Adj v w) : k v+k w≤8 := by
      have sub : mask G v ∪ mask G w ⊆ H := union_subset (filter_subset _ _) (filter_subset _ _)
      have t := card_le_card sub
      simpa only [card_union_of_disjoint (disjointMasks v w e),n] using t
    let rest (v : (Fin 22)) := (G.neighborFinset v) \ H
    have split (v : (Fin 22)) : (rest v).card+k v=G.degree v := by
      have e : mask G v=G.neighborFinset v ∩ H := by ext i; simp [mask,H,and_comm]
      change (G.neighborFinset v \ H).card+(mask G v).card=_
      rw [e,card_sdiff_add_card_inter,G.card_neighborFinset_eq_degree]
    have opts (v : (Fin 22)) (hv : v∉H) : k v=3 ∨ k v=4 ∨ k v=8 := by
      have s := split v
      rw [low v hv] at s
      have floor := three v hv
      by_contra! other
      have big : k v≥5 := by omega
      have dw (w : (Fin 22)) (hw : w∈rest v) : k w=3 := by
        have t := pairCap v w ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp hw).1)
        have lo := three w (mem_sdiff.mp hw).2
        omega
      have small : (rest v).card≤1 := by
        apply card_le_one_iff.mpr
        intro u w hu hw
        by_contra ne
        have e := friends u w (mem_sdiff.mp hu).2 (mem_sdiff.mp hw).2 ne (dw u hu) (dw w hw)
        exact mx.1 _ (is3Clique_triple_iff.mpr ⟨(G.mem_neighborFinset _ _).mp (mem_sdiff.mp hu).1,
          (G.mem_neighborFinset _ _).mp (mem_sdiff.mp hw).1,e⟩)
      have nonempty : (rest v).Nonempty := card_pos.mp (by omega)
      obtain ⟨w,hw⟩ := nonempty
      have pp := pairCap v w ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp hw).1)
      have := dw w hw
      omega
    let T := Hᶜ.filter fun v => k v=3
    have clique : G.IsClique (T : Set (Fin 22)) := fun a ha b hb ne =>
      friends a b (mem_compl.mp (mem_filter.mp ha).1) (mem_compl.mp (mem_filter.mp hb).1) ne
        (mem_filter.mp ha).2 (mem_filter.mp hb).2
    have few : T.card≤2 := by
      by_contra! large
      obtain ⟨S,hS,card⟩ := exists_subset_card_eq (s:=T) (n:=3) (by omega)
      exact mx.1 S ⟨clique.subset (by exact_mod_cast hS),card⟩
    have mass : (∑ i∈Hᶜ,k i)=72 := by
      have eq (j : (Fin 22)) (hj : j∈H) : (∑ i∈Hᶜ,if G.Adj i j then 1 else (0:ℕ))=G.degree j := by
        rw [←card_filter,←G.card_neighborFinset_eq_degree]
        apply congrArg Finset.card
        ext i
        simp only [mem_filter,mem_compl,G.mem_neighborFinset]
        exact ⟨fun h => h.2.symm,fun h => ⟨fun hi => ind _ hi _ hj h.symm,h.symm⟩⟩
      change (∑ i∈Hᶜ,(H.filter fun j => G.Adj i j).card)=72
      simp only [card_filter]
      rw [sum_comm,sum_congr rfl eq,sumH]
    let Z := Hᶜ.filter fun v => k v=8
    have pt (i : (Fin 22)) (hi : i∈Hᶜ) : k i+(if k i=3 then 1 else 0)=4+4*(if k i=8 then 1 else 0) := by
      rcases opts i (mem_compl.mp hi) with h|h|h <;> simp [h]
    have total := sum_congr (s₁:=Hᶜ) rfl pt
    simp only [sum_add_distrib,←mul_sum,←card_filter,sum_const,card_compl,n,Fintype.card_fin,
      Nat.nsmul_eq_mul] at total
    change _ + T.card = _ + 4*Z.card at total
    rw [mass] at total
    have none : T.card=0 := by omega
    refine ⟨n,fun v hv => (opts v hv).resolve_left ?_⟩
    intro h
    have mem : v∈T := mem_filter.mpr ⟨mem_compl.mpr hv,h⟩
    exact (Nat.not_lt_zero _) ((card_pos.mpr ⟨v,mem⟩).trans_le none.le)

  have exclude (G : SimpleGraph (Fin 22)) (mx : Maximal (fun L : SimpleGraph (Fin 22) => L.CliqueFree 3) G)
      (prof : ∀ i,G.degree i=8 ∨ G.degree i=9) (bad : ∀ c,34≤cost G univ c) (sz : G.edgeFinset.card=92) : False := by
    classical
    let H := highSet G
    let m := mask G
    obtain ⟨nh,opts⟩ := types G mx prof bad sz
    change H.card=8 at nh
    change ∀ v∉H,(m v).card=4 ∨ (m v).card=8 at opts
    have sub (v : (Fin 22)) : m v⊆H := filter_subset _ _
    have invol (v : (Fin 22)) := Finset.sdiff_sdiff_eq_self (sub v)
    have hd (v : (Fin 22)) (hv : v∈H) : G.degree v=9 := (mem_filter.mp hv).2
    have ld (v : (Fin 22)) (hv : v∉H) : G.degree v=8 :=
      (prof v).resolve_right (fun h => hv (mem_filter.mpr ⟨mem_univ _,h⟩))
    have ind (u v : (Fin 22)) (hu : u∈H) (hv : v∈H) := independent9 G mx.1 (fun v => (prof v).elim (fun e => e ▸ (by decide)) (fun e => e.le)) bad u v (hd u hu) (hd v hv)
    have together (u v : (Fin 22)) (e : G.Adj u v) : Disjoint (m u) (m v) :=
      disjoint_left.mpr fun z hu hv => mx.1 _ (is3Clique_triple_iff.mpr ⟨e,(mem_filter.mp hu).2,(mem_filter.mp hv).2⟩)
    let R (u : (Fin 22)) := G.neighborFinset u \ H
    have split (v : (Fin 22)) : (R v).card+(m v).card=G.degree v := by
      have eq : m v=G.neighborFinset v ∩ H := by ext i; simp [m,mask,H,and_comm]
      change (G.neighborFinset v \ H).card+_=_
      rw [eq,card_sdiff_add_card_inter,G.card_neighborFinset_eq_degree]
    have four (v : (Fin 22)) (hv : v∉H) (kv : (m v).card=4) : (R v).card=4 := by
      have := split v
      have := ld v hv
      omega
    have complement (u v : (Fin 22)) (hu : u∉H) (hv : v∉H) (e : G.Adj u v) : (m u).card=4 ∧ (m v).card=4 ∧ m v=H\m u := by
      have ru : v∈R u := mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr e,hv⟩
      have rv : u∈R v := mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr e.symm,hu⟩
      have small (x : (Fin 22)) (hx : x∉H) (h : (R x).Nonempty) : (m x).card=4 := by
        have := split x
        have := ld x hx
        have := card_pos.mpr h
        exact (opts x hx).resolve_right (by omega)
      have ku := small u hu ⟨v,ru⟩
      have kv := small v hv ⟨u,rv⟩
      refine ⟨ku,kv,eq_of_subset_of_card_le ?_ ?_⟩
      · intro j hj
        exact mem_sdiff.mpr ⟨sub _ hj,fun h => disjoint_left.mp (together _ _ e) h hj⟩
      · rw [card_sdiff_of_subset (sub u),nh,ku,kv]
    let family (v : (Fin 22)) := Hᶜ.filter fun i => m i=m v ∨ m i=H\m v
    have size (v : (Fin 22)) (hv : v∉H) (kv : (m v).card=4) : 8≤(family v).card := by
      have n := four v hv kv
      obtain ⟨u,hu⟩ := card_pos.mp (show 0<(R v).card by omega)
      have vu := (G.mem_neighborFinset _ _).mp (mem_sdiff.mp hu).1
      have uh := (mem_sdiff.mp hu).2
      have h := complement v u hv uh vu
      have nd := four u uh h.2.1
      have dis : Disjoint (R u) (R v) := disjoint_left.mpr fun i hi hj => mx.1 _ (is3Clique_triple_iff.mpr
        ⟨vu,(G.mem_neighborFinset _ _).mp (mem_sdiff.mp hj).1,(G.mem_neighborFinset _ _).mp (mem_sdiff.mp hi).1⟩)
      have cover : R u ∪ R v ⊆ family v := by
        intro i hi
        rcases mem_union.mp hi with a|a
        · have out := (mem_sdiff.mp a).2
          have z := (complement u i uh out ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp a).1)).2.2
          rw [h.2.2,invol] at z
          exact mem_filter.mpr ⟨mem_compl.mpr out,Or.inl z⟩
        · have out := (mem_sdiff.mp a).2
          have z := (complement v i hv out ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp a).1)).2.2
          exact mem_filter.mpr ⟨mem_compl.mpr out,Or.inr z⟩
      simpa only [card_union_of_disjoint dis,nd,n] using card_le_card cover
    have mixed : ∃ v,v∉H ∧ (m v).card=4 := by
      by_contra! no
      obtain ⟨h,hh⟩ := card_pos.mp (show 0<H.card by omega)
      have incl : Hᶜ⊆G.neighborFinset h := by
        intro v hv
        have out := mem_compl.mp hv
        have full := (opts v out).resolve_left (no v out)
        have eq := eq_of_subset_of_card_le (sub v) (by omega)
        have hm : h∈m v := eq.symm ▸ hh
        exact (G.mem_neighborFinset _ _).mpr ((mem_filter.mp hm).2.symm)
      have z := card_le_card incl
      rw [card_compl,G.card_neighborFinset_eq_degree,hd h hh,nh] at z
      exact (by decide : ¬Fintype.card (Fin 22)-8≤9) z
    obtain ⟨v,hv,kv⟩ := mixed
    have unique (u : (Fin 22)) (hu : u∉H) (ku : (m u).card=4) : m u=m v ∨ m u=H\m v := by
      by_contra neg
      have dis : Disjoint (family u) (family v) := by
        apply Finset.disjoint_left.mpr
        intro z hz ht
        rcases (mem_filter.mp hz).2 with a|a <;> rcases (mem_filter.mp ht).2 with b|b
        · exact neg (Or.inl (a.symm.trans b))
        · exact neg (Or.inr (a.symm.trans b))
        · have eq := congrArg (H \ ·) (a.symm.trans b)
          rw [invol] at eq
          exact neg (Or.inr eq)
        · have eq := congrArg (H \ ·) (a.symm.trans b)
          rw [invol,invol] at eq
          exact neg (Or.inl eq)
      have s : family u ∪ family v ⊆ Hᶜ := union_subset (filter_subset _ _) (filter_subset _ _)
      have cap := card_le_card s
      rw [card_union_of_disjoint dis,card_compl,nh] at cap
      have := size u hu ku
      have := size v hv kv
      change _ ≤ 22-8 at cap
      omega
    let f (u : (Fin 22)) : Fin 5 := if u∈H then (if u∈m v then 0 else 3) else
      if (m u).card=8 then 4 else if m u=m v then 1 else 2
    have cross (i j : (Fin 22)) (hi : i∈H) (hj : j∉H) (ij : G.Adj i j) :
        f j=f i+1 ∨ f i=f j+1 := by
      have mem : i∈m j := mem_filter.mpr ⟨hi,ij.symm⟩
      rcases opts j hj with a|a
      · rcases unique j hj a with b|b
        · have iv : i∈m v := b ▸ mem
          simp [f,hi,hj,b,kv,iv]
        · have iv : i∉m v := (mem_sdiff.mp (b ▸ mem)).2
          have ne : m j≠m v := fun eq => iv (eq ▸ mem)
          simp [f,hi,hj,a,ne,iv]
      · by_cases c : i∈m v <;> simp [f,hi,hj,a,c]
    have near (i j : (Fin 22)) (ij : G.Adj i j) : f j=f i+1 ∨ f i=f j+1 := by
      by_cases hi : i∈H
      · by_cases hj : j∈H
        · exact (ind i j hi hj ij).elim
        · exact cross i j hi hj ij
      by_cases hj : j∈H
      · exact (cross j i hj hi ij.symm).symm
      obtain ⟨ki,kj,comp⟩ := complement i j hi hj ij
      have neq : m i≠m j := by
        obtain ⟨z,hz⟩ := card_pos.mp (show 0<(m i).card by omega)
        exact fun eq => disjoint_left.mp (together _ _ ij) hz (eq ▸ hz)
      rcases unique i hi ki with a|a
      · have b : m j≠m v := fun b => neq (a.trans b.symm)
        simp [f,hi,hj,kj,a,b,kv]
      · have b : m j=m v := by rw [comp,a,invol]
        have na : m i≠m v := fun h => neq (h.trans b.symm)
        simp [f,hi,hj,ki,na,b,kv]
    obtain ⟨c,z⟩ := cycleCut G f near
    exact (by decide : ¬34≤32) ((bad c).trans z)


  intro G mx bounds hard
  have expensive (c : (Fin 22) → Bool) : 34≤cost G univ c := hard c
  have sep := independent9 G mx.1 (fun i => (bounds i).2) expensive
  let H := highSet G
  let L := univ.filter fun i => G.degree i=7
  have ih : independent G H := fun i hi j hj => sep i j (mem_filter.mp hi).2 (mem_filter.mp hj).2
  have z := switch_bound G expensive H ∅ (disjoint_empty_right _) ih (by simp [independent])
  have mass (i : (Fin 22)) (hi : i∈H) : G.degree i=9 := (mem_filter.mp hi).2
  rw [sum_congr rfl mass,sum_const,Nat.nsmul_eq_mul] at z
  simp only [sum_empty,add_zero,mul_zero] at z
  have eq (i : (Fin 22)) : G.degree i+(if G.degree i=7 then 1 else 0)=8+(if G.degree i=9 then 1 else 0) := by
    obtain ⟨b,t⟩ := bounds i
    rcases (show G.degree i=7 ∨ G.degree i=8 ∨ G.degree i=9 by omega) with e|e|e <;> simp [e]
  have cnt := sum_congr (s₁:=(univ : Finset (Fin 22))) rfl fun i _ => eq i
  simp only [sum_add_distrib,G.sum_degrees_eq_twice_card_edges,←card_filter,sum_const,card_univ,
    Fintype.card_fin,Nat.nsmul_eq_mul] at cnt
  change 2*G.edgeFinset.card+L.card=22*8+H.card at cnt
  have cap : G.edgeFinset.card≤92 := by omega
  by_cases case7 : ∃ i,G.degree i=7
  · obtain ⟨i,hi⟩ := case7
    have mem : i∈L := mem_filter.mpr ⟨mem_univ _,hi⟩
    have pos := card_pos.mpr ⟨i,mem⟩
    exact ⟨sep,by omega⟩
  have prof (i : (Fin 22)) : G.degree i=8 ∨ G.degree i=9 := by
    have ne : G.degree i≠7 := fun e => case7 ⟨i,e⟩
    obtain ⟨b,t⟩ := bounds i
    omega
  refine ⟨sep,?_⟩
  by_contra! lb
  exact exclude G mx prof expensive (by omega)

def H1 : Prop :=
  ∀ K : SimpleGraph (Fin 22), Maximal (fun T : SimpleGraph (Fin 22) => T.CliqueFree 3) K →
    (∀ i,7≤K.degree i ∧ K.degree i≤9) → (∃ i,K.degree i=7) →
    (univ.filter (fun i => K.degree i≤7)).card≤9 →
    (∀ i j, K.degree i=9 → K.degree j=9 → ¬K.Adj i j) →
    84≤K.edgeFinset.card → K.edgeFinset.card≤91 →
    (∀ v,(∑ i∈K.neighborFinset v,K.degree i)+17≤K.edgeFinset.card) →
    ∃ c : Fin 22 → Bool,(∑ i,∑ j,if K.Adj i j ∧ c i=c j then (1:ℕ) else 0)<34

def H2 : Prop :=
  ∀ K : SimpleGraph (Fin 22), Maximal (fun T : SimpleGraph (Fin 22) => T.CliqueFree 3) K →
    (∀ i,K.degree i=8 ∨ K.degree i=9) →
    (∀ i j, K.degree i=9 → K.degree j=9 → ¬K.Adj i j) →
    84≤K.edgeFinset.card → K.edgeFinset.card≤91 →
    (∀ v,(∑ i∈K.neighborFinset v,K.degree i)+17≤K.edgeFinset.card) →
    ∃ c : Fin 22 → Bool,(∑ i,∑ j,if K.Adj i j ∧ c i=c j then (1:ℕ) else 0)<34

theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R3_H2_R1_H2_R1.H1 := by
  classical
  intro low mixed G mx bounds few minEdges _ rootCap
  by_contra! hard
  obtain ⟨sep,cap⟩ := hard_degree_bound G mx bounds hard
  by_cases h : ∃ i,G.degree i=7
  · obtain ⟨c,z⟩ := low G mx bounds h few sep minEdges cap rootCap
    exact Nat.not_lt_of_ge (hard c) z
  have ds (i : Fin 22) : G.degree i=8 ∨ G.degree i=9 := by
    have ne : G.degree i≠7 := fun e => h ⟨i,e⟩
    obtain ⟨l,u⟩ := bounds i
    omega
  obtain ⟨c,z⟩ := mixed G mx ds sep minEdges cap rootCap
  exact Nat.not_lt_of_ge (hard c) z

end OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R3_H2_R1_H2_R1_H1_R1
