import OMAReductions.R_Erdos23_erdos_23_variants_n5_R1_H1_R1

/-!
# Extending a five-cut Clebsch certificate over two arbitrary vertices

Each vertex is inserted on its cheaper side. Ordered edge counts in the
proof count each unordered edge twice. The auxiliary lemmas erase_total,
extend_color and edge_sum are from the merged Erdős 23 n5 R2 reduction
(PR 4581), included here because the checker imports only the parent.
-/

namespace Erdos23.TwoVertexCore
open SimpleGraph Finset
open scoped Classical

/-- The five generators of the folded four-cube on four-bit labels. -/
def linked (a b : Fin 16) : Prop :=
  let d := a.val ^^^ b.val
  d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8 ∨ d = 15

/-- Cut i is the parity of all four bits except bit i. Cut 4 uses all bits. -/
def side (i : Fin 5) (a : Fin 16) : Bool :=
  ((List.range 4).filter fun j => j ≠ i.val && a.val.testBit j).length % 2 == 1

set_option maxRecDepth 4096 in
theorem one_uncut : ∀ a b : Fin 16, linked a b →
    (univ.filter fun i : Fin 5 => side i a = side i b).card = 1 := by
  unfold linked
  decide +kernel


lemma erase_total {V : Type*} [DecidableEq V] (W : Finset V) {x : V} (hx : x∈W)
    (w : V → V → ℕ) (sym : ∀ i j,w i j = w j i) (diag : w x x=0) :
    (∑ i ∈ W, ∑ j ∈ W, w i j) =
      (∑ i ∈ W.erase x, ∑ j ∈ W.erase x, w i j) + 2*(∑ j ∈ W.erase x,w x j) := by
  let T := W.erase x
  have nx : x∉T := notMem_erase _ _
  have eqW : insert x T = W := insert_erase hx
  change (∑ i ∈ W, ∑ j ∈ W, w i j) = (∑ i ∈ T,∑ j ∈ T,w i j)+2*∑ j ∈ T,w x j
  conv_lhs => rw [←eqW]
  simp only [sum_insert nx,diag,zero_add,sum_add_distrib]
  have swap : (∑ i ∈ T,w i x) = ∑ i ∈ T,w x i := sum_congr rfl (fun i _ => sym i x)
  omega

lemma extend_color {V : Type*} [DecidableEq V] (W : Finset V) {x : V} (hx : x∈W)
    (w : V → V → ℕ) (sym : ∀ i j,w i j=w j i) (diag : ∀ i,w i i=0) (c : V → Bool) :
    ∃ f : V → Bool, (∑ i ∈ W, ∑ j ∈ W, if f i=f j then w i j else 0) ≤
      (∑ i ∈ W.erase x,∑ j ∈ W.erase x,if c i=c j then w i j else 0) +
        2*((∑ j ∈ W.erase x,w x j)/2) := by
  classical
  let T := W.erase x
  let count (b : Bool) := ∑ j ∈ T, if b=c j then w x j else 0
  have partition : count false + count true = ∑ j ∈ T,w x j := by
    dsimp [count]; rw [←sum_add_distrib]; apply sum_congr rfl; intro j _; cases c j <;> simp
  have pick : ∃ b : Bool, count b ≤ (∑ j ∈ T,w x j)/2 := by
    by_cases b : count false ≤ count true
    · exact ⟨false,by omega⟩
    · exact ⟨true,by omega⟩
  obtain ⟨b,hb⟩ := pick
  let f i := if i=x then b else c i
  let cost (i j : V) := if f i=f j then w i j else 0
  have sy (i j : V) : cost i j=cost j i := by
    by_cases e : f i=f j
    · simp [cost,e,sym i j]
    · simp [cost,e,Ne.symm e]
  have eq := erase_total W hx cost sy (by simp [cost,diag])
  have agree (i : V) (h : i∈T) : f i=c i := if_neg (mem_erase.mp h).1
  have row : (∑ j ∈ T,cost x j) = count b := by
    apply sum_congr rfl; intro j hj; simp [cost,agree _ hj,f]
  have sub : (∑ i ∈ T,∑ j ∈ T,cost i j) =
      ∑ i ∈ T,∑ j ∈ T,if c i=c j then w i j else 0 := by
    apply sum_congr rfl; intro i hi; apply sum_congr rfl; intro j hj
    simp [cost,agree _ hi,agree _ hj]
  refine ⟨f,?_⟩
  change (∑ i ∈ W,∑ j ∈ W,cost i j) ≤ (∑ i ∈ T,∑ j ∈ T,if c i=c j then w i j else 0)+2*((∑ j ∈ T,w x j)/2)
  change (∑ i ∈ W,∑ j ∈ W,cost i j) = (∑ i ∈ T,∑ j ∈ T,cost i j)+2*(∑ j ∈ T,cost x j) at eq
  rw [eq,sub,row]; omega

lemma edge_sum {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ i, ∑ j, if G.Adj i j then 1 else 0) = 2*G.edgeFinset.card := by
  classical
  rw [←G.sum_degrees_eq_twice_card_edges]
  apply sum_congr rfl
  intro i _
  simp [←G.card_neighborFinset_eq_degree,G.neighborFinset_eq_filter,Finset.sum_boole]


/-- Sum the five losses over all ordered edges of the labelled core. -/
lemma core_cut (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj] (W : Finset (Fin 25))
    (label : Fin 25 → Fin 16)
    (hl : ∀ u ∈ W, ∀ v ∈ W, G.Adj u v → linked (label u) (label v)) :
    ∃ c : Fin 25 → Bool,
      5 * (∑ u ∈ W, ∑ v ∈ W, if c u = c v then (if G.Adj u v then 1 else 0) else 0) ≤
        (∑ u ∈ W, ∑ v ∈ W, if G.Adj u v then 1 else 0 : ℕ) := by
  classical
  let cost (i : Fin 5) (u v : Fin 25) : ℕ :=
    if side i (label u) = side i (label v) then (if G.Adj u v then 1 else 0) else 0
  have one u (hu : u ∈ W) v (hv : v ∈ W) :
      (∑ i, cost i u v) = if G.Adj u v then 1 else 0 := by
    by_cases h : G.Adj u v
    · simpa [cost, h, ← Finset.card_filter] using one_uncut (label u) (label v) (hl u hu v hv h)
    · simp [cost, h]
  let total := ∑ u ∈ W, ∑ v ∈ W, if G.Adj u v then 1 else 0
  let loss (i : Fin 5) := ∑ u ∈ W, ∑ v ∈ W, cost i u v
  have count : (∑ i, loss i) = total := by
    unfold loss total
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u hu
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (one u hu)
  have pick : ∃ i, loss i ≤ total / 5 := by
    by_contra! hn
    have h := Finset.sum_le_sum (s := (univ : Finset (Fin 5)))
      (f := fun _ => total / 5 + 1) (g := loss) (fun i _ => hn i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, count] at h
    omega
  obtain ⟨i, hi⟩ := pick
  exact ⟨fun u => side i (label u), show 5 * loss i ≤ total by omega⟩

lemma cut_from_ordered_loss (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (f : Fin 25 → Bool)
    (bound : (∑ u, ∑ v, if f u = f v then (if G.Adj u v then 1 else 0) else 0) ≤ (51 : ℕ)) :
    ∃ S : Finset (Fin 25),
      (G.edgeFinset.filter (fun e => ∀ u ∈ e, ∀ v ∈ e, (u ∈ S ↔ v ∈ S))).card ≤ 25 := by
  classical
  let M : SimpleGraph (Fin 25) := {
    Adj := fun u v => G.Adj u v ∧ f u = f v
    symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
    loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩ }
  let S := univ.filter (fun u => f u = true)
  have edgeEq : M.edgeFinset =
      G.edgeFinset.filter (fun e => ∀ u ∈ e, ∀ v ∈ e, (u ∈ S ↔ v ∈ S)) := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      rw [Finset.mem_filter, OMA.R_Erdos23_erdos_23_variants_n5_R1.same_mk S u v]
      simp only [mem_edgeFinset, mem_edgeSet, S, Finset.mem_filter, Finset.mem_univ, true_and]
      change (G.Adj u v ∧ f u = f v) ↔ G.Adj u v ∧ (f u = true ↔ f v = true)
      cases f u <;> cases f v <;> simp
  have count := edge_sum M
  have eq : (∑ u, ∑ v, if M.Adj u v then 1 else 0 : ℕ) =
      ∑ u, ∑ v, if f u = f v then (if G.Adj u v then 1 else 0) else 0 := by
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro v _
    by_cases h : f u = f v <;> simp [M, h]
  refine ⟨S, ?_⟩
  rw [← edgeEq]
  omega

end Erdos23.TwoVertexCore

open Erdos23.TwoVertexCore SimpleGraph Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R1.H1 := by
  intro G inst x y label hxy hm hx hy hl
  classical
  let U : Finset (Fin 25) := univ.erase x
  let W := U.erase y
  have hyU : y ∈ U := mem_erase.mpr ⟨hxy.symm, mem_univ _⟩
  let w (u v : Fin 25) : ℕ := if G.Adj u v then 1 else 0
  have sym (u v : Fin 25) : w u v = w v u := by simp only [w, G.adj_comm u v]
  have diag (u : Fin 25) : w u u = 0 := by simp [w]
  have labelW : ∀ u ∈ W, ∀ v ∈ W, G.Adj u v → linked (label u) (label v) := by
    intro u hu v hv
    exact hl u v (mem_erase.mp (mem_erase.mp hu).2).1 (mem_erase.mp hu).1
      (mem_erase.mp (mem_erase.mp hv).2).1 (mem_erase.mp hv).1
  obtain ⟨c, hc⟩ := core_cut G W label labelW
  obtain ⟨f, hf⟩ := extend_color U hyU w sym diag c
  obtain ⟨g, hg⟩ := extend_color univ (mem_univ x) w sym diag f
  let dx := ∑ j ∈ U, w x j
  let dy := ∑ j ∈ W, w y j
  have row (v : Fin 25) (T : Finset (Fin 25)) : (∑ j ∈ T, w v j) ≤ G.degree v := by
    calc
      _ ≤ ∑ j, w v j := Finset.sum_le_univ_sum_of_nonneg (fun j => Nat.zero_le _)
      _ = G.degree v := by simp [w, ← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
  have ex : dx ≤ 13 := (row x U).trans hx
  have ey : dy ≤ 13 := (row y W).trans hy
  have tx := erase_total univ (mem_univ x) w sym (diag x)
  have ty := erase_total U hyU w sym (diag y)
  have tall := edge_sum G
  change (∑ i, ∑ j, w i j) = 2 * G.edgeFinset.card at tall
  change (∑ i, ∑ j, w i j) = (∑ i ∈ U, ∑ j ∈ U, w i j) + 2 * dx at tx
  change (∑ i ∈ U, ∑ j ∈ U, w i j) = (∑ i ∈ W, ∑ j ∈ W, w i j) + 2 * dy at ty
  change 5 * (∑ i ∈ W, ∑ j ∈ W, if c i = c j then w i j else 0) ≤
    ∑ i ∈ W, ∑ j ∈ W, w i j at hc
  change (∑ i ∈ U, ∑ j ∈ U, if f i = f j then w i j else 0) ≤
    (∑ i ∈ W, ∑ j ∈ W, if c i = c j then w i j else 0) + 2 * (dy / 2) at hf
  change (∑ i, ∑ j, if g i = g j then w i j else 0) ≤
    (∑ i ∈ U, ∑ j ∈ U, if f i = f j then w i j else 0) + 2 * (dx / 2) at hg
  apply cut_from_ordered_loss G g
  change (∑ i, ∑ j, if g i = g j then w i j else 0) ≤ 51
  have ax : 5 * (dx / 2) ≤ dx + 18 := by omega
  have ay : 5 * (dy / 2) ≤ dy + 18 := by omega
  omega
