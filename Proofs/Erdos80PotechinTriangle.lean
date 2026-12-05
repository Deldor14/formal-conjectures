import FormalConjectures.ErdosProblems.«80»

/-!
# Degree sum of a triangle and the book number

Aaron Potechin, [*A Note on a Problem of Erdős and Rothschild*,
Lemma 2.1](https://arxiv.org/abs/1412.1838), bounds the sum of the three
degrees in a triangle using the number of vertices and the largest number
of triangles sharing an edge. Here all degrees are taken in the ambient
graph. The counting argument applies to every finite simple graph.
-/

namespace Erdos80

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem commonNeighbors_card_le_book {u v : V} (huv : G.Adj u v) :
    (G.neighborFinset u ∩ G.neighborFinset v).card ≤ bookNumber G := by
  classical
  calc
    _ ≤ (G.trianglesContaining s(u, v)).card := by
      apply Finset.card_le_card_of_injOn (fun x : V => ({u, v, x} : Finset V))
      · intro x hx
        obtain ⟨hu, hv⟩ := mem_inter.mp hx
        change ({u, v, x} : Finset V) ∈ G.trianglesContaining s(u, v)
        open scoped Classical in
        simp only [trianglesContaining, mem_filter, SimpleGraph.mem_cliqueFinset_iff]
        refine ⟨SimpleGraph.is3Clique_triple_iff.mpr
          ⟨huv, (G.mem_neighborFinset u x).mp hu, (G.mem_neighborFinset v x).mp hv⟩, ?_⟩
        intro z hz
        simp only [Sym2.mem_toFinset, Sym2.mem_iff] at hz
        rcases hz with rfl | rfl <;> simp
      · intro x hx y _ heq
        obtain ⟨hu, hv⟩ := mem_inter.mp hx
        have hxu := ((G.mem_neighborFinset u x).mp hu).ne.symm
        have hxv := ((G.mem_neighborFinset v x).mp hv).ne.symm
        have hx' : x ∈ ({u, v, x} : Finset V) := by simp
        rw [show ({u, v, x} : Finset V) = {u, v, y} from heq] at hx'
        simpa [hxu, hxv] using hx'
    _ ≤ bookNumber G := Finset.le_sup (f := fun e => (G.trianglesContaining e).card)
      (show s(u, v) ∈ G.edgeFinset from G.mem_edgeFinset.mpr huv)

/-- Potechin's Lemma 2.1. The three vertex degrees in a triangle sum to at
most the number of vertices plus three times the book number. -/
theorem triangle_degree_sum_le_card_add_three_mul_bookNumber {u v w : V}
    (huv : G.Adj u v) (huw : G.Adj u w) (hvw : G.Adj v w) :
    G.degree u + G.degree v + G.degree w ≤ Fintype.card V + 3 * bookNumber G := by
  classical
  let A := G.neighborFinset u
  let B := G.neighborFinset v
  let C := G.neighborFinset w
  have hab : (A ∩ B).card ≤ bookNumber G := commonNeighbors_card_le_book G huv
  have hac : (A ∩ C).card ≤ bookNumber G := commonNeighbors_card_le_book G huw
  have hbc : (B ∩ C).card ≤ bookNumber G := commonNeighbors_card_le_book G hvw
  have h₁ := Finset.card_union_add_card_inter A B
  have h₂ := Finset.card_union_add_card_inter (A ∪ B) C
  have h₃ := Finset.card_union_le (A ∩ C) (B ∩ C)
  have h₄ := Finset.card_le_univ ((A ∪ B) ∪ C)
  rw [Finset.union_inter_distrib_right] at h₂
  change A.card + B.card + C.card ≤ _
  omega

end Erdos80
