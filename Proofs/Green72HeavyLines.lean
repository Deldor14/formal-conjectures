import FormalConjectures.GreensOpenProblems.«72»

/-!
# Directions of long secants of a square lattice grid

More than `(n + 1) / 2` lattice points in a line in the `n × n` grid force
one of four directions. If both coordinate projections are injective, each
has consecutive values. The corresponding two lattice segments have integer
slopes with respect to the horizontal and vertical axes respectively. Their
parallelism says that these two integers multiply to one.

This makes explicit the long-secant observation used in Proposition 3.1 of
[Kovács, Nagy and Szabó](https://arxiv.org/abs/2502.00176).
-/

namespace Green72.GridLines

open Finset

private theorem adjacent {t : Finset (ℕ × ℕ)} {n : ℕ} (f : ℕ × ℕ → ℕ)
    (bound : ∀ a ∈ t, f a < n) (inj : Set.InjOn f t) (large : n + 1 < 2 * t.card) :
    ∃ p ∈ t, ∃ q ∈ t, f q = f p + 1 := by
  let s := t.image f
  have inside (x : ℕ) (hx : x ∈ s) : x < n := by
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    exact bound p hp
  have sub : s ∪ s.image Nat.succ ⊆ range (n + 1) := by
    intro x hx
    apply mem_range.mpr
    rcases mem_union.mp hx with hx | hx
    · exact Nat.lt_succ_of_lt (inside x hx)
    · obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      exact Nat.succ_lt_succ (inside y hy)
  have overlap : ¬ Disjoint s (s.image Nat.succ) := by
    intro dis
    have h := card_le_card sub
    rw [card_union_of_disjoint dis, card_image_of_injective _ Nat.succ_injective,
      card_range] at h
    have hs : s.card = t.card := card_image_iff.mpr inj
    omega
  obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.mp overlap
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hx'
  obtain ⟨p, hp, hpy⟩ := mem_image.mp hy
  obtain ⟨q, hq, hqy⟩ := mem_image.mp hx
  exact ⟨p, hp, q, hq, by omega⟩

/-- If twice the number of collinear grid points exceeds `n + 1`, they lie in
a row, a column, or a diagonal of slope `1` or `-1`. -/
theorem four_directions {t : Finset (ℕ × ℕ)} {n : ℕ}
    (bound : ∀ z ∈ t, z.1 < n ∧ z.2 < n) (large : n + 1 < 2 * t.card)
    (col : Collinear ℝ ({r | ∃ i ∈ t, r = ((i.1 : ℝ), (i.2 : ℝ))} : Set (ℝ × ℝ))) :
    (∃ x : ℕ, ∀ z ∈ t, z.1 = x) ∨ (∃ y : ℕ, ∀ z ∈ t, z.2 = y) ∨
    (∃ d : ℤ, ∀ z ∈ t, (z.2 : ℤ) - z.1 = d) ∨ (∃ d : ℕ, ∀ z ∈ t, z.1 + z.2 = d) := by
  obtain ⟨b, v, hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp col
  have coords (a : ℕ × ℕ) (ha : a ∈ t) :
      ∃ s : ℝ, (a.1 : ℝ) = s * v.1 + b.1 ∧ (a.2 : ℝ) = s * v.2 + b.2 := by
    obtain ⟨s, hs⟩ := hv _ ⟨a, ha, rfl⟩
    exact ⟨s, congrArg Prod.fst hs, congrArg Prod.snd hs⟩
  obtain ⟨w, hw⟩ := card_pos.mp (show 0 < t.card by omega)
  obtain ⟨u, hux, huy⟩ := coords w hw
  by_cases vx : v.1 = 0
  · left
    refine ⟨w.1, fun p hp => ?_⟩
    obtain ⟨s, hs, _⟩ := coords p hp
    exact_mod_cast (show (p.1 : ℝ) = w.1 by rw [hs, hux, vx]; ring)
  by_cases vy : v.2 = 0
  · right; left
    refine ⟨w.2, fun p hp => ?_⟩
    obtain ⟨s, _, hs⟩ := coords p hp
    exact_mod_cast (show (p.2 : ℝ) = w.2 by rw [hs, huy, vy]; ring)
  have ix : Set.InjOn Prod.fst (t : Set (ℕ × ℕ)) := by
    intro p hp q hq he
    obtain ⟨s, hsx, hsy⟩ := coords p hp
    obtain ⟨r, hrx, hry⟩ := coords q hq
    have he' : (p.1 : ℝ) = q.1 := by exact_mod_cast he
    rw [hsx, hrx] at he'
    have hsr := mul_right_cancel₀ vx (add_right_cancel he')
    exact Prod.ext he (by exact_mod_cast (show (p.2 : ℝ) = q.2 by rw [hsy, hry, hsr]))
  have iy : Set.InjOn Prod.snd (t : Set (ℕ × ℕ)) := by
    intro p hp q hq he
    obtain ⟨s, hsx, hsy⟩ := coords p hp
    obtain ⟨r, hrx, hry⟩ := coords q hq
    have he' : (p.2 : ℝ) = q.2 := by exact_mod_cast he
    rw [hsy, hry] at he'
    have hsr := mul_right_cancel₀ vy (add_right_cancel he')
    exact Prod.ext (by exact_mod_cast (show (p.1 : ℝ) = q.1 by rw [hsx, hrx, hsr])) he
  obtain ⟨p, hp, q, hq, hqp⟩ := adjacent Prod.fst (fun a ha => (bound a ha).1) ix large
  obtain ⟨s, hsx, hsy⟩ := coords p hp
  obtain ⟨r, hrx, hry⟩ := coords q hq
  have hdx : (q.1 : ℝ) - p.1 = 1 := by
    change q.1 = p.1 + 1 at hqp
    exact_mod_cast (show (q.1 : ℤ) - p.1 = 1 by omega)
  have eqn (a : ℕ × ℕ) (ha : a ∈ t) (c : ℕ × ℕ) (hc : c ∈ t) :
      (c.2 : ℤ) - a.2 = ((q.2 : ℤ) - p.2) * ((c.1 : ℤ) - a.1) := by
    obtain ⟨i, hix, hiy⟩ := coords a ha
    obtain ⟨j, hjx, hjy⟩ := coords c hc
    have hR : (c.2 : ℝ) - a.2 = ((q.2 : ℝ) - p.2) * ((c.1 : ℝ) - a.1) := by
      calc
        _ = ((q.1 : ℝ) - p.1) * ((c.2 : ℝ) - a.2) := by rw [hdx, one_mul]
        _ = _ := by rw [hrx, hsx, hjy, hiy, hry, hsy, hjx, hix]; ring
    exact_mod_cast hR
  obtain ⟨a, ha, c, hc, hca⟩ := adjacent Prod.snd (fun z hz => (bound z hz).2) iy large
  change c.2 = a.2 + 1 at hca
  have hstep : (c.2 : ℤ) - a.2 = 1 := by omega
  have hunit := (eqn a ha c hc).symm.trans hstep
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hunit with h | h
  · refine Or.inr (Or.inr (Or.inl ⟨(p.2 : ℤ) - p.1, fun z hz => ?_⟩))
    have hz' := eqn p hp z hz
    rw [h, one_mul] at hz'
    omega
  · refine Or.inr (Or.inr (Or.inr ⟨p.1 + p.2, fun z hz => ?_⟩))
    have hz' := eqn p hp z hz
    rw [h, neg_one_mul] at hz'
    omega

end Green72.GridLines
