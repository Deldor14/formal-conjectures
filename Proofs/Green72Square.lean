import FormalConjectures.GreensOpenProblems.«72»

/-!
# Attaining the no-N-in-line bound on the N by N grid

Remove the graph of a permutation which meets both long diagonals. A nonvertical
line through N grid points visits every column. Its integer slope, read from
columns zero and one, is zero or ±1. The removed permutation meets each of
the resulting horizontal lines and both diagonals. Rows and columns are indexed
from zero. The permutation exchanges 1 and N−2 and fixes the other indices.

This is the case k = N of the predicate in
[Green 72](https://github.com/google-deepmind/formal-conjectures/blob/4cd9f908559b43f5c381bd90efdee87d94377ad2/FormalConjectures/GreensOpenProblems/72.lean).
-/

namespace Green72.SquareGrid

open Finset

private theorem covers {t : Finset (ℕ × ℕ)} {n : ℕ} (ht : t.card = n)
    (f : ℕ × ℕ → ℕ) (hb : ∀ a ∈ t, f a < n) (hinj : Set.InjOn f t) :
    ∀ x < n, ∃ a ∈ t, f a = x := by
  have hsub : t.image f ⊆ range n := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (hb _ ha)
  have heq : t.image f = range n := eq_of_subset_of_card_le hsub (by
    rw [card_range, card_image_iff.mpr hinj, ht])
  intro x hx
  exact mem_image.mp (heq ▸ mem_range.mpr hx)

private theorem determinant {t : Finset (ℕ × ℕ)}
    (h : Collinear ℝ ({r | ∃ i ∈ t, r = ((i.1 : ℝ), (i.2 : ℝ))} : Set (ℝ × ℝ)))
    (p q z : ℕ × ℕ) (hp : p ∈ t) (hq : q ∈ t) (hz : z ∈ t) :
    ((q.1 : ℤ) - p.1) * ((z.2 : ℤ) - p.2) =
      ((q.2 : ℤ) - p.2) * ((z.1 : ℤ) - p.1) := by
  obtain ⟨b, v, hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp h
  have coords (a : ℕ × ℕ) (ha : a ∈ t) :
      ∃ s : ℝ, (a.1 : ℝ) = s * v.1 + b.1 ∧ (a.2 : ℝ) = s * v.2 + b.2 := by
    obtain ⟨s, hs⟩ := hv _ ⟨a, ha, rfl⟩
    exact ⟨s, congrArg Prod.fst hs, congrArg Prod.snd hs⟩
  obtain ⟨s, hsx, hsy⟩ := coords p hp
  obtain ⟨u, hux, huy⟩ := coords q hq
  obtain ⟨w, hwx, hwy⟩ := coords z hz
  have hR : ((q.1 : ℝ) - p.1) * ((z.2 : ℝ) - p.2) =
      ((q.2 : ℝ) - p.2) * ((z.1 : ℝ) - p.1) := by
    rw [hsx, hsy, hux, huy, hwx, hwy]
    ring
  exact_mod_cast hR

private theorem excludes_full_line {n : ℕ} (hn : 3 ≤ n) (σ : Equiv.Perm ℕ)
    (hrange : ∀ i < n, σ i < n) (hself : ∀ i, σ (σ i) = i)
    (hzero : σ 0 = 0) (hone : σ 1 = n - 2)
    (t : Finset (ℕ × ℕ)) (ht : t.card = n)
    (hb : ∀ z ∈ t, z.1 < n ∧ z.2 < n ∧ z.2 ≠ σ z.1) :
    ¬ Collinear ℝ ({r | ∃ i ∈ t, r = ((i.1 : ℝ), (i.2 : ℝ))} : Set (ℝ × ℝ)) := by
  intro hc
  by_cases hx : Set.InjOn Prod.fst (t : Set (ℕ × ℕ))
  · have cov := covers ht Prod.fst (fun a ha => (hb a ha).1) hx
    obtain ⟨⟨_, a⟩, ha, rfl⟩ := cov 0 (by omega)
    obtain ⟨⟨_, b⟩, hB, rfl⟩ := cov 1 (by omega)
    have hline (x y : ℕ) (hxy : (x,y) ∈ t) :
        (y : ℤ) - a = (x : ℤ) * ((b : ℤ) - a) := by
      simpa [mul_comm] using determinant hc (0,a) (1,b) (x,y) ha hB hxy
    have ha_lt : a < n := (hb _ ha).2.1
    have hb_lt : b < n := (hb _ hB).2.1
    obtain ⟨⟨_, last⟩, hL, rfl⟩ := cov (n - 1) (by omega)
    have hlast : last < n := (hb _ hL).2.1
    have he := hline _ _ hL
    rw [Nat.cast_sub (by omega : 1 ≤ n)] at he
    push_cast at he
    have hn0 : 0 ≤ (n : ℤ) - 1 := by omega
    rcases lt_trichotomy a b with hab | hab | hab
    · have hprod := mul_nonneg hn0 (show 0 ≤ (b : ℤ) - a - 1 by omega)
      have hA : a = 0 := by nlinarith
      exact (hb _ ha).2.2 (hA.trans hzero.symm)
    · obtain ⟨⟨_, y⟩, hy, rfl⟩ := cov (σ a) (hrange _ ha_lt)
      have hY := hline _ _ hy
      rw [hab] at hY
      simp at hY
      exact (hb _ hy).2.2 (by rw [hself]; omega)
    · have hprod := mul_nonneg hn0 (show 0 ≤ (a : ℤ) - b - 1 by omega)
      have hA : (a : ℤ) = n - 1 := by nlinarith
      have hBval : b = n - 2 := by
        by_contra hne
        have hprod' := mul_nonneg hn0 (show 0 ≤ (a : ℤ) - b - 2 by omega)
        nlinarith
      exact (hb _ hB).2.2 (hBval.trans hone.symm)
  · change ¬ (∀ ⦃a⦄, a ∈ t → ∀ ⦃b⦄, b ∈ t → a.1 = b.1 → a = b) at hx
    push Not at hx
    obtain ⟨a, ha, b, hb', hx', hne⟩ := hx
    have hyne : b.2 ≠ a.2 := fun h => hne (Prod.ext hx' h.symm)
    have hcol (z : ℕ × ℕ) (hz : z ∈ t) : z.1 = a.1 := by
      have hd := determinant hc a b z ha hb' hz
      rw [hx'] at hd
      simp only [sub_self, zero_mul] at hd
      have hy : (b.2 : ℤ) - a.2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hyne)
      rw [hx']
      exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp hd.symm).resolve_left hy)
    have hi : Set.InjOn Prod.snd (t : Set (ℕ × ℕ)) := by
      intro u hu v hv huv
      exact Prod.ext ((hcol u hu).trans (hcol v hv).symm) huv
    obtain ⟨z, hz, he⟩ := covers ht Prod.snd (fun p hp => (hb p hp).2.1) hi
      (σ a.1) (hrange _ (hb _ ha).1)
    exact (hb _ hz).2.2 (by rw [hcol z hz]; exact he)

/-- On the boundary N = k, deleting one point in each row and column attains
the pigeonhole bound. -/
theorem diagonal_case {n : ℕ} (hn : 3 ≤ n) : Green72.NoKInLineFor n n := by
  classical
  let σ : Equiv.Perm ℕ := Equiv.swap 1 (n - 2)
  have hrange (i : ℕ) (hi : i < n) : σ i < n := by
    simp only [σ, Equiv.swap_apply_def]
    split_ifs <;> omega
  have hzero : σ 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have hone : σ 1 = n - 2 := Equiv.swap_apply_left ..
  let grid := range n ×ˢ range n
  let holes := (range n).image (fun x => (x, σ x))
  have hsub : holes ⊆ grid := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨hx, mem_range.mpr (hrange _ (mem_range.mp hx))⟩
  have hsize : (grid \ holes).card = (n - 1) * n := by
    rw [card_sdiff_of_subset hsub]
    have hi : Function.Injective (fun x : ℕ => (x, σ x)) := fun _ _ h => congrArg Prod.fst h
    simp [grid, holes, card_image_of_injective _ hi, Nat.sub_mul]
  have hb (z : ℕ × ℕ) (hz : z ∈ grid \ holes) :
      z.1 < n ∧ z.2 < n ∧ z.2 ≠ σ z.1 := by
    obtain ⟨hz, hh⟩ := mem_sdiff.mp hz
    obtain ⟨hx, hy⟩ := mem_product.mp hz
    refine ⟨mem_range.mp hx, mem_range.mp hy, fun h => hh ?_⟩
    exact mem_image.mpr ⟨z.1, hx, Prod.ext rfl h.symm⟩
  apply le_antisymm Green72.allowedSetSize_le
  apply le_csSup
  · refine ⟨n*n, ?_⟩
    rintro r ⟨s, rfl, hs⟩
    have h : s ⊆ grid := fun z hz => mem_product.mpr
      ⟨mem_range.mpr (hs.is_bounded z hz).1, mem_range.mpr (hs.is_bounded z hz).2⟩
    simpa [grid] using card_le_card h
  · refine ⟨grid \ holes, hsize.symm, ⟨fun z hz => ⟨(hb z hz).1, (hb z hz).2.1⟩, ?_⟩⟩
    intro t ht hcard
    exact excludes_full_line hn σ hrange (fun i => Equiv.swap_apply_self ..) hzero hone
      t hcard (fun z hz => hb z (ht hz))

end Green72.SquareGrid
