import Proofs.Green72HeavyLines

/-!
# Attaining the no-(n−1)-in-line bound on even grids

Delete both main diagonals from an even square grid. Every row and column
loses two points. Each diagonal immediately adjacent to a main diagonal also
loses a point where it crosses the other main diagonal. Every remaining line
has at most `n - 2` grid points. The resulting explicit construction works
for every even `n ≥ 4`.

For the broader dense regime see Proposition 3.1 of
[Kovács, Nagy and Szabó](https://arxiv.org/abs/2502.00176).
-/

namespace Green72.NearSquare

open Finset

private theorem omit_two {t : Finset (ℕ × ℕ)} {n a b : ℕ} (f : ℕ × ℕ → ℕ)
    (inj : Set.InjOn f t) (ha : a < n) (hb : b < n) (hne : a ≠ b)
    (miss : ∀ z ∈ t, f z < n ∧ f z ≠ a ∧ f z ≠ b) : t.card ≤ n - 2 := by
  have sub : t.image f ⊆ ((range n).erase a).erase b := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
    obtain ⟨h, h₁, h₂⟩ := miss z hz
    exact mem_erase.mpr ⟨h₂, mem_erase.mpr ⟨h₁, mem_range.mpr h⟩⟩
  have h := card_le_card sub
  rw [card_image_iff.mpr inj, card_erase_of_mem (mem_erase.mpr ⟨hne.symm, mem_range.mpr hb⟩),
    card_erase_of_mem (mem_range.mpr ha), card_range] at h
  omega

private theorem tilted {t : Finset (ℕ × ℕ)} {m : ℕ} (hm : 2 ≤ m)
    (f g : ℕ × ℕ → ℕ) (inj : Set.InjOn f t) (d : ℤ)
    (h : ∀ z ∈ t, f z < m + m ∧ g z < m + m ∧ f z ≠ g z ∧
      f z + g z ≠ m + m - 1 ∧ (g z : ℤ) - f z = d) : t.card ≤ m + m - 2 := by
  have aux (a b : ℕ) (ha : a < m + m) (hb : b < m + m) (hne : a ≠ b)
      (excl : ∀ x y : ℕ, x < m + m → y < m + m → x ≠ y →
        x + y ≠ m + m - 1 → (y : ℤ) - x = d → x ≠ a ∧ x ≠ b) :
      t.card ≤ m + m - 2 := by
    apply omit_two f inj ha hb hne
    intro z hz
    obtain ⟨hx, hy, hx', hy', hd⟩ := h z hz
    exact ⟨hx, excl _ _ hx hy hx' hy' hd⟩
  by_cases pos : 2 ≤ d
  · exact aux (m + m - 2) (m + m - 1) (by omega) (by omega) (by omega) (by intros; omega)
  by_cases neg : d ≤ -2
  · exact aux 0 1 (by omega) (by omega) (by omega) (by intros; omega)
  by_cases one : d = 1
  · exact aux (m - 1) (m + m - 1) (by omega) (by omega) (by omega) (by intros; omega)
  by_cases zero : d = 0
  · exact aux 0 1 (by omega) (by omega) (by omega) (by intros; omega)
  exact aux 0 m (by omega) (by omega) (by omega) (by intros; omega)

private theorem two_diagonals_allowed {m : ℕ} (hm : 2 ≤ m) {t : Finset (ℕ × ℕ)}
    (hb : ∀ z ∈ t, z.1 < m+m ∧ z.2 < m+m ∧ z.1 ≠ z.2 ∧ z.1 + z.2 ≠ m+m-1)
    (ht : t.card = m+m-1) :
    ¬ Collinear ℝ ({r | ∃ i ∈ t, r = ((i.1 : ℝ), (i.2 : ℝ))} : Set (ℝ × ℝ)) := by
  intro hc
  suffices t.card ≤ m + m - 2 by omega
  obtain ⟨w, hw⟩ := card_pos.mp (show 0 < t.card by omega)
  have bd := hb w hw
  rcases GridLines.four_directions (fun z hz => ⟨(hb z hz).1, (hb z hz).2.1⟩)
    (by omega) hc with ⟨x, h⟩ | ⟨y, h⟩ | ⟨d, h⟩ | ⟨s, h⟩
  · have hx := h w hw
    have inj : Set.InjOn Prod.snd (t : Set (ℕ × ℕ)) :=
      fun a ha b hb' he => Prod.ext ((h a ha).trans (h b hb').symm) he
    apply omit_two Prod.snd inj (a := x) (b := m + m - 1 - x) (by omega) (by omega) (by omega)
    intro z hz
    have hx' := h z hz
    have hb' := hb z hz
    dsimp
    omega
  · have hy := h w hw
    have inj : Set.InjOn Prod.fst (t : Set (ℕ × ℕ)) :=
      fun a ha b hb' he => Prod.ext he ((h a ha).trans (h b hb').symm)
    apply omit_two Prod.fst inj (a := y) (b := m + m - 1 - y) (by omega) (by omega) (by omega)
    intro z hz
    have hy' := h z hz
    have hb' := hb z hz
    dsimp
    omega
  · have inj : Set.InjOn Prod.fst (t : Set (ℕ × ℕ)) := by
      intro a ha b hb' he
      change a.1 = b.1 at he
      have ha' := h a ha
      have hb'' := h b hb'
      exact Prod.ext he (by omega)
    apply tilted hm Prod.fst Prod.snd inj d
    intro z hz
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hb z hz
    exact ⟨h₁, h₂, h₃, h₄, h z hz⟩
  · have inj : Set.InjOn Prod.fst (t : Set (ℕ × ℕ)) := by
      intro a ha b hb' he
      change a.1 = b.1 at he
      have ha' := h a ha
      have hb'' := h b hb'
      exact Prod.ext he (by omega)
    apply tilted hm Prod.fst (fun z => m+m-1-z.2) inj ((m : ℤ) + m - 1 - s)
    intro z hz
    have hs := h z hz
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hb z hz
    dsimp
    omega

/-- Deleting the two main diagonals of an even grid attains the upper bound
with `n - 1` collinear points forbidden. -/
theorem even_case {n : ℕ} (hn : 4 ≤ n) (even : Even n) :
    Green72.NoKInLineFor (n - 1) n := by
  obtain ⟨m, rfl⟩ := even
  have hm : 2 ≤ m := by omega
  let grid := range (m+m) ×ˢ range (m+m)
  let a := (range (m+m)).image (fun x => (x,x))
  let b := (range (m+m)).image (fun x => (x,m+m-1-x))
  have sub : a ∪ b ⊆ grid := by
    intro z hz
    rcases mem_union.mp hz with hz | hz
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
      exact mem_product.mpr ⟨hx, hx⟩
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
      exact mem_product.mpr ⟨hx, mem_range.mpr (by omega)⟩
  have dis : Disjoint a b := by
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    obtain ⟨y, hy, eq⟩ := mem_image.mp hz'
    have h₁ := congrArg Prod.fst eq
    have h₂ := congrArg Prod.snd eq
    simp only at h₁ h₂
    have hx' := mem_range.mp hx
    omega
  have ha : a.card = m+m := by
    rw [show a = _ from rfl, card_image_of_injective _ (fun x y h => congrArg Prod.fst h), card_range]
  have hb : b.card = m+m := by
    rw [show b = _ from rfl, card_image_of_injective _ (fun x y h => congrArg Prod.fst h), card_range]
  let S := grid \ (a ∪ b)
  have bound (z : ℕ × ℕ) (hz : z ∈ S) :
      z.1 < m+m ∧ z.2 < m+m ∧ z.1 ≠ z.2 ∧ z.1+z.2 ≠ m+m-1 := by
    obtain ⟨hg, hh⟩ := mem_sdiff.mp hz
    obtain ⟨hx, hy⟩ := mem_product.mp hg
    refine ⟨mem_range.mp hx, mem_range.mp hy, ?_, ?_⟩
    · intro he
      exact hh (mem_union_left _ (mem_image.mpr ⟨z.1, hx, Prod.ext rfl he⟩))
    · intro he
      apply hh
      apply mem_union_right
      exact mem_image.mpr ⟨z.1, hx, Prod.ext rfl (by dsimp; omega)⟩
  apply le_antisymm Green72.allowedSetSize_le
  apply le_csSup
  · refine ⟨(m+m)*(m+m), ?_⟩
    rintro r ⟨s,rfl,hs⟩
    have h : s ⊆ grid := fun z hz => mem_product.mpr
      ⟨mem_range.mpr (hs.is_bounded z hz).1, mem_range.mpr (hs.is_bounded z hz).2⟩
    simpa [grid] using card_le_card h
  · refine ⟨S, ?_, ⟨fun z hz => ⟨(bound z hz).1, (bound z hz).2.1⟩, ?_⟩⟩
    · simp only [S, card_sdiff_of_subset sub, card_union_of_disjoint dis, ha, hb,
        grid, card_product, card_range]
      rw [Nat.sub_mul, Nat.sub_mul]
      simp only [one_mul]
      omega
    · intro t hsub hcard
      exact two_diagonals_allowed hm (fun z hz => bound z (hsub hz)) hcard

end Green72.NearSquare
