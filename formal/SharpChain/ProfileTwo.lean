import SharpChain.ProfileInterval

/-! The exact capacity of a rank-two interval. -/

noncomputable section
namespace SharpChain.Profile

open scoped Classical

private theorem score_two_scalar {s m n X P : ℝ}
    (hn : 1 ≤ n) (hm : m ≤ s) (hs : s ≤ n*m)
    (hX : X ≤ s*m) (hP : s^2-X ≤ P) :
    2*(s-m)-P ≤ 1-1/n := by
  have hn' : 0 < n := zero_lt_one.trans_le hn
  have hc : 0 ≤ 1-1/n := sub_nonneg.mpr
    ((div_le_iff₀ hn').mpr (by simpa using hn))
  have hb : 2*(s-m)-P ≤ (2-s)*(s-m) := by linarith only [hP,hX]
  refine hb.trans ?_
  rcases le_total 2 s with h|h
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_nonneg.mpr hm)).trans hc
  have ht : s/n ≤ m := (div_le_iff₀ hn').mpr (by rwa [mul_comm])
  have hl : s-m ≤ (1-1/n)*s := by
    rw [sub_mul,one_mul,one_div,inv_mul_eq_div]
    exact sub_le_sub_left ht _
  have ha := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr h)
  linarith only [ha, mul_nonneg hc (sq_nonneg (s-1))]

universe u
variable {α : Type u} [Lattice α] {a b : α} {S : Finset α}
    {r : α → ℕ} {w : α → ℝ} {W : ℕ}

theorem span_two (hr : StrictMono r) (hs : ∀ x ∈ S, x ∈ Set.Icc a b)
    (hd : r b - r a = 2) (hw : ∀ x, 0 ≤ w x)
    (hn : 1 ≤ W) (hl : (level S r (r a+1)).card ≤ W) :
    ScoreLE S w (1-1/(W:ℝ)) := by
  let A := level S r (r a+1)
  have ha : A ⊆ S := fun _ hx => (mem_level.mp hx).1
  have endpoints (x : α) (hx : x ∈ S) (hn : x ∉ A) : x = a ∨ x = b := by
    by_cases hxa : x = a
    · exact Or.inl hxa
    by_cases hxb : x = b
    · exact Or.inr hxb
    have h1 := hr (lt_of_le_of_ne (hs _ hx).1 (Ne.symm hxa))
    have h2 := hr (lt_of_le_of_ne (hs _ hx).2 hxb)
    exact (hn (mem_level.mpr ⟨hx,by omega⟩)).elim
  obtain ⟨t,ht,he,hm⟩ := peak_selection w A
  let K := S \ (A \ t)
  have hk : K ⊆ S := Finset.sdiff_subset
  have hc : LinearSet K := by
    intro x y hx hy
    have hxs := hk hx
    have hys := hk hy
    by_cases hxa : x ∈ A
    · by_cases hya : y ∈ A
      · have hxt : x ∈ t := Classical.byContradiction fun h =>
          (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mpr ⟨hxa,h⟩)
        have hyt : y ∈ t := Classical.byContradiction fun h =>
          (Finset.mem_sdiff.mp hy).2 (Finset.mem_sdiff.mpr ⟨hya,h⟩)
        exact Or.inl (he hxt hyt).le
      rcases endpoints _ hys hya with rfl|rfl
      · exact Or.inr (hs _ hxs).1
      · exact Or.inl (hs _ hxs).2
    rcases endpoints _ hxs hxa with rfl|rfl
    · exact Or.inl (hs _ hys).1
    · exact Or.inr (hs _ hys).2
  have hout : S \ K = A \ t := by
    ext x
    constructor
    · intro hx
      obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp hx
      exact Classical.byContradiction fun h => h2 (Finset.mem_sdiff.mpr ⟨h1,h⟩)
    · intro hx
      exact Finset.mem_sdiff.mpr ⟨ha (Finset.mem_sdiff.mp hx).1,
        fun h => (Finset.mem_sdiff.mp h).2 hx⟩
  have hmass : ∑ x ∈ S \ K, w x = (∑ x ∈ A, w x) - peak w A := by
    rw [hout, ← hm, eq_sub_iff_add_eq]
    exact Finset.sum_sdiff ht
  have hmle : peak w A ≤ ∑ x ∈ A, w x :=
    hm.symm.trans_le (Finset.sum_le_sum_of_subset_of_nonneg ht (fun x _ _ => hw x))
  have hnt : (1 : ℝ) ≤ W := by exact_mod_cast hn
  have hsum : ∑ x ∈ A, w x ≤ (W:ℝ)*peak w A := by
    refine le_trans (Finset.sum_le_sum fun x hx => le_peak (w := w) hx) ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) (peak_positive hw _)
  have hX : (∑ x ∈ A, w x^2) ≤ (∑ x ∈ A, w x) * peak w A := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun x hx => ?_
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (le_peak hx) (hw x)
  have hp := cross_subset ha hw
  unfold A at hp
  rw [crossMass_level (RectRank.of_sup hr)] at hp
  refine ⟨K,hk,hc,?_⟩
  rw [hmass]
  exact score_two_scalar hnt hmle hsum hX hp

end SharpChain.Profile
