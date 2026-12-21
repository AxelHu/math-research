import CircleLists.Bessel
import CircleLists.UnitBands

/-! Short-list estimate for one frequency colour. -/
noncomputable section
open scoped ComplexConjugate
namespace CircleLists

variable {I X Y : Type*}

def phaseKernel (P : I → X × Y → ℂ) (p : X × Y → ℕ → ℝ) (i j : I)
    (k : ℕ) (z : X × Y) : ℂ := (p z (k+1) : ℂ) * (P i z * conj (P j z))

def screens (p : X × Y → ℕ → ℝ) (m : I → ℕ) (b n : ℕ) (z : X × Y) :=
  treeGram (tagAt m b) (p z) n

/-- The raw line tests are nested and equal one on the retained kernel.
Index zero is reserved for the constant diagonal value. -/
structure Cutoffs (V : X × Y → ℂ) (p : X × Y → ℕ → ℝ) (n : ℕ) : Prop where
  start : ∀ z, p z 0 = 1
  terminal : ∀ z, 0 ≤ p z n
  nested : ∀ z k, k < n → p z (k+1) ≤ p z k
  full : ∀ z, V z ≠ 0 → ∀ k ≤ n, p z k = 1

variable [Fintype X] [Fintype Y]

/-- The analytic input is only called at real gaps in the designated band. -/
def LocalTests (w : X → ℝ) (v : Y → ℝ) (P : I → X × Y → ℂ)
    (p : X × Y → ℕ → ℝ) (r : I → ℝ) (b n L H : ℕ) (u : ℝ) : Prop :=
  ∀ i j, i ≠ j → (L : ℝ) - 1 ≤ |r i - r j| → |r i - r j| ≤ H →
    ∀ k < n, (b : ℝ)^k ≤ |r i - r j| → |r i - r j| ≤ (b : ℝ)^(k+1) →
      LineBound w v (phaseKernel P p i j k) u

theorem one_pair
    {w : X → ℝ} {v : Y → ℝ} {P : I → X × Y → ℂ}
    {p : X × Y → ℕ → ℝ} {r : I → ℝ} {m : I → ℕ}
    {b n L H : ℕ} {u : ℝ}
    (hb : 0 < b) (hH : 0 < H)
    (hc : ∀ i, m i < b^n) (hr : ∀ i, UnitCell (m i) (r i))
    (ht : LocalTests w v P p r b n L H u)
    (i j : I) (hne : i ≠ j) (hd : m i ≠ m j)
    (hwid : m i / H = m j / H) (hres : m i % L = m j % L)
    (hcol : ∀ k < n, tagAt m b k i % 3 = tagAt m b k j % 3) :
    LineBound w v (difference P (screens p m b n) i j) u := by
  obtain ⟨k, hk, hdiff, he⟩ := highest hc hd
  have h1 := gap_of_residue (hr i) (hr j) hd hres
  have h2 := block_span hH (hr i) (hr j) hwid
  have h3 := digit_gap (pow_pos hb k) (hr i) (hr j) hdiff (hcol k hk)
  have h4 := block_span (pow_pos hb (k+1)) (hr i) (hr j) he
  rw [Nat.cast_pow] at h3 h4
  have hform : difference P (screens p m b n) i j = phaseKernel P p i j k := by
    funext z
    simp only [difference, screens, phaseKernel, block_entry m b n k hk _ i j hdiff he]
  rw [hform]
  exact ht i j hne h1 h2 k hk h3 h4

variable [Fintype I]

/-- One colour in one block, with separation by one residue class. -/
theorem tree_bound
    {w : X → ℝ} {v : Y → ℝ} {P : I → X × Y → ℂ} {V : X × Y → ℂ}
    {p : X × Y → ℕ → ℝ} {r : I → ℝ} {m : I → ℕ}
    {b n L H : ℕ} {a u : ℝ}
    (hb : 0 < b) (hH : 0 < H)
    (hc : ∀ i, m i < b^n) (hr : ∀ i, UnitCell (m i) (r i))
    (hinj : Function.Injective m)
    (hwid : ∀ i j, m i / H = m j / H) (hres : ∀ i j, m i % L = m j % L)
    (hcol : ∀ i j k, k < n → tagAt m b k i % 3 = tagAt m b k j % 3)
    (hw : ∀ x, 0 ≤ w x) (hm : ∑ x, w x ≤ 1)
    (hv : ∀ y, 0 ≤ v y) (hn : ∑ y, v y ≤ 1)
    (hP : ∀ i z, ‖P i z‖ = 1) (hV : ∀ z, ‖V z‖ ≤ 1)
    (hcut : Cutoffs V p n)
    (ha : 0 < a) (hu : 0 ≤ u) (hu' : 8 * u ≤ a ^ 2)
    (ht : LocalTests w v P p r b n L H u)
    (f : I → X → ℂ) (g : I → Y → ℂ)
    (hf : ∀ i, energy w (f i) ≤ 1) (hg : ∀ i, energy v (g i) ≤ 1)
    (h : ∀ i, a ≤ ∑ z, product w v z * (test P f g i z * V z).re) :
    (Fintype.card I : ℝ) * a ^ 2 ≤ 8 := by
  rcases isEmpty_or_nonempty I with he|hne
  · simp
  apply weighted_bessel (K := screens p m b n) hw hm hv hn hP hV _ _ _ ha hu hu' _ f g hf hg h
  · exact fun z hz => treeGram_all _ _ n (hcut.full z hz)
  · intro z i
    rw [screens, treeGram_diag, hcut.start]
  · exact fun z => treeGram_nonneg _ _ _ (hcut.terminal z) (hcut.nested z)
  · exact fun i j hij => one_pair hb hH hc hr ht i j hij (hinj.ne hij)
      (hwid i j) (hres i j) (hcol i j)
end CircleLists
