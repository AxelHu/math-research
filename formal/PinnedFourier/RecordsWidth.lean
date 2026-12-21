import PinnedFourier.RecordsLattice

/-! The analytic chart need only bound the spread of the projected
centres at each subdivision, in units of the next side length. -/

open Finset
noncomputable section
namespace PinnedFourier.Records

def widthBound (L : ℝ) : ℝ := (⌈L⌉₊ : ℝ) + 1

theorem widthBound_nonneg (L : ℝ) : 0 ≤ widthBound L := by
  unfold widthBound
  positivity

theorem widthBound_le {L : ℝ} (hl : 0 ≤ L) : widthBound L ≤ L + 2 := by
  unfold widthBound
  linarith [Nat.ceil_lt_add_one hl]

theorem floor_gap {x y L : ℝ} (h : x - y ≤ L) (e : ℝ) :
    ⌊x+e⌋ - ⌊y+e⌋ ≤ (⌈L⌉₊ : ℤ) := by
  have hh : ((⌊x+e⌋ - ⌊y+e⌋ : ℤ) : ℝ) < (⌈L⌉₊ : ℝ) + 1 := by
    push_cast
    linarith [Int.floor_le (x+e),Int.lt_floor_add_one (y+e),Nat.le_ceil L]
  have : ⌊x+e⌋ - ⌊y+e⌋ < (⌈L⌉₊ : ℤ) + 1 := by exact_mod_cast hh
  omega

theorem int_spread {s : Finset ℤ} {L : ℝ}
    (h : ∀ i ∈ s, ∀ j ∈ s, i - j ≤ (⌈L⌉₊ : ℤ)) :
    (s.card : ℝ) ≤ widthBound L := by
  rcases s.eq_empty_or_nonempty with hz|hn
  · rw [hz,card_empty,Nat.cast_zero]
    exact widthBound_nonneg L
  let j := s.min' hn
  have hsub : s ⊆ Icc j (j + (⌈L⌉₊ : ℤ)) := by
    intro i hi
    have hh := h i hi j (min'_mem s hn)
    exact mem_Icc.mpr ⟨min'_le _ _ hi,by omega⟩
  apply (Nat.cast_le.mpr (card_le_card hsub)).trans
  rw [Int.card_Icc,show (j + (⌈L⌉₊ : ℤ) + 1 - j).toNat = ⌈L⌉₊ + 1 by omega]
  simp [widthBound]

namespace Grid
variable {α V : Type*} {T : Tree α V ℤ} {vec : V → Four → ℝ} (G : Grid T vec)
    [DecidableEq α]

def centre (v : V) (a b : α) : ℝ :=
  dotProduct (vec v) (latticePoint (G.pos a b))

def Spread (v : V) (L : ℝ) (S : Finset α) : ℕ → α → Prop
  | 0, _ => True
  | k+1, a => (∀ b ∈ T.live S k a, ∀ c ∈ T.live S k a,
      |G.centre v a b - G.centre v a c| ≤ L) ∧
      ∀ b ∈ T.kids a, Spread v L S k b

theorem narrow {v : V} {L : ℝ} {S : Finset α} {k : ℕ} {a : α}
    (h : G.Spread v L S k a) : T.Narrow v (widthBound L) S k a := by
  induction k generalizing a with
  | zero => trivial
  | succ k ih =>
    obtain ⟨hb,hkids⟩ := h
    refine ⟨int_spread ?_,fun b hh => ih (hkids b hh)⟩
    intro i hi j hj
    obtain ⟨b,h₁,rfl⟩ := mem_image.mp hi
    obtain ⟨c,h₂,rfl⟩ := mem_image.mp hj
    rw [G.project a b (mem_filter.mp h₁).1 v, G.project a c (mem_filter.mp h₂).1 v]
    exact floor_gap (le_trans (le_abs_self _) (hb b h₁ c h₂)) _

end Grid
end PinnedFourier.Records
