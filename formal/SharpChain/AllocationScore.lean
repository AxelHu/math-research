import SharpChain.AllocationMax

/-! Compare a support to a numerical allocation both before and after
charging each extra point. These two comparisons are additive at cuts. -/

noncomputable section
namespace SharpChain.Profile

open scoped Classical
open SharpChain.Separation

variable {k q n i j d : ℕ} {W : ℕ → ℕ}

theorem long_comparison (H : Settings k q) (hd : 4 ≤ d) :
    Path.sharp d - (singleCount d:ℝ)/9600 ≤
      Path.sharp d - (singleCount d:ℝ)/k - pointCost q * baseCost k d := by
  have hb : (↑(d%2):ℝ) ≤ (singleCount d:ℝ) := by
    exact_mod_cast (show d%2 ≤ singleCount d by unfold singleCount; omega)
  have hu := mul_le_mul_of_nonneg_left H.bound (Nat.cast_nonneg (α := ℝ) (singleCount d))
  have hv := mul_le_mul_of_nonneg_right hb (cost_nonneg q)
  rw [baseCost, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat,
    ← mul_one_div (singleCount d:ℝ) (k:ℝ)]
  linarith only [hu,hv]

theorem base_inside (hd : 2 ≤ d) (hw : ∀ l, i < l → l < i+d → k ≤ W l) :
    Allocation W k i (i+d) (baseCost k d)
      (Path.sharp d - (singleCount d:ℝ)/k) :=
  (base_allocation (W := fun l => max k (W l)) (fun _ => le_max_left _ _) i d hd).map
    (fun _ hl hl' => max_le (hw _ hl hl') le_rfl)

variable {α : Type*} [Lattice α] {A B S : Finset α} {w : α → ℝ}

/-- An allocation with enough score to cover the cost of any excess points. -/
def CoversScore (S : Finset α) (w : α → ℝ) (W : ℕ → ℕ) (k q i j : ℕ) : Prop :=
  ∃ c s, Allocation W k i j c s ∧ ScoreLE S w s ∧
    ScoreLE S w (s + pointCost q * ((S.card:ℝ)-c))

theorem CoversScore.append {l : ℕ} (ha : CoversScore A w W k q i j)
    (hb : CoversScore B w W k q j l) (hd : Disjoint A B)
    (ho : ∀ x ∈ A, ∀ y ∈ B, x ≤ y) : CoversScore (A ∪ B) w W k q i l := by
  obtain ⟨c,s,hc,hs,hs'⟩ := ha
  obtain ⟨m,t,hm,ht,ht'⟩ := hb
  refine ⟨c+m,s+t,hc.append hm,score_split hd ho hs ht,?_⟩
  refine score_mono (score_split hd ho hs' ht') ?_
  rw [Finset.card_union_of_disjoint hd,Nat.cast_add,Nat.cast_add]
  exact le_of_eq (by ring)

theorem CoversScore.bound (h : CoversScore S w W k q 0 d)
    (H : Settings k q) (hn : baseCost q d ≤ n) (hs : S.card ≤ n)
    {D : ℝ} (hm : IsGreatest (feasible W k d n) D) : ScoreLE S w D := by
  obtain ⟨c,s,hc,ha,hb⟩ := h
  rcases le_total c n with he|he
  · exact score_mono ha (hm.2 ⟨c,he,hc⟩)
  obtain ⟨t,ht,ht'⟩ := hc.trim H (by simpa using hn) he
  have hle : s + pointCost q * ((S.card:ℝ)-c) ≤ t :=
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (sub_le_sub_right (Nat.cast_le.mpr hs) _) (cost_nonneg q))).trans ht'
  exact score_mono hb (hle.trans (hm.2 ⟨n,le_rfl,ht⟩))

theorem cover_long (H : Settings k q) (hd : 4 ≤ d)
    (hw : ∀ l, i < l → l < i+d → k ≤ W l)
    (hs : ScoreLE S w (Path.sharp d - (singleCount d:ℝ)/9600)) :
    CoversScore S w W k q i (i+d) := by
  have he := long_comparison H hd
  refine ⟨_,_,base_inside (by omega : 2 ≤ d) hw,score_mono hs ?_,score_mono hs ?_⟩
  · exact he.trans (sub_le_self _ (mul_nonneg (cost_nonneg q) (Nat.cast_nonneg _)))
  linarith only [he,mul_nonneg (cost_nonneg q) (Nat.cast_nonneg (α := ℝ) S.card)]

end SharpChain.Profile
