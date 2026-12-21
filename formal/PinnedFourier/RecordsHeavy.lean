import PinnedFourier.RecordsProjection

/-! Removing quadruples of heavy projection tags from the original finite
population. The last lemma isolates the greedy selection of a span. -/

open Finset
noncomputable section
namespace PinnedFourier.Records.Tree
variable {α V β : Type*} (T : Tree α V β) [DecidableEq α] [DecidableEq β]

def heavyFour (q : Quad V) (k : ℕ) (a : α) (H : ℝ) : Finset α :=
  (T.leaves k a).filter fun x =>
    H < T.score q.first k a x ∧ H < T.score q.second k a x ∧
    H < T.score q.third k a x ∧ H < T.score q.fourth k a x

def bad (Q : Finset (Quad V)) (k : ℕ) (a : α) (H : ℝ) : Finset α :=
  Q.biUnion fun q => T.heavyFour q k a H

def good (Q : Finset (Quad V)) (k : ℕ) (a : α) (H : ℝ) : Finset α :=
  T.leaves k a \ T.bad Q k a H

theorem heavyFour_bound (ht : T.Separated) {q : Quad V} {k : ℕ} {a : α} {K H : ℝ}
    (hk : 0 ≤ K) (hh : 0 ≤ H) (hinv : T.Thin q K k a) :
    ((T.heavyFour q k a H).card : ℝ) * H^4 ≤ K^k := by
  calc
    _ = ∑ _x ∈ T.heavyFour q k a H, H^4 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ x ∈ T.heavyFour q k a H, T.fourScore q k a x := by
      refine sum_le_sum fun x hx => ?_
      obtain ⟨h₁,h₂,h₃,h₄⟩ := (mem_filter.mp hx).2
      unfold fourScore
      rw [show H^4 = H * H * H * H by ring]
      have hi := hh.trans h₁.le
      have hj := hh.trans h₂.le
      have hl := hh.trans h₃.le
      gcongr
    _ ≤ ∑ x ∈ T.leaves k a, T.fourScore q k a x :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ hx _ => (T.fourScore_pos ht q hx).le
    _ ≤ K^k := T.fourScore_sum ht hk hinv

theorem bad_subset (Q : Finset (Quad V)) (k : ℕ) (a : α) (H : ℝ) :
    T.bad Q k a H ⊆ T.leaves k a := by
  intro x hx
  obtain ⟨q,_,hq⟩ := mem_biUnion.mp hx
  exact (mem_filter.mp hq).1

theorem bad_bound (ht : T.Separated) {Q : Finset (Quad V)} {k : ℕ} {a : α} {K H : ℝ}
    (hk : 0 ≤ K) (hh : 0 ≤ H) (hinv : ∀ q ∈ Q, T.Thin q K k a) :
    ((T.bad Q k a H).card : ℝ) * H^4 ≤ (Q.card : ℝ) * K^k := by
  have hu : ((T.bad Q k a H).card : ℝ) ≤ ∑ q ∈ Q, ((T.heavyFour q k a H).card : ℝ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast (card_biUnion_le (s := Q) (t := fun q => T.heavyFour q k a H))
  apply (mul_le_mul_of_nonneg_right hu (pow_nonneg hh 4)).trans
  rw [sum_mul,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun q hq => T.heavyFour_bound ht hk hh (hinv q hq)

theorem good_count (ht : T.Separated) {Q : Finset (Quad V)} {k : ℕ} {a : α}
    {K H ε : ℝ} (hk : 0 ≤ K) (hh : 0 < H) (hinv : ∀ q ∈ Q, T.Thin q K k a)
    (hscale : (Q.card : ℝ) * K^k ≤ ε * T.count k a * H^4) :
    (1-ε) * T.count k a ≤ ((T.good Q k a H).card : ℝ) := by
  have hbad := le_of_mul_le_mul_right
    ((T.bad_bound ht hk hh.le hinv).trans hscale) (pow_pos hh 4)
  have htotal : ((T.good Q k a H).card : ℝ) + ((T.bad Q k a H).card : ℝ) = T.count k a := by
    unfold good count
    exact_mod_cast card_sdiff_add_card_eq_card (T.bad_subset Q k a H)
  linarith

theorem light_fourth {Q : Finset (Quad V)} {k : ℕ} {a x : α} {H : ℝ}
    (hx : x ∈ T.good Q k a H) {i j l v : V} (hq : (⟨i,j,l,v⟩ : Quad V) ∈ Q)
    (hi : H < T.score i k a x) (hj : H < T.score j k a x) (hl : H < T.score l k a x) :
    T.score v k a x ≤ H := by
  by_contra! hv
  obtain ⟨hxa,hxb⟩ := mem_sdiff.mp hx
  exact hxb (mem_biUnion.mpr ⟨_,hq,mem_filter.mpr ⟨hxa,hi,hj,hl,hv⟩⟩)

variable [DecidableEq V]

/-- If any four successive eligible choices form a tested tuple, at most
three heavy choices suffice to make every further eligible tag light.
In the geometric application eligibility is distance from the current span. -/
theorem three_tags {Q : Finset (Quad V)} {k : ℕ} {a x : α} {H : ℝ}
    (hx : x ∈ T.good Q k a H) (D : Finset V) (eligible : Finset V → V → Prop)
    (hquad : ∀ i ∈ D, eligible ∅ i → ∀ j ∈ D, eligible {i} j →
      ∀ l ∈ D, eligible {j,i} l → ∀ v ∈ D, eligible {l,j,i} v →
      (⟨i,j,l,v⟩ : Quad V) ∈ Q) :
    ∃ S ⊆ D, S.card ≤ 3 ∧ (∀ v ∈ S, H < T.score v k a x) ∧
      ∀ v ∈ D, eligible S v → T.score v k a x ≤ H := by
  by_cases h₁ : ∀ v ∈ D, eligible ∅ v → T.score v k a x ≤ H
  · exact ⟨∅,empty_subset _,by simp,by simp,h₁⟩
  push Not at h₁
  obtain ⟨i,hi,ei,wi⟩ := h₁
  by_cases h₂ : ∀ v ∈ D, eligible {i} v → T.score v k a x ≤ H
  · exact ⟨{i},singleton_subset_iff.mpr hi,by simp,by simpa,h₂⟩
  push Not at h₂
  obtain ⟨j,hj,ej,wj⟩ := h₂
  by_cases h₃ : ∀ v ∈ D, eligible {j,i} v → T.score v k a x ≤ H
  · refine ⟨{j,i},insert_subset hj (singleton_subset_iff.mpr hi),?_,?_,h₃⟩
    · exact (card_insert_le _ _).trans (by simp)
    · simp [wi,wj]
  push Not at h₃
  obtain ⟨l,hl,el,wl⟩ := h₃
  refine ⟨{l,j,i},insert_subset hl (insert_subset hj (singleton_subset_iff.mpr hi)),?_,?_,?_⟩
  · exact (card_insert_le _ _).trans (Nat.add_le_add_right
      ((card_insert_le _ _).trans (by simp)) 1)
  · simp [wi,wj,wl]
  · exact fun v hv ev => T.light_fourth hx (hquad i hi ei j hj ej l hl el v hv ev) wi wj wl

end PinnedFourier.Records.Tree
