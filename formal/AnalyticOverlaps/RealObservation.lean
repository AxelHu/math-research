import AnalyticOverlaps.RealSplit

/-! A single finite observation can pay for all the labels, with no
dependence on the smallest distance between their coordinates. -/

noncomputable section
namespace AnalyticOverlaps.Test
open Finset

variable {X Y : Type*} [Fintype Y] {w : X → Y → ℝ}
    {A : Finset X} {v : X → ℝ} {β δ : ℝ}

/-- For each positive scale up to the diameter, test each individual
candidate against alternatives in the corresponding annulus. -/
def Annular (w : X → Y → ℝ) (A : Finset X) (v : X → ℝ) (β δ : ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → (∃ i ∈ A, ∃ j ∈ A, r = v j - v i) →
    ∃ E : X → Finset Y,
      (∀ x ∈ A, β * mass (w x) ≤ ∑ y ∈ E x, w x y) ∧
      ∀ x ∈ A, ∀ z ∈ A, r/(A.card : ℝ) ≤ |v x - v z| → |v x - v z| ≤ r →
        ∑ y ∈ E x, w z y ≤ δ * mass (w z)

lemma shell_detects (hw : ∀ x y, 0 ≤ w x y) (hp : ∀ x ∈ A, 0 < mass (w x))
    (hδ : 0 ≤ δ) (hs : (A.card : ℝ) * δ ≤ β/2)
    (hr : ∀ x ∈ A, (A.card : ℝ) * δ * mass (table w A) ≤ mass (w x))
    (ht : Annular w A v β δ)
    {r : ℝ} (hr0 : 0 < r) (hex : ∃ i ∈ A, ∃ j ∈ A, r = v j - v i)
    {P Q : Finset X} (hP : P ⊆ A) (hQ : Q ⊆ A) (hne : P.Nonempty)
    (hm : mass (table w P) ≤ mass (table w Q)) (hgap : Shell v r A.card P Q) :
    Detects β (table w P) (table w Q) := by
  obtain ⟨E, hit, miss⟩ := ht r hr0 hex
  have hc : (P.card : ℝ) * δ ≤ (A.card : ℝ) * δ :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hP)) hδ
  apply detects_of_individual hw E _ hm (fun x hx => hit x (hP hx))
    (fun x hx z hz => miss x (hP hx) z (hQ hz)
      (hgap x hx z hz).1 (hgap x hx z hz).2) (hc.trans hs)
  · obtain ⟨x, hx⟩ := hne
    have hq : mass (table w Q) ≤ mass (table w A) := by
      rw [table_mass, table_mass]
      exact sum_le_sum_of_subset_of_nonneg hQ (fun i hi _ => (hp i hi).le)
    have hl : 0 ≤ mass (table w Q) := sum_nonneg (fun y _ => table_nonneg w hw Q y)
    refine (mul_le_mul hc hq hl (by positivity)).trans ((hr x (hP hx)).trans ?_)
    rw [table_mass]
    exact single_le_sum (fun i hi => (hp i (hP hi)).le) hx
  · rw [table_mass]
    exact sum_pos (fun i hi => hp i (hP hi)) hne

variable [DecidableEq X]

theorem resolvable_of_annular (hw : ∀ x y, 0 ≤ w x y) (hp : ∀ x ∈ A, 0 < mass (w x))
    (hδ : 0 ≤ δ) (hs : (A.card : ℝ) * δ ≤ β/2)
    (hr : ∀ x ∈ A, (A.card : ℝ) * δ * mass (table w A) ≤ mass (w x))
    (hv : Set.InjOn v (A : Set X)) (ht : Annular w A v β δ)
    (S : Finset X) (hS : S ⊆ A) : Resolvable w β S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hd : 1 < S.card
    · obtain ⟨a, ha, b, hb, hne⟩ := one_lt_card.mp hd
      have hex : ∃ i ∈ S, ∃ j ∈ S, v i < v j := by
        rcases lt_or_gt_of_ne (hv.ne (hS ha) (hS hb) hne) with hlt | hgt
        · exact ⟨a, ha, b, hb, hlt⟩
        · exact ⟨b, hb, a, ha, hgt⟩
      obtain ⟨i, hi, j, hj, hij⟩ := hex
      obtain ⟨r, hr', ⟨l, hl, u, hu, hu'⟩, P, Q, hP, hQ, hPS, hQS, hd', he, gap⟩ :=
        shell_exists v S (Nat.cast_le.mpr (card_le_card hS)) hi hj hij
      have hPA := hPS.1.trans hS
      have hQA := hQS.1.trans hS
      have hL := ih P hPS hPA
      have hR := ih Q hQS hQA
      have hpos := lt_of_lt_of_le (sub_pos.mpr hij) hr'
      have hh : ∃ a ∈ A, ∃ b ∈ A, r = v b - v a := ⟨l, hS hl, u, hS hu, hu'⟩
      rw [← he]
      rcases le_total (mass (table w P)) (mass (table w Q)) with h | h
      · exact .join hd' (shell_detects hw hp hδ hs hr ht hpos hh hPA hQA hP h gap) hL hR
      · rw [union_comm]
        exact .join hd'.symm (shell_detects hw hp hδ hs hr ht hpos hh hQA hPA hQ h gap.symm) hR hL
    · rcases S.eq_empty_or_nonempty with he | hn
      · rw [he]
        exact .empty
      · have hc : S.card = 1 := by have := hn.card_pos; omega
        obtain ⟨x, hx⟩ := card_eq_one.mp hc
        rw [hx]
        exact .single _

omit [DecidableEq X] in
/-- Finite, unnormalized information bound from individual annular tests.
Only the prior probabilities restrict the allowable false positive rate. -/
theorem information_of_annular (hw : ∀ x y, 0 ≤ w x y) (hp : ∀ x ∈ A, 0 < mass (w x))
    (hβ : 0 < β) (hβ1 : β ≤ 1) (hδ : 0 ≤ δ) (hs : (A.card : ℝ) * δ ≤ β/2)
    (hr : ∀ x ∈ A, (A.card : ℝ) * δ * mass (table w A) ≤ mass (w x))
    (hv : Set.InjOn v (A : Set X)) (ht : Annular w A v β δ) :
    β ^ 3 * labelEntropy w A ≤ 193 * information w A := by
  classical
  exact entropy_le_information w hw hβ hβ1 (resolvable_of_annular hw hp hδ hs hr hv ht A (by rfl))

end AnalyticOverlaps.Test
