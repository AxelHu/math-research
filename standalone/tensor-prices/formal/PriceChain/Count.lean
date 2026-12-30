module
public import PriceChain.Defect

@[expose] public section

/-!
# Counting independent chain positions without a Jordan basis

Each vector in an auxiliary domain has a trajectory in the original
space. Pairing positions i and j gives the (i+j)-th pairing on the
domain. This permits dimension estimates in the original space even
when trajectories are nonunique and the original form is singular.
-/

namespace PhasePrices.Chain

noncomputable section
open Finset Module Submodule

variable {K E X : Type*} [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup X] [Module K X]

/-- A triangular pairing argument with a two-part key. The support
pivot has smallest position and, subject to that, greatest height. -/
lemma triangular {I : Type*} [Fintype I] (C : Form K X) (v w : I → X)
    (p h : I → ℕ) (inj : ∀ i j, p i = p j → h i = h j → i = j)
    (diag : ∀ i, C (v i) (w i) ≠ 0)
    (step : ∀ i j, p i < p j ∨ (p i = p j ∧ h j < h i) → C (v j) (w i) = 0) :
    LinearIndependent K v := by
  classical
  refine Fintype.linearIndependent_iff.mpr ?_
  intro g he i
  by_contra hi
  let S := univ.filter (fun j => g j ≠ 0)
  obtain ⟨a,ha,hm⟩ := exists_min_image S p ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨b,hb,hb'⟩ := exists_max_image (S.filter fun j => p j = p a) h
    ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩
  have ht := congrArg (fun x => C x (w b)) he
  rw [LinearMap.BilinForm.sum_left, map_zero, LinearMap.zero_apply,
    sum_eq_single_of_mem b (mem_univ _), LinearMap.BilinForm.smul_left] at ht
  · exact mul_ne_zero (mem_filter.mp (mem_filter.mp hb).1).2 (diag _) ht
  intro j _ hj
  rw [LinearMap.BilinForm.smul_left]
  by_cases hn : g j = 0
  · rw [hn,zero_mul]
  have hjS : j ∈ S := mem_filter.mpr ⟨mem_univ _,hn⟩
  have hp := (mem_filter.mp hb).2
  have hp' := hm j hjS
  suffices p b < p j ∨ p b = p j ∧ h j < h b by rw [step b j this,mul_zero]
  rcases hp'.lt_or_eq with hlt | heq
  · exact Or.inl (hp ▸ hlt)
  have hl := hb' j (mem_filter.mpr ⟨hjS,heq.symm⟩)
  exact Or.inr ⟨hp.trans heq, lt_of_le_of_ne hl
    (fun h => hj (inj _ _ (hp.trans heq).symm h))⟩

structure Record (B : Series K E) (C : Form K X) where
  pos : ℕ → E → X
  pairing : ∀ i j x y, C (pos i x) (pos j y) = B (i+j) x y
  shift : ∀ y, ∃ z, ∀ i, pos (i+1) y = pos i z

namespace Record

variable {B : Series K E} {C : Form K X} (R : Record B C)

include R in
lemma propagate {k m : ℕ} {x : E} (hx : ∀ y, B k x y = 0) (h : k ≤ m) :
    ∀ y, B m x y = 0 := by
  induction m, h using Nat.le_induction with
  | base => exact hx
  | succ m _ ih =>
    intro y
    obtain ⟨z,hz⟩ := R.shift y
    rw [← R.pairing m 1, hz 0, R.pairing, Nat.add_zero, ih]

abbrev Slots (n : ℕ) := Σ i : Fin n, Fin (i.val+1)

lemma slots_card (n : ℕ) : Fintype.card (Slots (n-1)) = n * (n-1) / 2 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [← sum_range_id]
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.succ_sub_one, Fin.sum_univ_eq_sum_range (fun i => i+1),
      sum_range_succ']
    simp

include R in
theorem independent {n : ℕ} (hs : ∀ j, (B j).IsSymm) (x : Fin n → E)
    (hz : ∀ k : Fin n, ∀ y, B (k.val+1) (x k) y = 0)
    (hd : ∀ k : Fin n, B k.val (x k) (x k) ≠ 0) :
    LinearIndependent K (fun i : Slots n => R.pos i.2.val (x i.1)) := by
  apply triangular C _ (fun i => R.pos (i.1.val-i.2.val) (x i.1))
    (fun i => i.2.val) (fun i => i.1.val)
  · rintro ⟨a,u⟩ ⟨b,v⟩ hu ha
    have he : a = b := Fin.ext ha
    subst b
    exact congrArg (Sigma.mk a) (Fin.ext hu)
  · intro i
    rw [R.pairing, Nat.add_sub_of_le (Nat.le_of_lt_succ i.2.isLt)]
    exact hd _
  intro i j h
  rw [R.pairing]
  rcases h with h | h
  · rw [(hs _).eq]
    exact R.propagate (hz i.1) (by omega) _
  exact R.propagate (hz j.1) (by omega) _

include R in
theorem total [FiniteDimensional K X] {n : ℕ} (hs : ∀ j, (B j).IsSymm)
    (hw : ∀ k, k+2 ≤ n → Witness B k) : n * (n-1) / 2 ≤ finrank K X := by
  choose x hx using fun k : Fin (n-1) => hw k.val (by omega)
  rw [← slots_card]
  exact (R.independent hs x (fun k => (hx k).1) (fun k => (hx k).2)).fintype_card_le_finrank

include R in
theorem one [FiniteDimensional K X] {k : ℕ} {x y : E}
    (hn : B k x y ≠ 0) (hz : ∀ i > k, B i x y = 0) : k+1 ≤ finrank K X := by
  have h : LinearIndependent K (fun i : Fin (k+1) => R.pos i.val x) := by
    apply triangular C _ (fun i => R.pos (k-i.val) y) (fun i => i.val) (fun _ => 0)
    · exact fun _ _ hi _ => Fin.ext hi
    · intro i
      rw [R.pairing, Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)]
      exact hn
    intro i j hij
    rw [R.pairing]
    exact hz _ (by omega)
  simpa using h.fintype_card_le_finrank

include R in
theorem nonzero [FiniteDimensional K X] {j n : ℕ} (hn : B j ≠ 0)
    (hz : ∀ k, n ≤ k → B k = 0) : j+1 ≤ finrank K X := by
  classical
  obtain ⟨x,y,hxy⟩ : ∃ x y, B j x y ≠ 0 := by
    by_contra! h
    exact hn (LinearMap.ext fun u => LinearMap.ext fun v => h u v)
  have hj : j < n := lt_of_not_ge (fun h => hn (hz _ h))
  let S := (range n).filter fun k => B k x y ≠ 0
  have hjS : j ∈ S := mem_filter.mpr ⟨mem_range.mpr hj,hxy⟩
  obtain ⟨k,hk,hm⟩ := exists_max_image S id ⟨j,hjS⟩
  refine (Nat.add_le_add_right (hm j hjS) 1).trans (R.one (mem_filter.mp hk).2 ?_)
  intro i hi
  by_cases hil : i < n
  · exact by_contra fun h => hi.not_ge (hm i (mem_filter.mpr ⟨mem_range.mpr hil,h⟩))
  rw [hz _ (le_of_not_gt hil)]
  rfl

end Record

end
end PhasePrices.Chain
