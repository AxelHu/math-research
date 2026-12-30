module

public import PriceDescent.Classes
public import PriceDescent.TwoColor
public import PriceWitt.Difference

/-! Identify the polarized two-color polynomial with its closed
collection of slot assignments. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Polar.Full

open PhasePrices.Witt PhasePrices.Witt.Path Finset
open scoped Classical

variable {K : Type*} [Field K] {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
variable {p : ℕ} [hp : Fact p.Prime] {w : I → ℕ}

/-- List both colors of every slot in a single array. -/
def flatten (x : J → (I → K) × (I → K)) (j : Bool × J) : I → K :=
  if j.1 then (x j.2).2 else (x j.2).1

def paint (i : I) (u : I → J) (t : I) : Bool × J := (decide (t = i),u t)

omit [Fintype I] [Fintype J] in
theorem paint_injective :
    Function.Injective (fun v : I × (I → J) => paint v.1 v.2) := by
  rintro ⟨i,u⟩ ⟨j,v⟩ h
  have e := congrArg (fun f => (f i).1) h
  simp [paint] at e
  exact Prod.ext e (funext fun t => congrArg (fun f => (f t).2) h)

omit hp in
theorem paint_mem {i : I} {u : I → J} (hi : w i = 0) (hu : Function.Surjective u) :
    paint i u ∈ assignments p w J := by
  simp only [assignments,mem_filter,mem_univ,true_and]
  refine ⟨hu,?_⟩
  simp [paint,hi]

theorem paint_of_mem {v : I → Bool × J} (hv : v ∈ assignments p w J) :
    ∃ i, w i = 0 ∧ ∃ u : I → J, Function.Surjective u ∧ paint i u = v := by
  obtain ⟨honto,hval⟩ := (mem_filter.mp hv).2
  let d := fun t => if (v t).1 then p ^ w t else 0
  have hd : ∑ t, d t = 1 := hval
  obtain ⟨i,hi,hne⟩ := exists_ne_zero_of_sum_ne_zero (hd.symm ▸ one_ne_zero :
    ∑ t, d t ≠ 0)
  rw [← sum_erase_add _ _ hi] at hd
  have hz : ∑ t ∈ univ.erase i, d t = 0 := by omega
  have he : d i = 1 := by omega
  unfold d at he
  split at he
  · rename_i hi'
    refine ⟨i,(Nat.pow_eq_one.mp he).resolve_left hp.out.one_lt.ne',
      fun t => (v t).2,honto,?_⟩
    funext t
    refine Prod.ext ?_ rfl
    by_cases ht : t = i
    · subst t
      simp [paint,hi']
    have h0 := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hz t
      (mem_erase.mpr ⟨ht,mem_univ _⟩)
    have hn : (v t).1 ≠ true := by
      intro h
      unfold d at h0
      rw [ite_eq_left h] at h0
      exact (pow_pos hp.out.pos _).ne' h0
    simp [paint,ht,Bool.eq_false_of_not_eq_true hn]
  · exact (zero_ne_one he).elim

def letter (p : ℕ) (w : I → ℕ) (i t : I) (x : (I → K) × (I → K)) : K :=
  if t = i then x.2 t else x.1 t ^ (p ^ w t)

omit hp [Fintype J] in
theorem color_eq (x : (I → K) × (I → K)) :
    colorValue p w x = ∑ i ∈ univ.filter (fun i => w i = 0), ∏ t, letter p w i t x := by
  unfold colorValue
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_prod_erase univ _ (mem_univ i)]
  simp only [letter,ite_true]
  congr 1
  exact prod_congr rfl fun _ h => (ite_eq_right (mem_erase.mp h).1).symm

omit hp [Fintype J] in
theorem paint_term (x : J → (I → K) × (I → K)) (i : I) (hi : w i = 0) (u : I → J) :
    (∏ t, letter p w i t (x (u t))) = term p w (paint i u) (flatten x) := by
  refine prod_congr rfl fun t _ => ?_
  by_cases ht : t = i <;> simp [letter,flatten,paint,ht,hi]

theorem sum_paints (x : J → (I → K) × (I → K)) :
    (∑ i ∈ univ.filter (fun i => w i = 0),
      ∑ u : I → J with Function.Surjective u, ∏ t, letter p w i t (x (u t))) =
      ∑ v ∈ assignments p w J, term p w v (flatten x) := by
  let s := univ.filter fun i => w i = 0
  let r := univ.filter (fun u : I → J => Function.Surjective u)
  have he := sum_product s r (fun z => ∏ t, letter p w z.1 t (x (z.2 t)))
  rw [← he]
  refine sum_bij (fun z _ => paint z.1 z.2) ?_ ?_ ?_ ?_
  · intro z hz
    obtain ⟨hi,hu⟩ := mem_product.mp hz
    exact paint_mem (mem_filter.mp hi).2 (mem_filter.mp hu).2
  · exact fun _ _ _ _ h => paint_injective h
  · intro v hv
    obtain ⟨i,hi,u,hu,h⟩ := paint_of_mem hv
    exact ⟨(i,u),mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,hi⟩,
      mem_filter.mpr ⟨mem_univ _,hu⟩⟩,h⟩
  intro z hz
  exact paint_term x _ (mem_filter.mp (mem_product.mp hz).1).2 _

variable [CharP K p]

def letterHom (p : ℕ) [Fact p.Prime] [CharP K p] (w : I → ℕ) (i t : I) :
    (I → K) × (I → K) →+ K :=
  AddMonoidHom.mk' (letter p w i t) (by
    intro x y
    by_cases ht : t = i
    · simp [letter,ht]
    simp only [letter,ite_eq_right ht,Prod.fst_add,Pi.add_apply]
    exact map_add (iterateFrobenius K p (w t)) _ _)

omit [Fintype I] [Fintype J] in
theorem letterHom_apply (w : I → ℕ) (i t : I) (z : (I → K) × (I → K)) :
    letterHom p w i t z = letter p w i t z := rfl

theorem diff_one (w : I → ℕ) (i : I) (x : J → (I → K) × (I → K)) :
    eval (fun z => ∏ t, letter p w i t z) (∏ j, step ℤ (x j)) =
      ∑ u : I → J with Function.Surjective u, ∏ t, letter p w i t (x (u t)) := by
  have he := difference_product (letterHom p w i) x
  simp only [letterHom_apply] at he
  rw [he]
  exact sum_congr (by ext; simp) fun _ _ => rfl

omit hp [CharP K p] [Fintype J] in
theorem color_eval (w : I → ℕ) :
    eval (colorValue (K := K) p w) =
      ∑ i ∈ univ.filter (fun i => w i = 0), eval (fun z => ∏ t, letter p w i t z) := by
  apply eval_ext
  intro z
  rw [LinearMap.sum_apply,color_eq]
  simp only [eval_pt]

theorem color_difference (w : I → ℕ) (x : J → (I → K) × (I → K)) :
    eval (colorValue p w) (∏ j, step ℤ (x j)) =
      ∑ v ∈ assignments p w J, term p w v (flatten x) := by
  rw [color_eval,LinearMap.sum_apply,← sum_paints]
  exact sum_congr rfl fun i _ => diff_one w i x

end PhasePrices.Polar.Full
