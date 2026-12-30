module
public import PriceChain.Main

@[expose] public section

/-!
# Evaluating the gap invariant

At height k+1 every characteristic vector of J has previous
diagonal zero. For J(1+N), test the defining identity on a vector
equal to one on an initial interval. Its sum with its shift is a
single basis vector. This forces previous diagonal one, without
writing down either characteristic vector.
-/

namespace PhasePrices.Chain

noncomputable section
open Finset Module Submodule

variable {K : Type*} [Field K] [CharP K 2] {n k : ℕ}

lemma diag_sum {E I : Type*} [AddCommGroup E] [Module K E] {B : Form K E}
    (hs : B.IsSymm) (s : Finset I) (v : I → E) :
    B (∑ i ∈ s, v i) (∑ i ∈ s, v i) = ∑ i ∈ s, B (v i) (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi,diag_add hs,ih]

lemma diag_base (k : ℕ) (x : Vec K n) :
    base K n k x x = ∑ i, if i.val + i.val + 1 = n+k then x i ^ 2 else 0 := by
  have h := diag_sum (base_symm (K := K) (n := n) k) univ (fun i => Pi.single i (x i))
  rw [univ_sum_single] at h
  simpa only [base_entry, sq] using h

theorem delta_base {x : Vec K n} (hk : k+2 ≤ n) (hx : Represents (base K n (k+1)) x) :
    base K n k x x = 0 := by
  rw [diag_base]
  apply sum_eq_zero
  intro i _
  split
  · rename_i h
    let j : Fin n := ⟨i.val+1,by omega⟩
    have hj : j.val = i.val+1 := rfl
    have h1 := hx (Pi.single j 1)
    rw [base_test (k+1) i j (by omega), base_entry, ite_eq_right (by omega)] at h1
    exact h1
  rfl

lemma diag_twist (x : Vec K n) (hk : k+2 ≤ n) :
    twist K n k x x = x ⟨(n+k)/2,by omega⟩ ^ 2 := by
  let r : Fin n := ⟨(n+k)/2,by omega⟩
  have hr : r.val = (n+k)/2 := rfl
  change base K n k x x + base K n (k+1) x x = x r ^ 2
  rw [diag_base,diag_base, ← sum_add_distrib, sum_eq_single_of_mem r (mem_univ _)]
  · split <;> split <;> first | omega | simp
  intro i _ hi
  have hne : i.val ≠ r.val := fun h => hi (Fin.ext h)
  rw [ite_eq_right (by omega),ite_eq_right (by omega),add_zero]

lemma prefix_shift (d : Fin n) :
    let v : Vec K n := fun i => if i ≤ d then 1 else 0
    v + shift K n v = Pi.single d 1 := by
  intro v
  funext i
  rw [Pi.add_apply,Pi.single_apply]
  change v i + (if h : i.val + 1 < n then v ⟨_,h⟩ else 0) = _
  unfold v
  by_cases hi : i < d
  · rw [ite_eq_left hi.le, dite_eq_left (by omega),ite_eq_left (by change i.val+1 ≤ d.val; omega),
      CharTwo.add_self_eq_zero,ite_eq_right hi.ne]
  by_cases hid : i = d
  · subst i
    rw [ite_eq_left le_rfl,ite_eq_left rfl]
    split
    · rw [ite_eq_right (by change ¬d.val+1 ≤ d.val; omega), add_zero]
    exact add_zero _
  rw [ite_eq_right (by omega),ite_eq_right hid]
  split
  · rw [ite_eq_right (by change ¬i.val+1 ≤ d.val; omega), add_zero]
  exact add_zero _

theorem delta_twist {x : Vec K n} (hk : k+2 ≤ n)
    (hx : Represents (twist K n (k+1)) x) : twist K n k x x = 1 := by
  let r : Fin n := ⟨(n+k)/2,by omega⟩
  let d : Fin n := ⟨n+k-(n+k)/2,by omega⟩
  have hr : r.val = (n+k)/2 := rfl
  have hd : d.val = n+k-(n+k)/2 := rfl
  let v : Vec K n := fun i => if i ≤ d then 1 else 0
  have hv : v + shift K n v = Pi.single d 1 := prefix_shift d
  have he := hx v
  rw [twist_eq,twist_eq,hv,base_test (k+1) r d (by omega),base_test (k+1) r d (by omega)] at he
  rw [diag_twist x hk]
  exact he.trans (ite_eq_left (by omega))

variable {E : Type*} [AddCommGroup E] [Module K E] [FiniteDimensional K E] [Finite K]

theorem every_length (U : Series K E) (hs : ∀ i, (U i).IsSymm)
    (h : Equivalent (join (base K n) U) (join (twist K n) U))
    (hk : k+2 ≤ n) : Witness U k := by
  obtain ⟨x,hx⟩ := exists_rep (base_symm (K := K) (n := n) (k+1))
  exact force_witness (hs _) (hs _) h hx fun _ hz => by
    rw [delta_base hk hx,delta_twist hk hz]
    exact one_ne_zero

end
end PhasePrices.Chain
