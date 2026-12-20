import ThreeIndicators.Terms

/-! The integer stored in a digit and the corresponding real monomial. -/

namespace ThreeIndicators
open Finset

def index (s : ℕ) (p : Pair) := p.1 + s*p.2

def monomial (s : ℕ) (u v : ℝ) (i : ℕ) := u^(i % s) * v^(i / s)

variable {s d i : ℕ}

theorem index_lt {p : Pair} (hs : p.1+p.2 < s) : index s p < s*s := by
  have h := Nat.mul_le_mul_left s (show p.2+1 ≤ s by omega)
  rw [Nat.mul_succ] at h
  unfold index
  omega

theorem monomial_index (u v : ℝ) {p : Pair} (hs : p.1+p.2 < s) :
    monomial s u v (index s p) = u^p.1 * v^p.2 := by
  have hp : p.1 < s := by omega
  unfold index monomial
  rw [Nat.add_mul_div_left _ _ (by omega),Nat.add_mul_mod_self_left,
    Nat.div_eq_of_lt hp,Nat.mod_eq_of_lt hp,zero_add]

def occurrences (s : ℕ) (t : List Pair) (i : ℕ) :=
  (t.filter (fun p => index s p == i)).length

theorem total_by_index {R : Type*} [CommSemiring R] (t : List Pair) (u v : R) (z : ℕ → R)
    (ht : ∀ p ∈ t, p.1+p.2 < s)
    (hz : ∀ p : Pair, p.1+p.2 < s → z (index s p) = u^p.1*v^p.2) :
    total u v t = ∑ i ∈ range (s*s), (occurrences s t i : R) * z i := by
  induction t with
  | nil => simp [total,occurrences]
  | cons p t ih =>
    have hp := ht p (List.mem_cons_self ..)
    have hh := ih (fun a ha => ht a (List.mem_cons_of_mem _ ha))
    have ho (i : ℕ) : (occurrences s (p::t) i : R) * z i =
        (if index s p = i then z i else 0) + (occurrences s t i : R)*z i := by
      by_cases h : index s p = i
      · simp [occurrences,h,add_mul,add_comm]
      · simp [occurrences,h]
    simp only [ho,sum_add_distrib,← hh,sum_ite_eq,mem_range,index_lt hp,
      if_true,hz p hp]
    simp [total]

namespace Terms

def coefficient (s : ℕ) (x : Terms d) := occurrences s x.items

theorem digits (w : ℕ) (x : Terms d) (hd : d < s) :
    atPoint (radix w) (radix w ^ s) x =
      pack w (s*s) (coefficient s x) := by
  refine total_by_index x.items _ _ (fun i => radix w ^ i)
    (fun p hp => (x.bound p hp).trans_lt hd) ?_
  intro p _
  simp [index,pow_add,pow_mul]

theorem value (u v : ℝ) (x : Terms d) (hd : d < s) :
    atPoint u v x = ∑ i ∈ range (s*s), (coefficient s x i : ℝ) * monomial s u v i :=
  total_by_index x.items _ _ _ (fun p hp => (x.bound p hp).trans_lt hd)
    (fun _ => monomial_index u v)

theorem count_bound (x : Terms d) (s i : ℕ) :
    coefficient s x i ≤ atPoint (1:ℕ) 1 x := by
  simpa [atPoint,total,coefficient,occurrences] using
    List.length_filter_le (fun p => index s p == i) x.items

end Terms

end ThreeIndicators
