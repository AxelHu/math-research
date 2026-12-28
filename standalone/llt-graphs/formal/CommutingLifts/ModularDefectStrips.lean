module
public import CommutingLifts.ModularDefectReading

/-!
# Reflecting adjacent rows while retaining every prescribed descent
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ModularDefect

open Finset Module
open scoped Classical

open Equiv Cumulants Cumulants.Alternant

namespace Tableau

variable {n m : ℕ} {lam : Fin m → ℕ}
    {w u : Fin n → Fin m} {σ : Perm (Fin m)}
    {c : Fin n} {a b : Fin m} {S : Finset (Fin n × Fin n)}


def Forced (S : Finset (Fin n × Fin n)) (w : Fin n → Fin m) : Prop :=
  ∀ e ∈ S, e.1.val+1 = e.2.val ∧ w e.2 < w e.1

/-- An adjacent pair of the two rows, inside a required decreasing strip
after the fault. Both of its letters must stay in place. -/
def Pair (w : Fin n → Fin m) (c : Fin n) (a b : Fin m) (e : Fin n × Fin n) : Prop :=
  c < e.1 ∧ w e.1 = b ∧ w e.2 = a

def Locked (S : Finset (Fin n × Fin n)) (w : Fin n → Fin m)
    (c : Fin n) (a b : Fin m) (i : Fin n) : Prop :=
  ∃ e ∈ S, Pair w c a b e ∧ (i = e.1 ∨ i = e.2)

def reflect (S : Finset (Fin n × Fin n)) (w : Fin n → Fin m)
    (c : Fin n) (a b : Fin m) (i : Fin n) : Fin m :=
  if i ≤ c ∨ Locked S w c a b i then w i else swap a b (w i)

theorem stay {i : Fin n} (h : i ≤ c ∨ Locked S w c a b i) :
    reflect S w c a b i = w i := ite_eq_left h

theorem pair_endpoints {e : Fin n × Fin n} (he : e ∈ S) (p : Pair w c a b e) :
    reflect S w c a b e.1 = b ∧ reflect S w c a b e.2 = a := by
  have hl : Locked S w c a b e.1 := ⟨e,he,p,Or.inl rfl⟩
  have hr : Locked S w c a b e.2 := ⟨e,he,p,Or.inr rfl⟩
  rw [stay (Or.inr hl),stay (Or.inr hr)]
  exact p.2

theorem confined (S : Finset (Fin n × Fin n)) (w : Fin n → Fin m)
    (c i : Fin n) (a b : Fin m) :
    reflect S w c a b i = w i ∨
    reflect S w c a b i = a ∧ w i = b ∨
    reflect S w c a b i = b ∧ w i = a := by
  unfold reflect
  split
  · exact Or.inl rfl
  rw [swap_apply_def]
  split_ifs <;> grind

theorem pair_invariant (hs : Forced S w) (h : Fault lam w c a b)
    {e : Fin n × Fin n} (he : e ∈ S) :
    Pair (reflect S w c a b) c a b e ↔ Pair w c a b e := by
  have := h.next
  have := (hs e he).2
  constructor
  · rintro ⟨hec,hi,hj⟩
    have := confined S w c e.1 a b
    have := confined S w c e.2 a b
    exact ⟨hec,by omega,by omega⟩
  · exact fun p => ⟨p.1,pair_endpoints he p⟩

theorem reflected_forced (hs : Forced S w) (h : Fault lam w c a b) :
    Forced S (reflect S w c a b) := by
  intro e he
  obtain ⟨adj,des⟩ := hs e he
  refine ⟨adj,?_⟩
  have := h.next
  by_cases inside : e.2 ≤ c
  · rw [stay (Or.inl inside),stay (Or.inl (show e.1 ≤ c by omega))]
    exact des
  by_cases edge : e.1 = c
  · rw [edge,stay (Or.inl le_rfl),h.letter]
    rw [edge,h.letter] at des
    have := confined S w c e.2 a b
    omega
  by_cases p : Pair w c a b e
  · obtain ⟨hi,hj⟩ := pair_endpoints he p
    rw [hi,hj]
    omega
  unfold Pair at p
  have := confined S w c e.1 a b
  have := confined S w c e.2 a b
  omega

theorem reflect_twice (hs : Forced S w) (h : Fault lam w c a b) :
    reflect S (reflect S w c a b) c a b = w := by
  funext i
  have lock : Locked S (reflect S w c a b) c a b i ↔ Locked S w c a b i := by
    exact exists_congr fun _ => and_congr_right fun he =>
      and_congr_left' (pair_invariant hs h he)
  rw [reflect,lock,reflect]
  split <;> simp

end Tableau

end ModularDefect

end
end CommutingLifts
