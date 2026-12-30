module
public import CommutingLifts.Cubic
public import CommutingLifts.WittJordan

/-!
# Vanishing of the critical trace on commuting standard Jordan lifts
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace WittCoordinates

open Matrix Tensor Multiplier
variable {K I : Type*} [CommRing K] [CharP K 2] [Fintype I] [LinearOrder I]

/-- A matrix of degree one is a commutator with a diagonal matrix.
This works over a nonreduced ring as well. -/
theorem degree_trace {C V : Type*} [CommRing C] [Fintype V] [DecidableEq V]
    {T U : Matrix V V C} (d : V → ℕ)
    (hd : ∀ i j, T i j ≠ 0 → d i + 1 = d j) (hc : Commute T U) :
    trace (T * U) = 0 := by
  let D := diagonal fun i => (d i : C)
  have he : T * D - D * T = T := by
    ext i j
    rw [Matrix.sub_apply,mul_diagonal,diagonal_mul]
    by_cases h : T i j = 0
    · simp [h]
    · rw [← hd i j h,Nat.cast_add,Nat.cast_one]
      ring
  conv_lhs => rw [← he]
  rw [Matrix.sub_mul,trace_sub,trace_mul_cycle T D U,trace_mul_comm (U*T) D,
    mul_assoc D T U,hc.eq,sub_self]

variable {n : ℕ} {s : ℕ → Bool}

omit [CharP K 2] in
lemma jordan_trace {H : Matrix (Fin n) (Fin n) (WTwo 2 K)}
    (h : Commute (jordan K n s) H) :
    trace (jordan K n s * H) = 0 := by
  apply degree_trace Fin.val _ h
  intro i j hn
  by_contra he
  simp [jordan,he] at hn

lemma exterior_trace {Y : Matrix (Fin n) (Fin n) K}
    (h : Commute (first (jordan K n s)) Y) :
    e (first (jordan K n s) * Y) = 0 := by
  have hm : Commute (L (first (jordan K n s))) (L Y) := by
    change L _ * L _ = L _ * L _
    rw [← L_mul,← L_mul,h.eq]
  change trace (L (first (jordan K n s) * Y)) = 0
  rw [L_mul]
  apply degree_trace (fun p => p.val.1.val) _ hm
  intro a b hn
  have ha : a.val.1.val < a.val.2.val := Sign.mem_lt.mp a.property
  have hb : b.val.1.val < b.val.2.val := Sign.mem_lt.mp b.property
  simp only [L,mix,of_apply,jordan_entry] at hn
  split_ifs at hn <;> first | omega | simp at hn

omit [CharP K 2] in
private lemma first_commute {A B : Matrix I I (WTwo 2 K)}
    (h : Commute A B) : Commute (first A) (first B) := by
  change first A * first B = first B * first A
  rw [← map_mul,← map_mul,h.eq]

/-- Only the constant lift must be Jordan. There is no bound on its
block sizes. -/
theorem jordan_direction {H : Matrix (Fin n) (Fin n) (WTwo 2 K)}
    (h : Commute (jordan K n s) H) :
    dir H (first (jordan K n s)) = 0 := by
  have hc := first_commute h
  have hz : dir (jordan K n s) (first H) = 0 :=
    jordan_chosen _ _ (by rw [bracket,hc.eq,matrix_twice])
  have ht := exchange (jordan K n s) H
  rw [jordan_trace h,second_zero,hz,zero_add,exterior_trace hc,add_zero] at ht
  exact ht.symm

/-- The last quadratic coefficient vanishes for a commuting leading
lift. This applies for instance when J and M are the ideals generated
by z^h and z, truncated just after degree 2h. -/
theorem xi_jordan {J M : Ideal K} (h : J * (J*M) = ⊥) (hj : J ≤ M)
    {G : (Matrix (Fin n) (Fin n) (WTwo 2 K))ˣ}
    {H D : Matrix (Fin n) (Fin n) (WTwo 2 K)}
    (hg : G.val = 1+(H+D)) (hh : Within J (first H)) (hs : Within (J*J) (snd H))
    (hd : Within (J*M) (first D)) (hu : snd D = 0)
    {X : Matrix (Fin n) (Fin n) K} (hx : Within M X) (hc : Commute (jordan K n s) H) :
    xi G (first (jordan K n s)+X) =
      trace ((first (jordan K n s)+X) ^ 2 * first (H+D)) := by
  rw [xi_critical h hj hg hh hs hd hu hx (first_commute hc),jordan_direction hc,add_zero,sq]

end WittCoordinates

end
end CommutingLifts
