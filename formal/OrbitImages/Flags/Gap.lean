import OrbitImages.Flags.Subspaces

/-! For integer target and observed ranks, any strict failure is
separated from equality by the reciprocal of the ambient rank. -/

open OrbitImages.ConnectedRank

namespace OrbitFlags

theorem rank_gap {a b k p x y n : ℕ} (hn : 0 < n) (ha : a ≤ k) (hb : k ≤ b)
    (hbn : b ≤ n) (h : (p:ℝ) < interp k a b x y) :
    (p : ℝ) + 1 / n ≤ interp k a b x y := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  by_cases e : a = b
  · subst b
    simp only [interp,fraction,if_true,sub_zero,one_mul,zero_mul,add_zero] at h ⊢
    have hp : p < x := by exact_mod_cast h
    have he : (p:ℝ) + 1 ≤ x := by exact_mod_cast Nat.succ_le_of_lt hp
    have hm : (1:ℝ) ≤ n := by exact_mod_cast hn
    linarith [(div_le_one hn').2 hm]
  have hab := lt_of_le_of_ne (ha.trans hb) e
  have hr : (a:ℝ) < b := by exact_mod_cast hab
  have hr' : 0 < ((b-a:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hab
  let q := ((k:ℝ)-a) / ((b:ℝ)-a)
  have hq : q * ((b:ℝ)-a) = (k:ℝ)-a := div_mul_cancel₀ _ (sub_pos.mpr hr).ne'
  have he : ((b-a:ℕ):ℝ) * interp k a b x y = (((b-k)*x + (k-a)*y : ℕ):ℝ) := by
    simp only [interp,fraction,if_neg hr.ne,Nat.cast_add,Nat.cast_mul,
      Nat.cast_sub ha,Nat.cast_sub hb,Nat.cast_sub hab.le]
    change ((b:ℝ)-a) * ((1-q)*x+q*y) = _
    linarith [congrArg (fun t => t*(x:ℝ)) hq,congrArg (fun t => t*(y:ℝ)) hq]
  have hz := mul_lt_mul_of_pos_left h hr'
  rw [he] at hz
  have hi : (b-a)*p < (b-k)*x+(k-a)*y := by exact_mod_cast hz
  have hs : ((b-a:ℕ):ℝ)*p + 1 ≤ (((b-k)*x + (k-a)*y : ℕ):ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt hi
  rw [← he] at hs
  have hle : ((b-a:ℕ):ℝ) ≤ n := by exact_mod_cast (show b-a ≤ n by omega)
  apply (mul_le_mul_iff_right₀ hr').1
  rw [mul_add, ← mul_div_assoc, mul_one]
  linarith [(div_le_one hn').2 hle]

variable {L : Type*} [Lattice L] [BoundedOrder L] {ι : Type*} {r : Rank L}

theorem failure (s : Sym r ι) (v : L) (h0 : r.val ⊥ = 0)
    (hn : 0 < r.val ⊤) {k p : ℕ} (hk : k ≤ r.val ⊤) (h : ¬ Test s v k p) :
    ∃ a b, Bracket s v k a b ∧
      (p : ℝ) + 1 / r.val ⊤ ≤ pair r a b k v := by
  have hk' : (k : ℝ) ≤ r.dim ⊤ := Nat.cast_le.mpr hk
  obtain ⟨a,b,hab,_⟩ := opt_bracket s v h0 (Nat.cast_nonneg k) hk'
  have he := lt_of_not_ge (mt (hab.criterion h0).2 h)
  have ha : r.val a ≤ k := Nat.cast_le (α := ℝ) |>.mp hab.low
  have hb : k ≤ r.val b := Nat.cast_le (α := ℝ) |>.mp hab.high
  exact ⟨a,b,hab,rank_gap hn ha hb (r.strict.monotone le_top) he⟩

end OrbitFlags
