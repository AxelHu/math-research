import WeightedSpectrum.FourCeiling

/-! A collision at every positive pair of levels in the four-letter
example. Insert the high and low letters in opposite orders, keeping
the other symbols equal to the neutral digit zero. -/

noncomputable section
namespace WeightedSpectrum.Four.System
open Finset Letter
variable (S : System) (p : Law)

theorem neutral_centered (k : ℕ) :
    S.act (List.replicate k (bit 0)) 0 = 0 := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ,ih]

theorem centered_pair {n : ℕ} (hn : 0 < n) :
    ∃ r : ℝ, 0 < r ∧ (S.factor high * r,0) ∈ S.products n ∧
      (S.factor low * r,0) ∈ S.products n := by
  let w := List.replicate (n-1) (bit 0)
  have hw : S.act w 0 = 0 := S.neutral_centered (n-1)
  have hlen (e : Letter) : e :: w ∈ level n := by
    rw [level_iff,List.length_cons,List.length_replicate]
    omega
  refine ⟨weight S.factor w,weight_pos S.factor_pos w,?_,?_⟩
  · exact mem_image.mpr ⟨_,hlen high,by simp [output,hw]⟩
  · exact mem_image.mpr ⟨_,hlen low,by simp [output,hw]⟩

theorem strict_product (hd : S.factor high ≠ S.factor low) (s : ℝ)
    {x : ℝ} (hx : 0 < x) {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    S.testSum p (n+m) s x < S.testSum p n s x * S.testSum p m s x := by
  obtain ⟨r,hr,hH,hL⟩ := S.centered_pair hn
  obtain ⟨t,_,hH',hL'⟩ := S.centered_pair hm
  refine S.testSum_strict p s hx
    (z:=((S.factor high*r,0),(S.factor low*t,0)))
    (w:=((S.factor low*r,0),(S.factor high*t,0)))
    (mem_product.mpr ⟨hH,hL'⟩) (mem_product.mpr ⟨hL,hH'⟩) ?_ ?_
  · intro he
    have h : S.factor high * r = S.factor low * r :=
      congrArg (fun v : Label × Label => v.1.1) he
    exact hd (mul_right_cancel₀ hr.ne' h)
  · simp only [combine, mul_zero, add_zero]
    congr 1
    ring

theorem strict_multiples (hd : S.factor high ≠ S.factor low)
    {n k : ℕ} (hn : 0 < n) (hk : 1 < k) (hs : S.strong p n < 1) :
    S.strong p (n*k) < S.strong p n := by
  obtain ⟨x,hx,he⟩ := S.positive_tight_test p hn hs
  have hx' : x ∈ Set.Icc (0:ℝ) 1 := ⟨hx.1.le,hx.2⟩
  have hpos : 0 < k := by omega
  refine (S.strict_test p (mul_pos hn hpos)).mpr ⟨_,hx',?_⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  rw [Nat.mul_succ]
  refine (S.strict_product p hd _ hx.1 (mul_pos hn (show 0 < j by omega)) hn).trans_le ?_
  rw [he,mul_one]
  have hiter (u : ℕ) (hu : 0 < u) : S.testSum p (n*u) (S.strong p n) x ≤ 1 := by
    induction u, hu using Nat.le_induction with
    | base => simpa using he.le
    | succ u _ ih =>
      rw [Nat.mul_succ]
      exact (S.testSum_product p _ hx' (n*u) n).trans
        (by rw [he,mul_one]; exact ih)
  exact hiter j (by omega)

end WeightedSpectrum.Four.System
