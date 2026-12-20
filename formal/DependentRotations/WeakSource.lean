import DependentRotations.WeakPush

/-!
# Comparing a concatenated word law to its quasi-Bernoulli source

All inequalities use multiplication rather than division. Thus these
comparison statements also allow zero cylinder probabilities.
-/

noncomputable section
namespace DependentRotations.Mixing

variable {α U V : Type*} [Fintype α] [Fintype U] [Fintype V]
  {p : List α → ℝ} {q : U → ℝ} {r : V → ℝ} {F : U → List α} {G : V → List α}
  {m n : ℕ} {C D K : ℝ}

/-- The only assumptions on the source needed for comparison. -/
structure WordSource (p : List α → ℝ) (C : ℝ) : Prop where
  one_le : 1 ≤ C
  weights : ∀ n, Weights (marginal p n)
  lower : ∀ u v, p u * p v ≤ C * p (u ++ v)
  upper : ∀ u v, p (u ++ v) ≤ C * (p u * p v)

/-- A finite draw spelling words of length n, with both comparison bounds. -/
structure ComparableDraw (p : List α → ℝ) (K : ℝ) (n : ℕ)
    (q : U → ℝ) (F : U → List α) : Prop where
  one_le : 1 ≤ K
  weights : Weights q
  length : ∀ u, (F u).length = n
  less : ∀ w, w.length = n → wordMass q F w ≤ K * p w
  more : ∀ w, w.length = n → p w ≤ K * wordMass q F w

theorem WordSource.nonneg (h : WordSource p C) (w : List α) : 0 ≤ p w := by
  simpa only [marginal, List.ofFn_get] using (h.weights w.length).nonneg w.get

theorem WordSource.exact_draw (h : WordSource p C) (n : ℕ) :
    ComparableDraw p 1 n (marginal p n) List.ofFn := by
  refine ⟨le_rfl, h.weights n, fun _ => List.length_ofFn, ?_, ?_⟩
  · intro w hw
    rw [wordMass_marginal p w hw, one_mul]
  · intro w hw
    rw [wordMass_marginal p w hw, one_mul]

theorem ComparableDraw.append (h : WordSource p C) (ha : ComparableDraw p K m q F)
    (hb : ComparableDraw p D n r G) :
    ComparableDraw p (K * D * C) (m+n) (pairWeight q r) (fun a => F a.1 ++ G a.2) := by
  have hc : 0 ≤ C := le_trans zero_le_one h.one_le
  have hk : 0 ≤ K := le_trans zero_le_one ha.one_le
  have hd : 0 ≤ D := le_trans zero_le_one hb.one_le
  refine ⟨one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le ha.one_le hb.one_le) h.one_le,
    ha.weights.pair hb.weights, ?_, ?_, ?_⟩
  · intro a
    rw [List.length_append, ha.length, hb.length]
  · intro w hw
    let x := w.take m
    let y := w.drop m
    have hx : x.length = m := by simp [x, hw]
    have hy : y.length = n := by simp [y, hw]
    have hxy : x ++ y = w := List.take_append_drop m w
    rw [← hxy, wordMass_append _ _ _ _ _ _ (fun u => (ha.length u).trans hx.symm)]
    calc
      _ ≤ K * p x * (D * p y) := mul_le_mul (ha.less x hx) (hb.less y hy)
        (wordMass_nonneg hb.weights.nonneg _ _) (mul_nonneg hk (h.nonneg x))
      _ = K * D * (p x * p y) := by ring
      _ ≤ K * D * (C * p (x ++ y)) :=
        mul_le_mul_of_nonneg_left (h.lower x y) (mul_nonneg hk hd)
      _ = _ := by ring
  · intro w hw
    let x := w.take m
    let y := w.drop m
    have hx : x.length = m := by simp [x, hw]
    have hy : y.length = n := by simp [y, hw]
    have hxy : x ++ y = w := List.take_append_drop m w
    rw [← hxy, wordMass_append _ _ _ _ _ _ (fun u => (ha.length u).trans hx.symm)]
    refine (h.upper x y).trans ?_
    refine (mul_le_mul_of_nonneg_left (mul_le_mul (ha.more x hx) (hb.more y hy)
      (h.nonneg y) (mul_nonneg hk (wordMass_nonneg ha.weights.nonneg _ _))) hc).trans_eq ?_
    ring

end DependentRotations.Mixing
