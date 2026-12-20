import SparseReturns.Window
import SparseReturns.Translations

/-!
# A finite witness at a single point

Each witness can choose its step, order and list of distinct residues.
The labels which pay for it are always taken in the same double square.
-/

open Real TwoStrips FibreEntropy

namespace SparseReturns
noncomputable section

variable {M h i j m L : ℕ} {x y z R P : ℝ}

theorem scale_bound (u : Square (2*M)) :
    (scale u : ℝ) ≤ (6:ℝ)^(2*M) := by
  have h : scale u ≤ (6:ℕ)^(2*M) := by
    change 2^u.1.val * 3^u.2.val ≤ (2*3:ℕ)^(2*M)
    rw [mul_pow]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) u.1.isLt.le)
      (Nat.pow_le_pow_right (by decide) u.2.isLt.le)
  exact_mod_cast h

def stride (i j : ℕ) : ℝ := (2:ℝ)^i * 3^j

def indexAt (hi : h*i < M) (hj : h*j < M) (s : Fin (h+1))
    (u : Square M) := shift u (step hi hj s)

theorem scale_indexAt (hi : h*i < M) (hj : h*j < M) (s : Fin (h+1)) (u : Square M) :
    (scale (indexAt hi hj s u) : ℝ) = scale u * (stride i j)^s.val := by
  rw [indexAt, scale_shift, scale_step]
  unfold stride
  push_cast
  rfl

theorem decode_at (hi : h*i < M) (hj : h*j < M) (hm : 0 < m) (hL : 0 < L)
    (hy : IntegralReal (m*((stride i j-1)^h*y)))
    (ht : m * ((2:ℝ)^h * (2*(6^(2*M)*|x-y|)+1/L)) < 1)
    {u u' : Square M}
    (he : ∀ s, letters (2*M) L x (indexAt hi hj s u)
           = letters (2*M) L x (indexAt hi hj s u')) :
    value ((stride i j-1)^h*y) u = value ((stride i j-1)^h*y) u' := by
  have hs : ∀ a : Square M, ∀ s : Fin (h+1),
      |scale a*(stride i j)^s.val*x - scale a*(stride i j)^s.val*y|
      ≤ 6^(2*M)*|x-y| := by
    intro a s
    rw [← scale_indexAt hi hj s a, ← mul_sub, abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_right (scale_bound _) (abs_nonneg _)
  apply decode_diff hm hL (scale_division hy (scale u)) (scale_division hy (scale u'))
    (hs u) (hs u') _ ht
  intro s
  simpa only [letters, scale_indexAt] using he s

theorem pack_translates {V J A : Type*} (hm : m.Coprime 6) (hz : IntegralReal (m*z))
    {v : V → Square M} (hv : Function.Injective (fun r => value z (v r)))
    {c : Square M → J → A}
    (hd : ∀ u u', c u = c u' → value z u = value z u') :
    Function.Injective (fun r : Square M × V => (shift r.1 (v r.2), c r.1)) := by
  rintro ⟨u,r⟩ ⟨u',r'⟩ hr
  obtain ⟨hp,he⟩ := Prod.mk.inj hr
  have h₁ := translate_value (v r) (hd u u' he)
  have h₂ : r = r' := by
    apply hv
    apply cancel_value hz hm (u := u')
    exact h₁.symm.trans (congrArg (value z) hp)
  subst r'
  exact Prod.ext (shift_injective _ hp) rfl

theorem projected_rich {V : Type*} [Fintype V] [Nonempty V]
    (hi : h*i < M) (hj : h*j < M) (hm : 0 < m) (hc : m.Coprime 6) (hL : 0 < L)
    (hy : IntegralReal (m*((stride i j-1)^h*y)))
    (ht : m * ((2:ℝ)^h * (2*(6^(2*M)*|x-y|)+1/L)) < 1)
    {v : V → Square M}
    (hv : Function.Injective (fun r => value ((stride i j-1)^h*y) (v r)))
    (hR : 0 < R) (hcard : 4*R ≤ Fintype.card V)
    (hP : ((h:ℝ)+1)*P ≤ (M:ℝ)^2*log R) :
    Rich (letters (2*M) L x) P := by
  apply rich_of_packed (e := indexAt hi hj) (p := fun u r => shift u (v r))
    (fun s => shift_injective (step hi hj s)) _ hR
  · simp only [Square, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
    nlinarith [mul_le_mul_of_nonneg_left hcard (sq_nonneg (M:ℝ))]
  · simpa only [Square, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one, sq] using hP
  · exact pack_translates hc hy hv (fun _ _ he => decode_at hi hj hm hL hy ht (congrFun he))

end
end SparseReturns
