import FiniteHeightDeficit.Envelope

/-! A geometric progression of a*b crossings fits in two height sets. -/

noncomputable section
namespace FiniteHeightDeficit
open TwoIndicators

variable {p q r s z : ℝ} {a b n : ℕ}

def nodes (z r : ℝ) (j : ℕ) : ℝ := z * r^j

def levelA (s g : ℝ) (b i : ℕ) := s * g^(i*b)
def levelB (g : ℝ) (j : ℕ) := (g^j)⁻¹

theorem product_cover (r s : ℝ) (hn : n < a*b) :
    ∃ i < a, ∃ j < b, s*r^n = levelA s r b i / levelB r j := by
  have hb : 0 < b := Nat.pos_of_ne_zero fun he => by simp [he] at hn
  have hi := (Nat.div_lt_iff_lt_mul hb).mpr hn
  refine ⟨n/b,hi,n%b,Nat.mod_lt n hb,?_⟩
  rw [levelA,levelB,div_inv_eq_mul,mul_assoc,← pow_add,Nat.div_add_mod' n b]

theorem nodes_pos (hz : 0 < z) (hr : 1 < r) (j : ℕ) : 0 < nodes z r j :=
  mul_pos hz (pow_pos (zero_lt_one.trans hr) j)

theorem nodes_strict (hz : 0 < z) (hr : 1 < r) : StrictMono (nodes z r) :=
  strictMono_nat_of_lt_succ fun j => by
    unfold nodes
    rw [pow_succ,← mul_assoc]
    exact lt_mul_of_one_lt_right (nodes_pos hz hr j) hr

theorem geometric_crossings (hq : 1 < q) (hz : 0 < z) (hr : 1 < r) (j : ℕ) :
    knot q (nodes z r j) (nodes z r (j+1)) =
      knot q z (z*r) * (r^(q-1))^j := by
  have h0 := zero_lt_one.trans hr
  have h := knot_scale hq (pow_pos h0 j) hz (lt_mul_of_one_lt_right hz hr)
  unfold nodes
  rw [pow_succ,Real.rpow_pow_comm h0.le,mul_comm (knot _ _ _),← h]
  congr 1 <;> ring

theorem product_crossings (hq : 1 < q) (hz : 0 < z) (hr : 1 < r) (a b : ℕ) :
    ∃ A B : ℕ → ℝ, (∀ i, 0 < A i) ∧ (∀ j, 0 < B j) ∧
    ∀ n < a*b, ∃ i < a, ∃ j < b,
      knot q (nodes z r n) (nodes z r (n+1)) = A i / B j := by
  have hr' := Real.rpow_pos_of_pos (zero_lt_one.trans hr) (q-1)
  have hs := knot_pos hq hz (lt_mul_of_one_lt_right hz hr)
  refine ⟨levelA (knot q z (z*r)) (r^(q-1)) b,levelB (r^(q-1)),
    fun i => mul_pos hs (pow_pos hr' _),fun j => inv_pos.mpr (pow_pos hr' _),?_⟩
  intro n hn
  rw [geometric_crossings hq hz hr]
  exact product_cover _ _ hn

theorem product_envelope (hpq : p.HolderConjugate q) (hz : 0 < z) (hr : 1 < r)
    (hn : z*r^(a*b) ≤ 1) :
    ∃ A B : ℕ → ℝ, (∀ i, 0 < A i) ∧ (∀ j, 0 < B j) ∧
    (∀ n < a*b, ∃ i < a, ∃ j < b,
      knot q (nodes z r n) (nodes z r (n+1)) = A i / B j) ∧
    (∀ x y, 0 ≤ x → 0 ≤ y →
      crossingSum q (nodes z r) (a*b) x y ≤ gauge p x y) := by
  obtain ⟨A,B,ha,hb,hc⟩ := product_crossings hpq.symm.lt hz hr a b
  exact ⟨A,B,ha,hb,hc,fun _ _ hx hy =>
    crossing_bound hpq (nodes_pos hz hr) (nodes_strict hz hr) hn hx hy⟩

end FiniteHeightDeficit
