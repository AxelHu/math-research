import DistinctPressure.CollisionSum.Hamming

/-! Keep coarse labels in both channels at zero loss.
The collision hypothesis is needed only within a coarse fiber. -/

noncomputable section
namespace DistinctPressure.CollisionSum

open Finset Real
open scoped Classical

variable {X C V G Z I A : Type*} [Fintype X]

/-- Entropy of the second label given the coarse label, in bits. -/
def conditional (p : X → ℝ) (c : X → C) (v : X → V) : ℝ :=
  entropy p (fun x => (c x, v x)) - entropy p c

lemma entropy_same {v : X → V} {w : X → C} (p : X → ℝ)
    (he : ∀ x y, v y = v x ↔ w y = w x) : entropy p v = entropy p w := by
  have hm (x : X) : mass p v x = mass p w x := by
    have hh : univ.filter (fun y => v y = v x) = univ.filter (fun y => w y = w x) := by
      ext y
      simp only [mem_filter, he]
    rw [mass, mass, hh]
  simp only [entropy, hm]

lemma entropy_mono {p : X → ℝ} (hp : ∀ x, 0 < p x) {v : X → V} {c : X → C}
    (he : ∀ x y, v y = v x → c y = c x) : entropy p c ≤ entropy p v := by
  unfold entropy
  apply div_le_div_of_nonneg_right _ (log_nonneg (by norm_num))
  apply neg_le_neg
  refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hp x).le
  apply log_le_log (mass_pos hp v x)
  exact sum_le_sum_of_subset_of_nonneg
    (fun y hy => mem_filter.mpr ⟨mem_univ y, he x y (mem_filter.mp hy).2⟩)
    (fun y _ _ => (hp y).le)

lemma conditional_nonneg {p : X → ℝ} (hp : ∀ x, 0 < p x) (c : X → C) (v : X → V) :
    0 ≤ conditional p c v :=
  sub_nonneg.mpr (entropy_mono hp (fun _ _ h => congrArg Prod.fst h))

lemma conditional_of_refinement (p : X → ℝ) (c : X → C) (v : X → V)
    (he : ∀ x y, v y = v x → c y = c x) :
    conditional p c v = entropy p v - entropy p c := by
  unfold conditional
  congr 1
  apply entropy_same
  exact fun x y => ⟨fun h => congrArg Prod.snd h, fun h => Prod.ext (he x y h) h⟩

variable [Fintype G]

/-- The right-hand side conditions on both the coarse label and the shared data. -/
def reported (p : X → ℝ) (q : G → ℝ) (c : X → C) (z : G → X → Z) : ℝ :=
  ∑ g, q g * conditional p c (z g)

lemma reported_nonneg {p : X → ℝ} (hp : ∀ x, 0 < p x)
    {q : G → ℝ} (hq : ∀ g, 0 ≤ q g) (c : X → C) (z : G → X → Z) :
    0 ≤ reported p q c z :=
  sum_nonneg fun g _ => mul_nonneg (hq g) (conditional_nonneg hp _ _)

omit [Fintype X] in
lemma collision_with_coarse (q : G → ℝ) (c : X → C) (z : G → X → Z) (x y : X) :
    collision q (fun g u => (c u, z g u)) x y =
      if c y = c x then collision q z x y else 0 := by
  by_cases h : c y = c x <;> simp [collision, Prod.mk.injEq, h]

theorem conditional_le_of_kernel [Fintype C] [Fintype V] {p : X → ℝ}
    (hp : ∀ x, 0 < p x) (hp1 : ∑ x, p x = 1)
    {q : G → ℝ} (hq : ∀ g, 0 ≤ q g) (hq1 : ∑ g, q g = 1)
    (c : X → C) (v : X → V) (z : G → X → Z) (K : V → V → ℝ)
    (hK : ∀ i j, 0 ≤ K i j)
    (hc : ∀ x y, c y = c x → collision q z x y ≤ K (v x) (v y))
    {B : ℝ} (hB : 0 < B) (hb : ∀ j, ∑ i, K i j ≤ B) :
    conditional p c v ≤ reported p q c z + log B / log 2 := by
  let K' := fun i j : C × V => if j.1 = i.1 then K i.2 j.2 else 0
  have hk' (i j : C × V) : 0 ≤ K' i j := by
    exact ite_nonneg (hK _ _) le_rfl
  have hs (j : C × V) : ∑ i, K' i j ≤ B := by
    rw [Fintype.sum_prod_type, sum_comm]
    simpa only [K', sum_ite_eq, if_pos, mem_univ] using hb j.2
  have hc' (x y : X) :
      collision q (fun g u => (c u, z g u)) x y ≤ K' (c x, v x) (c y, v y) := by
    rw [collision_with_coarse]
    dsimp only [K']
    split
    · exact hc _ _ ‹_›
    · exact le_rfl
  have hh := entropy_le_of_collision_kernel hp hp1 hq hq1
    (fun x => (c x, v x)) (fun g u => (c u, z g u)) K' hk' hc' hB hs
  unfold given at hh
  simp only [reported, conditional, mul_sub, sum_sub_distrib, ← sum_mul, hq1, one_mul]
  linarith only [hh]

theorem conditional_le_of_hamming [Fintype C] [Fintype I] [Fintype A] [Nonempty A]
    {p : X → ℝ} (hp : ∀ x, 0 < p x) (hp1 : ∑ x, p x = 1)
    {q : G → ℝ} (hq : ∀ g, 0 ≤ q g) (hq1 : ∑ g, q g = 1)
    (c : X → C) (v : X → I → A) (z : G → X → Z) {a : ℝ} (ha : 0 ≤ a)
    (hc : ∀ x y, c y = c x → collision q z x y ≤ a ^ hamming (v x) (v y)) :
    conditional p c v ≤ reported p q c z +
      Fintype.card I * (log (1 + ((Fintype.card A : ℝ) - 1) * a) / log 2) := by
  let b := 1 + ((Fintype.card A : ℝ) - 1) * a
  have hs (w : I → A) : ∑ u, a ^ hamming u w ≤ b ^ Fintype.card I := by
    apply le_of_eq
    have ht := Fintype.prod_sum (κ := fun _ : I => A) (fun i u => mismatch a u (w i))
    simpa only [mismatch_prod, mismatch_sum, prod_const, card_univ, b] using ht.symm
  have hb : 0 < b := mismatch_factor_pos ha
  have hh := conditional_le_of_kernel hp hp1 hq hq1 c v z
    (fun u w => a ^ hamming u w) (fun _ _ => pow_nonneg ha _) hc
    (pow_pos hb _) hs
  rw [log_pow, mul_div_assoc] at hh
  exact hh

end DistinctPressure.CollisionSum
