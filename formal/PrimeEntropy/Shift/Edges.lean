import PrimeEntropy.Shift.Cyclic

/-!
# Adjacent sorted pairs in a cyclic entropy gain

Each directed edge spanning several ranks pays at least the sum of the
intervening directed costs. Two prefix potentials encode the two orders.
Subtracting one cyclic difference leaves a nonnegative cost dominating
the increments of the sum of the potentials. It suffices to follow one
simple path from the highest-ranked atom to the lowest-ranked one.
-/

noncomputable section

open Finset Real EntropySubgroups.Section

namespace PrimeEntropy.Shift

/-- The directed Jensen gap of a single pair of masses. -/
def edge (θ x y : ℝ) : ℝ :=
  negMulLog ((1 - θ) * x + θ * y) - (1 - θ) * negMulLog x - θ * negMulLog y

variable {θ : ℝ}

theorem edge_nonneg (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ edge θ x y := by
  have h := concaveOn_negMulLog.2 (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr hy)
    (sub_nonneg.mpr h1) h0 (sub_add_cancel _ _)
  simp only [smul_eq_mul] at h
  unfold edge
  linarith

theorem edge_self (θ x : ℝ) : edge θ x x = 0 := by
  unfold edge
  rw [show (1 - θ) * x + θ * x = x by ring]
  ring

theorem edge_flip (θ x y : ℝ) : edge (1 - θ) x y = edge θ y x := by
  unfold edge
  rw [sub_sub_cancel, add_comm (θ * x)]
  ring

private lemma negMulLog_chord {l x r : ℝ} (hl : 0 ≤ l) (hlx : l ≤ x) (hxr : x ≤ r) :
    (r - x) * negMulLog l + (x - l) * negMulLog r ≤ (r - l) * negMulLog x := by
  rcases hlx.eq_or_lt with rfl | hlt
  · simp
  rcases hxr.eq_or_lt with rfl | hrt
  · simp
  have h := concaveOn_negMulLog.neg.secant_mono_aux1
    (Set.mem_Ici.mpr hl) (Set.mem_Ici.mpr (hl.trans (hlt.le.trans hrt.le))) hlt hrt
  simp only [Pi.neg_apply] at h
  linarith

private lemma reflected_chord {l b u : ℝ} (hl : 0 ≤ l) (hlb : l ≤ b) (hbu : b ≤ u) :
    negMulLog l + negMulLog u ≤ negMulLog b + negMulLog (l + u - b) := by
  rcases (hlb.trans hbu).eq_or_lt with h | h
  · have hb : b = l := by linarith
    rw [hb, add_sub_cancel_left]
  have hleft := negMulLog_chord hl hlb hbu
  have hright := negMulLog_chord hl (show l ≤ l + u - b by linarith)
    (show l + u - b ≤ u by linarith)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr h)
  linear_combination hleft + hright

/-- Subdividing a decreasing edge can only decrease the total cost.
Interchanging the direction amounts to replacing `θ` by `1 - θ`. -/
theorem edge_split (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {a b c : ℝ} (hc : 0 ≤ c)
    (hcb : c ≤ b) (hba : b ≤ a) : edge θ a b + edge θ b c ≤ edge θ a c := by
  have hl := add_nonneg (mul_nonneg (sub_nonneg.mpr h1) (hc.trans hcb)) (mul_nonneg h0 hc)
  have h := reflected_chord hl (show (1 - θ) * b + θ * c ≤ b by nlinarith)
    (show b ≤ (1 - θ) * a + θ * b by nlinarith)
  rw [show (1 - θ) * b + θ * c + ((1 - θ) * a + θ * b) - b =
    (1 - θ) * a + θ * c by ring] at h
  unfold edge
  linarith

private def potential (θ : ℝ) (m : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ range k, edge θ (m i) (m (i + 1))

/-- The signed change in a prefix potential under any jump is at most
the cost of that jump, including when the jump is backwards. -/
private lemma potential_le {n : ℕ} {m : ℕ → ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (hpos : ∀ i < n, 0 ≤ m i) (hm : AntitoneOn m (Set.Iio n))
    {i j : ℕ} (hi : i < n) (hj : j < n) :
    potential θ m j - potential θ m i ≤ edge θ (m i) (m j) := by
  rcases le_total i j with h | h
  · induction j, h using Nat.le_induction with
    | base => rw [sub_self, edge_self]
    | succ j hij ih =>
      have hj' : j < n := by omega
      have hs := edge_split h0 h1 (hpos _ hj) (hm hj' hj (by omega)) (hm hi hj' hij)
      have he : potential θ m (j + 1) = potential θ m j + edge θ (m j) (m (j + 1)) :=
        sum_range_succ _ _
      rw [he]
      linarith [ih hj']
  have he : potential θ m j ≤ potential θ m i := by
    apply sum_le_sum_of_subset_of_nonneg (range_mono h)
    intro k hk _
    have hk' := mem_range.mp hk
    exact edge_nonneg h0 h1 (hpos k (by omega)) (hpos (k + 1) (by omega))
  exact (sub_nonpos.mpr he).trans (edge_nonneg h0 h1 (hpos _ hi) (hpos _ hj))

variable {n : ℕ} [NeZero n]

/-- On a cycle, a nonnegative edge budget dominating all potential
increments controls the change between any two points. -/
private lemma path_bound (F B : ZMod n → ℝ) (hB : ∀ x, 0 ≤ B x)
    (hF : ∀ x, F x - F (x - 1) ≤ B x) (x z : ZMod n) :
    F x - F z ≤ ∑ y, B y := by
  let k := (x - z).val
  let a : ℕ → ZMod n := fun i => z + (i : ZMod n) + 1
  have ha : Set.InjOn a ↑(range k) := by
    intro i hi j hj he
    have he' : (i : ZMod n) = j := add_left_cancel (add_right_cancel he)
    have hi' : i < n := (mem_range.mp hi).trans (ZMod.val_lt _)
    have hj' : j < n := (mem_range.mp hj).trans (ZMod.val_lt _)
    simpa only [ZMod.val_natCast_of_lt hi', ZMod.val_natCast_of_lt hj'] using
      congrArg ZMod.val he'
  calc
    F x - F z = ∑ i ∈ range k, (F (a i) - F (a i - 1)) := by
      simpa only [k, a, ZMod.natCast_zmod_val, add_sub_cancel, Nat.cast_zero, add_zero,
        add_sub_cancel_right, Nat.cast_add_one, ← add_assoc] using
        (sum_range_sub (fun i => F (z + (i : ZMod n))) k).symm
    _ ≤ ∑ i ∈ range k, B (a i) := sum_le_sum fun i _ => hF (a i)
    _ = ∑ y ∈ (range k).image a, B y := (sum_image ha).symm
    _ ≤ ∑ y, B y := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun y _ _ => hB y)

/-- Collect both directions without double-counting any edge. The adjustment by
a difference of `P` has zero sum over the cycle. -/
private lemma cycle_bound (P Q C : ZMod n → ℝ)
    (hp : ∀ x, P (x - 1) - P x ≤ C x)
    (hq : ∀ x, Q x - Q (x - 1) ≤ C x) (x z : ZMod n) :
    (P x + Q x) - (P z + Q z) ≤ ∑ y, C y := by
  let B (y : ZMod n) := C y - (P (y - 1) - P y)
  have hB : ∀ y, 0 ≤ B y := fun y => sub_nonneg.mpr (hp y)
  have hs : ∑ y, B y = ∑ y, C y := by
    have h : ∑ y, P (y - 1) = ∑ y, P y := Equiv.sum_comp (Equiv.subRight 1) P
    simp only [B, sum_sub_distrib, h, sub_self, sub_zero]
  rw [← hs]
  refine path_bound (fun y => P y + Q y) B hB ?_ x z
  intro y
  unfold B
  linarith [hq y]

theorem sum_edge_eq (θ : ℝ) (T : ZMod n → ℝ) :
    (∑ y, edge θ (T y) (T (y - 1))) = H (mix θ T (shiftOne T)) - H T := by
  have he : ∑ y, negMulLog (T (y - 1)) = ∑ y, negMulLog (T y) :=
    Equiv.sum_comp (Equiv.subRight 1) (fun y => negMulLog (T y))
  simp only [edge, sum_sub_distrib, ← mul_sum, he, H_eq_sum_negMulLog, mix, shiftOne]
  ring

/-- Every cyclic arrangement pays the sum of both directed gaps between
consecutive sorted masses. Ties and zero masses are allowed, and no
lower bound on the cycle length beyond positivity is needed. -/
theorem edges_le {T : ZMod n → ℝ} {m : ℕ → ℝ}
    (hT : IsLaw T) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (e : Fin n ≃ ZMod n)
    (hs : ∀ i : Fin n, m i.val = T (e i)) (hm : AntitoneOn m (Set.Iio n)) :
    (∑ i ∈ range (n - 1), (edge θ (m i) (m (i + 1)) + edge θ (m (i + 1)) (m i))) ≤
      H (mix θ T (shiftOne T)) - H T := by
  let rank (x : ZMod n) := (e.symm x).val
  let P (x : ZMod n) := potential θ m (rank x)
  let Q (x : ZMod n) := potential (1 - θ) m (rank x)
  let C (x : ZMod n) := edge θ (T x) (T (x - 1))
  have hpos (i : ℕ) (hi : i < n) : 0 ≤ m i := by
    rw [show m i = T (e ⟨i, hi⟩) from hs ⟨i, hi⟩]
    exact hT.1 _
  have hr (x : ZMod n) : rank x < n := (e.symm x).isLt
  have hmr (x : ZMod n) : m (rank x) = T x := by
    simpa only [rank, e.apply_symm_apply] using hs (e.symm x)
  have hp (x : ZMod n) : P (x - 1) - P x ≤ C x := by
    have h := potential_le h0 h1 hpos hm (hr x) (hr (x - 1))
    rw [hmr, hmr] at h
    exact h
  have hq (x : ZMod n) : Q x - Q (x - 1) ≤ C x := by
    have h := potential_le (sub_nonneg.mpr h1) (sub_le_self 1 h0)
      hpos hm (hr (x - 1)) (hr x)
    rw [hmr, hmr, edge_flip] at h
    exact h
  have hn := NeZero.pos n
  let last : Fin n := ⟨n - 1, by omega⟩
  have h := cycle_bound P Q C hp hq (e last) (e ⟨0, hn⟩)
  rw [← sum_edge_eq, sum_add_distrib]
  simpa only [P, Q, C, rank, potential, Equiv.symm_apply_apply, last, range_zero, sum_empty,
    add_zero, sub_zero, edge_flip] using h

end PrimeEntropy.Shift
