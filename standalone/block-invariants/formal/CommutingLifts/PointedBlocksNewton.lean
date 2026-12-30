module
public import CommutingLifts.PointedBlocksIdentify

/-!
# Power sums, symmetric and exterior characters for one spectrum
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace PointedBlocks

open Finset
open scoped Classical

namespace Newton

open PowerSeries

variable {K : Type*} [Field K]

def geo (y : K) : PowerSeries K := mk fun n => y ^ n

def den (l : List K) : PowerSeries K := (l.map fun y => 1 - C y * X).prod

def sym (l : List K) : PowerSeries K := (l.map geo).prod

def euler (f : PowerSeries K) : PowerSeries K := mk fun n => (n : K) * coeff n f

theorem geo_cancel (y : K) : (1 - C y * X) * geo y = 1 := by
  rw [sub_mul, one_mul, mul_assoc]
  ext n
  cases n with
  | zero => simp [geo]
  | succ n =>
    rw [map_sub, coeff_C_mul, coeff_succ_X_mul, geo, coeff_mk, coeff_mk, pow_succ',
      sub_self, coeff_one, ite_eq_right (Nat.succ_ne_zero n)]

theorem sym_cancel (l : List K) : den l * sym l = 1 := by
  induction l with
  | nil => simp [den, sym]
  | cons y l ih =>
    change (1 - C y * X) * den l * (geo y * sym l) = 1
    rw [mul_mul_mul_comm, ih, geo_cancel, one_mul]

theorem euler_factor (y : K) (f : PowerSeries K) :
    (1 - C y * X) * euler f =
      euler ((1 - C y * X) * f) + C y * X * f := by
  simp only [sub_mul, one_mul, mul_assoc]
  ext n
  cases n with
  | zero => simp [euler]
  | succ n =>
    simp only [map_sub, map_add, euler, coeff_mk, coeff_C_mul, coeff_succ_X_mul,
      Nat.cast_succ]
    ring

theorem power (l : List K) {m : ℕ} (hm : 0 < m) (h : ∀ y ∈ l, y ^ m = 1) :
    coeff m (den l * euler (sym l)) = (l.length : K) := by
  induction l with
  | nil =>
    simp [den, sym, euler, coeff_one, hm.ne']
  | cons y l ih =>
    have hy := h y (List.mem_cons_self ..)
    have he : (1 - C y * X) * sym (y :: l) = sym l := by
      change (1 - C y * X) * (geo y * sym l) = _
      rw [← mul_assoc, geo_cancel, one_mul]
    have hn : den (y :: l) * euler (sym (y :: l)) =
        den l * euler (sym l) + (geo y - 1) := by
      change (1 - C y * X) * den l * _ = _
      rw [mul_comm _ (den l), mul_assoc, euler_factor, he, mul_add]
      congr 1
      change den l * (C y * X * (geo y * sym l)) = _
      have h' := geo_cancel y
      rw [sub_mul, one_mul] at h'
      rw [← mul_assoc (C y * X), mul_left_comm, sym_cancel, mul_one]
      rw [← h']
      ring
    rw [hn, map_add, ih (fun z hz => h z (List.mem_cons_of_mem _ hz)),
      map_sub, geo, coeff_mk, hy, coeff_one, ite_eq_right hm.ne', sub_zero,
      List.length_cons, Nat.cast_succ]

/-- Euler's logarithmic derivative, in coefficient form. The signed exterior
coefficient already contains the alternating sign. -/
theorem newton (l : List K) {m : ℕ} (hm : 0 < m) (h : ∀ y ∈ l, y ^ m = 1) :
    ∑ i ∈ range m, ((m - i : ℕ) : K) *
      (coeff i (den l) * coeff (m - i) (sym l)) = (l.length : K) := by
  have he := power l hm h
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i (den l) * coeff j (euler (sym l))), sum_range_succ] at he
  simp only [euler, coeff_mk, Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, add_zero] at he
  exact (sum_congr rfl fun i _ => mul_left_comm _ _ _).trans he

/-- Discrete integration by parts. In the homogeneous Koszul complex
k i is the rank of the map from position i to i - 1. -/
theorem telescope (m : ℕ) (k : ℕ → ℕ) (hk : k 0 = 0) :
    (∑ i ∈ range m, ((m - i : ℕ) : K) *
      ((-1 : K) ^ i * ((k i : K) + k (i+1)))) =
      ∑ i ∈ range m, (-1 : K) ^ i * k (i+1) := by
  let w := fun i => ((m - i : ℕ) : K) * ((-1 : K) ^ i * k i)
  have hw (i : ℕ) (hi : i ∈ range m) :
      ((m - i : ℕ) : K) * ((-1 : K) ^ i * ((k i : K) + k (i+1))) =
        (w i - w (i+1)) + (-1 : K) ^ i * k (i+1) := by
    have him := mem_range.mp hi
    unfold w
    rw [Nat.cast_sub (le_of_lt him), Nat.cast_sub him, Nat.cast_succ, pow_succ]
    ring
  rw [sum_congr rfl hw, sum_add_distrib, sum_range_sub' w]
  simp [w, hk]

theorem layers {J : Type*} [Fintype J] [Nonempty J] [CharZero K]
    (spec : J → List K) {d m : ℕ} (hm : 0 < m)
    (hd : ∀ g, (spec g).length = d) (hp : ∀ g, ∀ y ∈ spec g, y ^ m = 1)
    (k : ℕ → ℕ) (hk : k 0 = 0)
    (htrace : ∀ i < m,
        ∑ g, coeff i (den (spec g)) * coeff (m - i) (sym (spec g)) =
        (Fintype.card J : K) * ((-1 : K)^i * ((k i : K) + k (i+1)))) :
    (d : K) = ∑ i ∈ range m, (-1 : K)^i * k (i+1) := by
  apply mul_left_cancel₀ (Nat.cast_ne_zero (R := K) |>.mpr (Fintype.card_pos (α := J)).ne')
  have he := fun g => (newton (spec g) hm (hp g)).trans (congrArg (Nat.cast : ℕ → K) (hd g))
  rw [← telescope m k hk]
  calc
    _ = ∑ _ : J, (d : K) := by simp
    _ = _ := by
      rw [← sum_congr (s₁ := univ) rfl (fun g _ => he g), sum_comm, mul_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [← mul_sum, htrace i (mem_range.mp hi), mul_left_comm]

theorem even_bound [CharZero K] {m d : ℕ} {k : ℕ → ℕ}
    (he : (d : K) = ∑ i ∈ range m, (-1 : K) ^ i * k (i+1)) :
    d ≤ ∑ i ∈ range m, if Even i then k (i+1) else 0 := by
  let pos (i : ℕ) := if Even i then k (i+1) else 0
  let neg (i : ℕ) := if Even i then 0 else k (i+1)
  have hf (i : ℕ) : (-1 : K) ^ i * k (i+1) = (pos i : K) - neg i := by
    by_cases hi : Even i
    · simp [hi.neg_one_pow, pos, neg, hi]
    · have ho : Odd i := Nat.not_even_iff_odd.mp hi
      simp [ho.neg_one_pow, pos, neg, hi]
  rw [sum_congr rfl (fun i _ => hf i), sum_sub_distrib, eq_sub_iff_add_eq,
    ← Nat.cast_sum, ← Nat.cast_sum, ← Nat.cast_add] at he
  exact (Nat.le_add_right d _).trans_eq (Nat.cast_injective (R := K) he)

def bound (m : ℕ) (b : ℕ → ℕ) : ℕ :=
  1 + ∑ i ∈ range m, if Even i then b (m - i/2) else 0

theorem rank {J : Type*} [Fintype J] [Nonempty J] [CharZero K]
    (spec : J → List K) {d m : ℕ} (hm : 0 < m)
    (hd : ∀ g, (spec g).length = d) (hp : ∀ g, ∀ y ∈ spec g, y ^ m = 1)
    (k : ℕ → ℕ) (hk : k 0 = 0)
    (htrace : ∀ i < m,
        ∑ g, coeff i (den (spec g)) * coeff (m - i) (sym (spec g)) =
        (Fintype.card J : K) * ((-1 : K)^i * ((k i : K) + k (i+1))))
    (b : ℕ → ℕ) (hseen : ∀ i < m, Even i → k i + k (i+1) ≤ b (m - i/2)) :
    d + 1 ≤ bound m b := by
  rw [bound, Nat.add_comm d]
  refine Nat.add_le_add_left ((even_bound (layers spec hm hd hp k hk htrace)).trans
    (sum_le_sum ?_)) _
  intro i hi
  by_cases he : Even i
  · simp only [ite_eq_left he]
    exact (Nat.le_add_left _ _).trans (hseen i (mem_range.mp hi) he)
  · simp [he]

theorem bound_agree {m : ℕ} {b c : ℕ → ℕ} (h : ∀ i ≤ m, b i = c i) :
    bound m b = bound m c := by
  unfold bound
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [h _ (Nat.sub_le ..)]

end Newton

end PointedBlocks

end
end CommutingLifts
