import TernaryProjections.Carries

/-!
# A checked dimension interval and the first successful length

For the four equiprobable digits 0, 1, 2, 3 in base three, sample a
uniform word and record its label's multiplicity and one neighbour's.
The same four transitions work on the line and on the residue circle.
All numerical comparisons below reduce to natural numbers in the kernel.
-/

noncomputable section

open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module Cells Orbit CompactTurn Cone Dyadic Line
namespace Isolation.FourDigits

/-! ## The two counts seen by a random word -/

def period (wrap : Bool) (n : ℕ) : ℤ := if wrap then 3^n else 0

def count (wrap : Bool) (n : ℕ) (z : ℤ) : ℕ :=
  ∑ w : Word Digit n, if label 1 2 w % period wrap n = z % period wrap n then 1 else 0

theorem cons_sum {A : Type} [AddCommMonoid A] (n : ℕ) (f : Word Digit (n+1) → A) :
    ∑ w, f w = ∑ w : Word Digit n,
      (f (Fin.cons ![0,0] w) + f (Fin.cons ![1,0] w) +
       (f (Fin.cons ![0,1] w) + f (Fin.cons ![1,1] w))) := by
  let e := (Equiv.prodComm (Word Digit n) Digit).trans
    (Fin.consEquiv (fun _ : Fin (n+1) => Digit))
  rw [← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← (finTwoArrowEquiv Bit).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Bit, Fin.sum_univ_two, add_assoc]
  rw [add_left_comm (f (Fin.cons ![1,0] w))]
  rfl

theorem four_labels {n : ℕ} (w : Word Digit n) :
    let read := fun d => label 1 2 (Fin.cons d w : Word Digit (n+1))
    let j := label 1 2 w
    read ![0,0] = 3*j ∧ read ![1,0] = 3*j+1 ∧ read ![0,1] = 3*j+2 ∧
      read ![1,1] = 3*(j+1) := by
  dsimp only
  norm_num [label_cons, Bit]
  unfold label
  constructor <;> ring

theorem same_digit (x y i B : ℤ) :
    (3*x+i) % (3*B) = (3*y+i) % (3*B) ↔ x % B = y % B := by
  change (3*x+i ≡ 3*y+i [ZMOD 3*B]) ↔ x ≡ y [ZMOD B]
  rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd, add_sub_add_right_eq_sub,
    ← mul_sub, mul_dvd_mul_iff_left (by norm_num : (3:ℤ) ≠ 0)]

theorem different_digit (x y i j B : ℤ) (h : ¬ (3:ℤ) ∣ j-i) :
    (3*x+i) % (3*B) ≠ (3*y+j) % (3*B) := by
  intro eq
  have d := dvd_trans (dvd_mul_right (3:ℤ) B) (Int.modEq_iff_dvd.mp
    (show 3*x+i ≡ 3*y+j [ZMOD 3*B] from eq))
  apply h
  obtain ⟨k, hk⟩ := d
  exact ⟨k-y+x, by linarith⟩

theorem roll (x y B : ℤ) :
    (x+1) % B = y % B ↔ x % B = (y-1) % B := by
  change (x+1 ≡ y [ZMOD B]) ↔ x ≡ y-1 [ZMOD B]
  rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd]
  rw [show y - (x+1) = y - 1 - x by ring]

theorem count_step (wrap : Bool) (n : ℕ) (j : ℤ) :
    let c := count wrap n
    let d := count wrap (n+1)
    d (3*j) = c j + c (j-1) ∧ d (3*j+1) = c j ∧ d (3*j+2) = c j := by
  have shift : period wrap (n+1) = 3 * period wrap n := by
    cases wrap <;> simp [period, pow_succ']
  have a (x y B : ℤ) :
      (3*x) % (3*B) = (3*y) % (3*B) ↔ x % B = y % B := by
    simp
  have b (x y B : ℤ) : (3*x) % (3*B) ≠ (3*y+1) % (3*B) := by
    simpa using different_digit x y 0 1 B (by decide)
  have c (x y B : ℤ) : (3*x) % (3*B) ≠ (3*y+2) % (3*B) := by
    simpa using different_digit x y 0 2 B (by decide)
  have d (x y B : ℤ) : (3*x+1) % (3*B) ≠ (3*y+2) % (3*B) :=
    different_digit x y 1 2 B (by decide)
  dsimp only
  unfold count
  rw [cons_sum, ← Finset.sum_add_distrib, cons_sum, cons_sum]
  refine ⟨Finset.sum_congr rfl ?_, Finset.sum_congr rfl ?_, Finset.sum_congr rfl ?_⟩
  all_goals
    intro w _
    obtain ⟨f0, f1, f2, f3⟩ := four_labels w
    simp only [f0, f1, f2, f3, shift, a, same_digit, roll, add_sub_cancel_right, b, c, d,
      fun x y B => (b x y B).symm, fun x y B => (c x y B).symm,
      fun x y B => (d x y B).symm, ↓reduceIte, add_zero, zero_add]

section Tests

variable {A : Type} [AddCommMonoid A]

/-- Sum a test of the multiplicities at a word and at offset i from it. -/
def sample (wrap : Bool) (n : ℕ) (i : ℤ) (g : ℕ → ℕ → A) : A :=
  ∑ w : Word Digit n, g (count wrap n (label 1 2 w)) (count wrap n (label 1 2 w + i))

theorem move_left (wrap : Bool) (n : ℕ) (g : ℕ → ℕ → A) :
    sample wrap (n+1) (-1) g =
      sample wrap n (-1) (fun x y => g (x+y) y + g x (x+y) + g x x) +
      sample wrap n 1 (fun x y => g (x+y) x) := by
  unfold sample
  rw [cons_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  let j := label 1 2 w
  obtain ⟨f0, f1, f2, f3⟩ := four_labels w
  obtain ⟨a, b, c⟩ := count_step wrap n j
  have d := (count_step wrap n (j-1)).2.2
  have e := (count_step wrap n (j+1)).1
  simp only [f0, f1, f2, f3]
  rw [show label 1 2 w = j from rfl]
  rw [show 3*j+ -1 = 3*(j-1)+2 by ring, show 3*j+1+ -1 = 3*j by ring,
    show 3*j+2+ -1 = 3*j+1 by ring, show 3*(j+1)+ -1 = 3*j+2 by ring,
    a, b, c, d, e, add_sub_cancel_right, show j+ -1 = j-1 by ring]
  ac_rfl

theorem move_right (wrap : Bool) (n : ℕ) (g : ℕ → ℕ → A) :
    sample wrap (n+1) 1 g =
      sample wrap n (-1) (fun x y => g (x+y) x) +
      sample wrap n 1 (fun x y => g x x + g x (x+y) + g (x+y) y) := by
  unfold sample
  rw [cons_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  let j := label 1 2 w
  obtain ⟨f0, f1, f2, f3⟩ := four_labels w
  obtain ⟨a, b, c⟩ := count_step wrap n j
  obtain ⟨d, e, _⟩ := count_step wrap n (j+1)
  simp only [f0, f1, f2, f3]
  rw [show label 1 2 w = j from rfl]
  rw [show 3*j+1+1 = 3*j+2 by ring, show 3*j+2+1 = 3*(j+1) by ring,
    e, d, c, b, a, add_sub_cancel_right, show j+ -1 = j-1 by ring]
  ac_rfl

/-- Evaluate a sum before passing it to the next two-count state. -/
def evaluate {B : Type} (x : ℕ) (f : ℕ → B) : B :=
  Nat.casesOn x (f 0) (fun k => f (Nat.succ k))

theorem evaluate_eq {B : Type} (x : ℕ) (f : ℕ → B) : evaluate x f = f x := by
  cases x <;> rfl

def layer (g : ℕ → ℕ → A) (x y : ℕ) : A :=
  evaluate (x+y) fun z => (g z y + g x z) + (g x x + g z x)

def tree (g : ℕ → ℕ → A) (n : ℕ) : ℕ → ℕ → A :=
  Nat.rec g (fun _ ih => layer ih) n

theorem tree_step (g : ℕ → ℕ → A) (n : ℕ) : tree g (n+1) = tree (layer g) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg layer ih

theorem adjacencies (wrap : Bool) (n : ℕ) (g : ℕ → ℕ → A) :
    sample wrap n (-1) g = tree g n 1 (if wrap then 1 else 0) ∧
      sample wrap n 1 g = sample wrap n (-1) g := by
  induction n generalizing g with
  | zero =>
    change sample wrap 0 (-1) g = g 1 _ ∧ _
    cases wrap <;> simp [sample, count, period, label, val3]
  | succ n ih =>
    have left : sample wrap (n+1) (-1) g = sample wrap n (-1) (layer g) := by
      rw [move_left, (ih _).2]
      unfold sample
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by
        simp only [layer, evaluate_eq, add_assoc, add_comm, add_left_comm]
    refine ⟨left.trans (by rw [tree_step]; exact (ih _).1), ?_⟩
    rw [left, move_right, (ih _).2]
    unfold sample
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by
        simp only [layer, evaluate_eq, add_assoc, add_comm, add_left_comm]

def observed (wrap : Bool) (n : ℕ) (w : Word Digit n) : ℤ :=
  label 1 2 w % period wrap n

def tally (wrap : Bool) (n : ℕ) (f : ℕ → A) :=
  tree (fun x _ => f x) n 1 (if wrap then 1 else 0)

theorem tally_eq (wrap : Bool) (n : ℕ) (f : ℕ → A) :
    tally wrap n f = ∑ w, f (fibre (observed wrap n) w) := by
  unfold tally
  rw [← (adjacencies wrap n _).1]
  unfold sample
  refine Finset.sum_congr rfl fun w _ => congrArg f ?_
  simp [fibre, count, observed]
  congr 1
  ext
  simp

end Tests

/-- Logarithms of multiplicities sum to the entropy lost by forgetting
which word produced the label. The logarithms here are natural. -/
theorem mult_log (wrap : Bool) (n : ℕ) :
    tally wrap n (fun x => Real.log x) =
      (4:ℝ)^n * (2*(n:ℝ) - info (observed wrap n)) * Real.log 2 := by
  let f := observed wrap n
  have size : Fintype.card (Word Digit n) = 4^n := by simp [Word, Digit, Bit]
  have e := entropy_log f
  have logprod : Real.log (massProduct f) = ∑ w, Real.log (fibre f w) := by
    rw [massProduct, Nat.cast_prod, Real.log_prod]
    exact fun w _ => by exact_mod_cast (fibre_pos _ w).ne'
  rw [logprod, size, Nat.cast_pow, Nat.cast_pow, Real.log_pow, Nat.cast_pow,
    Nat.cast_ofNat, Real.log_pow, show (4:ℝ) = 2^2 by norm_num, Real.log_pow] at e
  push_cast at e
  rw [tally_eq, show (4:ℝ) = 2^2 by norm_num]
  linear_combination e

/-! ## The interval shrinks at least geometrically -/

def changeLog (x y : ℕ) := Real.log (↑(x+y : ℕ) : ℝ) - Real.log x

theorem log_fraction {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (le : a*d ≤ c*b) :
    Real.log a - Real.log b ≤ Real.log c - Real.log d := by
  rw [← Real.log_div ha.ne' hb.ne', ← Real.log_div hc.ne' hd.ne']
  exact Real.log_le_log (div_pos ha hb) ((div_le_div_iff₀ hb hd).mpr le)

theorem ordered {x y s t : ℝ} (hx : 0 < x) (hy : 0 ≤ y)
    (hs : 0 < s) (ht : 0 ≤ t) (h : y*s ≤ t*x) :
    let f := fun a b => Real.log (a+b) - Real.log a
    |f (x+y) y - f (s+t) t| + |f x (x+y) - f s (s+t)| +
      |f (x+y) x - f (s+t) s| ≤ 2 * |f x y - f s t| := by
  let f := fun a b : ℝ => Real.log (a+b) - Real.log a
  have init : f x y ≤ f s t :=
    log_fraction (by positivity) hx (by positivity) hs (by linarith only [h])
  have first : f (x+y) y ≤ f (s+t) t :=
    log_fraction (by positivity) (by positivity) (by positivity) (by positivity)
      (by linarith only [h])
  have second : f x (x+y) ≤ f s (s+t) :=
    log_fraction (by positivity) hx (by positivity) hs (by linarith only [h])
  have last : f (s+t) s ≤ f (x+y) x :=
    log_fraction (by positivity) (by positivity) (by positivity) (by positivity)
      (by linarith only [h])
  have line : f (s+t) t - f s t ≤ f (x+y) y - f x y := by
    have pos := mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ t*x + y*s + 2*t*y by positivity)
    have h' := log_fraction (a:=((s+t)+t)*s) (b:=(s+t)^2)
        (c:=((x+y)+y)*x) (d:=(x+y)^2)
        (by positivity) (by positivity) (by positivity) (by positivity)
        (by linarith only [pos])
    rw [Real.log_mul (by positivity) hs.ne', Real.log_mul (by positivity) hx.ne',
      Real.log_pow, Real.log_pow] at h'
    push_cast at h'
    unfold f
    linarith only [h']
  change |f (x+y) y - f (s+t) t| + |f x (x+y) - f s (s+t)| +
    |f (x+y) x - f (s+t) s| ≤ 2 * |f x y - f s t|
  rw [abs_of_nonpos (sub_nonpos.mpr first), abs_of_nonpos (sub_nonpos.mpr second),
    abs_of_nonneg (sub_nonneg.mpr last), abs_of_nonpos (sub_nonpos.mpr init)]
  unfold f at line ⊢
  rw [add_comm (x+y) x, add_comm (s+t) s]
  linarith only [line]

theorem change_ordered (x y s t : ℕ) (hx : 0 < x) (hs : 0 < s) (h : y*s ≤ t*x) :
    |changeLog (x+y) y - changeLog (s+t) t| +
    |changeLog x (x+y) - changeLog s (s+t)| +
    |changeLog (x+y) x - changeLog (s+t) s| ≤ 2 * |changeLog x y - changeLog s t| := by
  simp only [changeLog, Nat.cast_add]
  exact ordered (by positivity) (by positivity) (by positivity) (by positivity)
    (by exact_mod_cast h)

theorem change_bound (x y s t : ℕ) (hx : 0 < x) (hs : 0 < s) :
    |changeLog (x+y) y - changeLog (s+t) t| +
    |changeLog x (x+y) - changeLog s (s+t)| +
    |changeLog (x+y) x - changeLog (s+t) s| ≤ 2 * |changeLog x y - changeLog s t| := by
  rcases le_total (y*s) (t*x) with h|h
  · exact change_ordered x y s t hx hs h
  have rev := change_ordered s t x y hs hx h
  rw [abs_sub_comm (changeLog (s+t) t), abs_sub_comm (changeLog s (s+t)),
    abs_sub_comm (changeLog (s+t) s), abs_sub_comm (changeLog s t)] at rev
  exact rev

theorem tree_contract (n : ℕ) (x y s t : ℕ) (hx : 0 < x) (hs : 0 < s) :
    |tree changeLog n x y - tree changeLog n s t| ≤
      (2:ℝ)^n * |changeLog x y - changeLog s t| := by
  induction n generalizing x y s t with
  | zero => rw [pow_zero, one_mul]; exact le_rfl
  | succ n ih =>
    let g := tree changeLog n
    change |layer g x y - layer g s t| ≤ _
    have diagonal : changeLog x x = changeLog s s := by
      simp only [changeLog, ← two_mul, Nat.cast_mul, Nat.cast_ofNat]
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by norm_num) (by positivity)]
      ring
    have reset : g x x = g s s := by
      have h := ih x x s s hx hs
      rw [diagonal, sub_self, abs_zero, mul_zero, abs_nonpos_iff, sub_eq_zero] at h
      exact h
    rw [layer, layer, evaluate_eq, evaluate_eq, reset, add_sub_add_comm, add_sub_add_comm,
      add_sub_add_left_eq_sub]
    refine le_trans ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add (ih (x+y) y (s+t) t (by omega) (by omega))
        (ih x (x+y) s (s+t) hx hs)))
      (ih (x+y) x (s+t) s (by omega) (by omega)))) ?_
    rw [← mul_add, ← mul_add, pow_succ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (change_bound x y s t hx hs) (by positivity)

theorem log_step (n x y : ℕ) :
    tree (fun u _ => Real.log u) (n+1) x y =
      4 * tree (fun u _ => Real.log u) n x y + 2 * tree changeLog n x y := by
  induction n generalizing x y with
  | zero =>
    change layer (fun u _ => Real.log u) x y = 4 * Real.log x + 2 * changeLog x y
    rw [layer, evaluate_eq]
    unfold changeLog
    ring
  | succ n ih =>
    let g := fun u _ : ℕ => Real.log u
    change layer (tree g (n+1)) x y =
      4 * layer (tree g n) x y + 2 * layer (tree changeLog n) x y
    simp only [layer, evaluate_eq, g, ih]
    ring

theorem log_step_mean (wrap : Bool) (n : ℕ) :
    let f := fun m => info (observed wrap m)
    tree changeLog n 1 (if wrap then 1 else 0) =
      (4:ℝ)^n * (2 - stepCost f n) * (2 * Real.log 2) := by
  have h : tally wrap (n+1) (fun x => Real.log x) =
      4 * tally wrap n (fun x => Real.log x) +
      2 * tree changeLog n 1 (if wrap then 1 else 0) := log_step _ _ _
  rw [mult_log, mult_log, pow_succ, Nat.cast_succ] at h
  dsimp only [stepCost]
  linear_combination -h / 2

/-- A length n+1 step interval for (1,2) has width at most
1 / (2^(n+1) * log₂ 3) in dimension units. -/
theorem geometric_width (n : ℕ) :
    (2:ℝ)^(n+1) * (stepCost (blockCost 1 2) n - stepCost (residueCost 1 2) n) ≤ 1 := by
  have drop := tree_contract n 1 1 1 0 (by decide) (by decide)
  have initial : |changeLog 1 1 - changeLog 1 0| = Real.log 2 := by
    norm_num [changeLog, abs_of_pos log_two_pos]
  have full : (fun m => info (observed false m)) = blockCost 1 2 := by
    funext m
    refine congrArg info ?_
    funext w
    simp [observed, period]
  have old := log_step_mean false n
  dsimp only at old
  rw [full] at old
  have new := log_step_mean true n
  change tree changeLog n 1 1 = (4:ℝ)^n * (2 - stepCost (residueCost 1 2) n) *
    (2 * Real.log 2) at new
  change tree changeLog n 1 0 = (4:ℝ)^n * (2 - stepCost (blockCost 1 2) n) *
    (2 * Real.log 2) at old
  rw [initial, new, old] at drop
  have h := le_trans (le_abs_self _) drop
  have pos : 0 < (2:ℝ)^n * Real.log 2 := mul_pos (by positivity) log_two_pos
  apply le_of_mul_le_mul_left _ pos
  rw [show (4:ℝ)^n = 2^n * 2^n by rw [← mul_pow]; norm_num] at h
  rw [pow_succ]
  linarith only [h]


/-! ## Enclosing logarithms without a transcendental oracle

After k squarings keep an exponent e and a significand v. The integer
2^e * v lies on the chosen side of Q * x^(2^k), where Q = 2^192.
The bit length used to choose each shift affects efficiency only.
-/

def precision : ℕ := 2^192

def rounded (up : Bool) (k x : ℕ) : ℕ × ℕ :=
  Nat.rec (motive := fun _ => ℕ × ℕ) (0, x * precision)
    (fun _ v =>
      let y := v.2 * v.2
      let b := Nat.log2 (y / (precision * precision))
      (2*v.1 + b, y / (precision * 2^b) + if up then 1 else 0)) k

def direction (up : Bool) (a b : ℕ) := if up then b ≤ a else a ≤ b

theorem rounded_bound (up : Bool) (k x : ℕ) :
    let v := rounded up k x
    direction up (2^v.1 * v.2) (precision * x^(2^k : ℕ)) := by
  induction k with
  | zero => cases up <;> simp [direction, rounded, mul_comm]
  | succ k ih =>
    let v := rounded up k x
    let y := v.2 * v.2
    let b := Nat.log2 (y / (precision * precision))
    let D := precision * 2^b
    let a := y / D + if up then 1 else 0
    have pos : 0 < precision := by unfold precision; positivity
    have h : direction up (a*D) y := by
      cases up
      · exact Nat.div_mul_le_self y D
      · exact le_of_lt ((Nat.div_lt_iff_lt_mul
          (show 0 < D by unfold D; positivity)).mp (Nat.lt_succ_self (y/D)))
    change direction up (2^(2*v.1+b)*a) (precision * x^(2^(k+1) : ℕ))
    change direction up (2^v.1*v.2) (precision * x^(2^k : ℕ)) at ih
    have eq : 2^(2*v.1+b)*a * precision = 2^v.1 * 2^v.1 * (a*D) := by
      unfold D
      rw [pow_add, two_mul, pow_add]
      ring
    have rhs : precision * x^(2^(k+1) : ℕ) * precision =
        (precision * x^(2^k : ℕ))^2 := by
      rw [pow_succ, pow_mul, mul_pow]
      ring
    have middle : 2^v.1 * 2^v.1 * y = (2^v.1*v.2)^2 := by unfold y; ring
    cases up
    · change 2^(2*v.1+b)*a ≤ _
      apply le_of_mul_le_mul_right _ pos
      rw [eq, rhs]
      refine le_trans ?_ (Nat.pow_le_pow_left (show 2^v.1*v.2 ≤ precision * x^(2^k : ℕ) from ih) 2)
      rw [← middle]
      exact Nat.mul_le_mul_left _ h
    · change _ ≤ 2^(2*v.1+b)*a
      apply le_of_mul_le_mul_right _ pos
      rw [eq, rhs]
      refine (Nat.pow_le_pow_left (show precision * x^(2^k : ℕ) ≤ 2^v.1*v.2 from ih) 2).trans ?_
      rw [← middle]
      exact Nat.mul_le_mul_left _ h

def low (k x : ℕ) : ℕ :=
  let v := rounded false k x
  if precision ≤ v.2 then v.1 else 0

def high (k x : ℕ) : ℕ :=
  let v := rounded true k x
  if v.2 ≤ 2*precision then v.1 + 1 else x*2^k

theorem low_pow (k x : ℕ) (hx : 0 < x) :
    2^low k x ≤ x^(2^k : ℕ) := by
  let v := rounded false k x
  have h : 2^v.1 * v.2 ≤ precision * x^(2^k : ℕ) := rounded_bound false k x
  have pos : 0 < precision := by unfold precision; positivity
  by_cases hv : precision ≤ v.2
  · rw [low, if_pos hv]
    apply le_of_mul_le_mul_right _ pos
    rw [mul_comm (x ^ _)]
    exact (Nat.mul_le_mul_left _ hv).trans h
  rw [low, if_neg hv, pow_zero]
  exact Nat.one_le_pow _ _ hx

theorem high_pow (k x : ℕ) :
    x^(2^k : ℕ) ≤ 2^high k x := by
  let v := rounded true k x
  have h : precision * x^(2^k : ℕ) ≤ 2^v.1 * v.2 := rounded_bound true k x
  have pos : 0 < precision := by unfold precision; positivity
  by_cases hv : v.2 ≤ 2*precision
  · rw [high, if_pos hv]
    apply le_of_mul_le_mul_left _ pos
    refine h.trans ?_
    rw [pow_succ, mul_comm precision, mul_assoc]
    exact Nat.mul_le_mul_left _ hv
  rw [high, if_neg hv, pow_mul]
  exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _

theorem log_bounds (k x : ℕ) (hx : 0 < x) :
    (low k x : ℝ) ≤ (↑(2^k : ℕ) : ℝ) * (Real.log x / Real.log 2) ∧
      (↑(2^k : ℕ) : ℝ) * (Real.log x / Real.log 2) ≤ high k x := by
  have a : (2:ℝ)^low k x ≤ (x:ℝ)^(2^k : ℕ) := by exact_mod_cast low_pow k x hx
  have b : (x:ℝ)^(2^k : ℕ) ≤ (2:ℝ)^high k x := by exact_mod_cast high_pow k x
  have lo := Real.log_le_log (by positivity) a
  have hi := Real.log_le_log (by positivity) b
  rw [Real.log_pow, Real.log_pow] at lo hi
  rw [← mul_div_assoc, le_div_iff₀ log_two_pos, div_le_iff₀ log_two_pos]
  exact ⟨lo, hi⟩

/-! ## A small table certificate for the two normalized block entropies -/

def unitScale : ℕ := 10^16

def valid (wrap : Bool) (n a : ℕ) : Bool :=
  let base := unitScale * (4^n * 2^62 * (2*n))
  let upperCounts := tally wrap n (high 62)
  let lowerCounts := tally wrap n (low 62)
  (a * high 62 3 * 4^n + unitScale * upperCounts ≤ base) &&
    (base ≤ (a+1) * low 62 3 * 4^n + unitScale * lowerCounts)

theorem losses (wrap : Bool) (n k : ℕ) :
    let f := observed wrap n
    let loss := (4:ℝ)^n * (2:ℝ)^k * (2*(n:ℝ) - info f)
    (tally (A:=ℕ) wrap n (low k) : ℝ) ≤ loss ∧ loss ≤ (tally (A:=ℕ) wrap n (high k) : ℝ) := by
  let f := observed wrap n
  have step := mult_log wrap n
  rw [tally_eq] at step
  have identity :
      (4:ℝ)^n * (2:ℝ)^k * (2*(n:ℝ) - info f) =
      ∑ w, (↑(2^k : ℕ) : ℝ) * (Real.log (fibre f w) / Real.log 2) := by
    rw [← Finset.mul_sum, ← Finset.sum_div, Nat.cast_pow, Nat.cast_ofNat,
      ← mul_div_assoc, eq_div_iff log_two_pos.ne']
    rw [step]
    ring
  dsimp only
  rw [identity, tally_eq, tally_eq, Nat.cast_sum, Nat.cast_sum]
  constructor
  · exact Finset.sum_le_sum fun w _ => (log_bounds k _ (fibre_pos f w)).1
  exact Finset.sum_le_sum fun w _ => (log_bounds k _ (fibre_pos f w)).2

theorem includes (wrap : Bool) (n a : ℕ) (ok : valid wrap n a = true) :
    (a:ℝ) / unitScale ≤ info (observed wrap n) / exponent ∧
      info (observed wrap n) / exponent ≤ ((a:ℝ)+1) / unitScale := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨below, above⟩ := ok
  have below' : (a:ℝ) * high 62 3 * 4^n + unitScale * (tally (A:=ℕ) wrap n (high 62) : ℝ) ≤
      (unitScale:ℝ) * (4^n * 2^62 * (2*n)) := by exact_mod_cast below
  have above' : (unitScale:ℝ) * (4^n * 2^62 * (2*n)) ≤
      ((a:ℝ)+1) * low 62 3 * 4^n + unitScale * (tally (A:=ℕ) wrap n (low 62) : ℝ) :=
    by exact_mod_cast above
  have logs := log_bounds 62 3 (by decide)
  have three : (low 62 3:ℝ) ≤ (2:ℝ)^62 * exponent ∧
      (2:ℝ)^62 * exponent ≤ high 62 3 := by
    simpa only [exponent, Nat.cast_pow, Nat.cast_ofNat] using logs
  have step := losses wrap n 62
  have pos : 0 < (unitScale:ℝ) := by unfold unitScale; positivity
  have size : 0 < (4:ℝ)^n * 2^62 := by positivity
  rw [div_le_div_iff₀ pos exponent_pos, div_le_div_iff₀ exponent_pos pos]
  constructor
  · apply le_of_mul_le_mul_left _ size
    have t := mul_le_mul_of_nonneg_left three.2 (show 0 ≤ (a:ℝ) * 4^n by positivity)
    linarith only [below', t, mul_le_mul_of_nonneg_left step.2 pos.le]
  apply le_of_mul_le_mul_left _ size
  have t := mul_le_mul_of_nonneg_left three.1 (show 0 ≤ ((a:ℝ)+1) * 4^n by positivity)
  linarith only [above', t, mul_le_mul_of_nonneg_left step.1 pos.le]

/-- Length, lower endpoint of the full entropy, lower endpoint of the
residue entropy. Both columns are in units of log₂(3) / 10^16.
In each case adding one gives an upper endpoint. -/
def rowsChecked : List (ℕ × ℕ × ℕ) :=
  [(1, 12618595071429148, 9463946303571861),
   (2, 22871203566965332, 19121203566965332),
   (3, 32677298638394480, 28810953128344076),
   (4, 42396134577285825, 38506422609172516),
   (5, 52097445672629992, 48202932964835659),
   (6, 61795156213213391, 57899637814137850),
   (7, 71492112485335884, 67596379827082205),
   (8, 81188908063074774, 77293129080904443),
   (9, 90885668897876174, 86989879770162039),
   (10, 100582422123519721, 96686630748448445),
   (11, 110279173663645413, 106383381785759228),
   (12, 119975924826659923, 116080132835279783)]

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
theorem checked :
    rowsChecked.all (fun r => valid false r.1 r.2.1 && valid true r.1 r.2.2) = true := by
  decide +kernel

theorem both_entropies {n a b : ℕ} (r : (n,a,b) ∈ rowsChecked) :
    ((a:ℝ) / 10^16 ≤ blockCost 1 2 n / exponent ∧
      blockCost 1 2 n / exponent ≤ (a+1:ℝ) / 10^16) ∧
    ((b:ℝ) / 10^16 ≤ residueCost 1 2 n / exponent ∧
      residueCost 1 2 n / exponent ≤ (b+1:ℝ) / 10^16) := by
  have ok := List.all_eq_true.mp checked (n,a,b) r
  obtain ⟨l, u⟩ := Bool.and_eq_true_iff.mp ok
  have full := includes false n a l
  have wrapped := includes true n b u
  have e : observed false n = (label 1 2 : Word Digit n → ℤ) := by
    funext w
    simp [observed, period]
  rw [e] at full
  have h : (unitScale:ℝ) = 10^16 := by norm_num [unitScale]
  rw [h] at full wrapped
  exact ⟨full, wrapped⟩

/-! ## Three thresholds and a certified interval -/

theorem first_collision (n : ℕ) : hit n (kernel 1 2) ↔ 2 ≤ n := by
  rw [(height_test _ (kernel_rank (by decide : (1:ℤ) ≠ 0 ∨ (2:ℤ) ≠ 0)) n).2.1]
  constructor
  · rintro ⟨p,q,nz,eq,_,small⟩
    by_contra! early
    have bound := small.trans (width_mono (show n ≤ 1 by omega))
    rw [show width 1 = 1 by decide, abs_le] at bound
    let z : E := WithLp.toLp 2 (fun i => if i = 0 then 2 else -1)
    have mem : z ∈ kernel 1 2 := by
      rw [kernel, LinearMap.mem_ker]
      norm_num [normal, z, Bit]
    rw [eq, kernel, LinearMap.mem_ker] at mem
    have rel : p * 2 + q * (-1) = 0 := by
      have rel' : (p:ℝ)*2 + (q:ℝ)*(-1) = 0 := by
        simpa [normal, z, Bit] using mem
      exact_mod_cast rel'
    omega
  intro hn
  have h := width_mono hn
  exact ⟨1,2,by decide,rfl,(by decide : |(1:ℤ)| ≤ width 2).trans h,
    (by decide : |(2:ℤ)| ≤ width 2).trans h⟩

theorem first_deficit (k : ℕ) :
    stepCost (blockCost 1 2) k / exponent < 1 ↔ 3 ≤ k+1 := by
  have a := (both_entropies (n:=1) (a:=12618595071429148) (b:=9463946303571861) (by decide)).1
  have b := (both_entropies (n:=2) (a:=22871203566965332) (b:=19121203566965332) (by decide)).1
  have c := (both_entropies (n:=3) (a:=32677298638394480) (b:=28810953128344076) (by decide)).1
  have before : 1 < stepCost (blockCost 1 2) 1 / exponent := by
    rw [stepCost, sub_div]
    norm_num at a b ⊢
    linarith only [b.1, a.2]
  have after : stepCost (blockCost 1 2) 2 / exponent < 1 := by
    rw [stepCost, sub_div]
    norm_num at b c ⊢
    linarith only [b.1, c.2]
  constructor
  · intro h
    by_contra! bad
    have le := falls 1 2 (show k ≤ 1 by omega)
    exact h.not_ge (before.le.trans (div_le_div_of_nonneg_right le exponent_pos.le))
  intro h
  have le := falls 1 2 (show 2 ≤ k by omega)
  exact (div_le_div_of_nonneg_right le exponent_pos.le).trans_lt after

theorem dimension_interval :
    969675104952 / (10:ℝ)^12 ≤ projected third bias source (kernel 1 2) ∧
      projected third bias source (kernel 1 2) ≤ 969675116302 / (10:ℝ)^12 := by
  have a := both_entropies (n:=11) (a:=110279173663645413) (b:=106383381785759228) (by decide)
  have b := both_entropies (n:=12) (a:=119975924826659923) (b:=116080132835279783) (by decide)
  have sandwich := step_bracket (by decide : (1:ℤ) ≠ 0 ∨ (2:ℤ) ≠ 0) 11
  refine ⟨le_trans ?_ sandwich.2.1, sandwich.2.2.1.trans ?_⟩
  · rw [stepCost, sub_div]
    norm_num at a b ⊢
    linarith only [b.2.1, a.2.2]
  rw [stepCost, sub_div]
  norm_num at a b ⊢
  linarith only [b.1.2, a.1.1]

theorem first_winner (n : ℕ) (hn : 0 < n) :
    let V := kernel 1 2
    (12 ≤ n ↔ leftCount n < rightCount 1 2 n) ∧
      (∀ X, V ≤ X → (average third (trial source third bias V n) X =
        optimum source third bias V n ↔ X = if 12 ≤ n then V else ⊤)) := by
  obtain ⟨m, _, hm⟩ := exact_switch (by decide : (1:ℤ) ≠ 0 ∨ (2:ℤ) ≠ 0)
  have past : 1 < trial source third bias (kernel 1 2) 11 (kernel 1 2) := by
    have a := (both_entropies (n:=11) (a:=110279173663645413) (b:=106383381785759228) (by decide)).1.1
    rw [scaled_trial, div_right_comm]
    norm_num at a ⊢
    linarith only [a]
  have now : trial source third bias (kernel 1 2) 12 (kernel 1 2) < 1 := by
    have b := (both_entropies (n:=12) (a:=119975924826659923) (b:=116080132835279783) (by decide)).1.2
    rw [scaled_trial, div_right_comm]
    norm_num at b ⊢
    linarith only [b]
  have before := mt (hm 11 (by decide)).1.mp
    ((trial_counts 1 2 (by decide : 0 < 11)).2.mp past).not_gt
  have after := (hm 12 (by decide)).1.mpr ((trial_counts 1 2 (by decide : 0 < 12)).1.mp now)
  have eq : m = 12 := by omega
  subst m
  exact hm n hn

end Isolation.FourDigits
end CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed
end
