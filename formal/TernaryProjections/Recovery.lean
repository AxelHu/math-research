import TernaryProjections.Carries
import TernaryProjections.Example

/-!
# A polynomial bound in the coefficient height

Convolve independent copies scaled by consecutive powers of two. The
relative error is raised to a power, while a family of fair binary shifts
can be removed in one step. This first argument uses only finite
probability. In the second argument, a frequency common to all levels
gives a loss at every digit. The last section treats the real random series.
-/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module Cells Orbit CompactTurn Cone Dyadic Line

namespace Isolation

/-! ## Copies weighted by consecutive powers of two -/

section Sums

variable {B : ℕ} [NeZero B]

def blend (f g : ZMod B → ℝ) (x : ZMod B) := ∑ y, f y * g (x-y)

def unitMass (f : ZMod B → ℝ) := ∑ x, f x = 1

def close (f : ZMod B → ℝ) (D : ℝ) := ∀ x, |(B:ℝ)*f x - 1| ≤ D

theorem blend_mass {f g : ZMod B → ℝ} (hf : unitMass f) (hg : unitMass g) :
    unitMass (blend f g) := by
  have sum (y : ZMod B) : ∑ x, g (x-y) = 1 :=
    (Equiv.sum_comp (Equiv.subRight y) g).trans hg
  unfold unitMass blend
  rw [Finset.sum_comm]
  simp only [←Finset.mul_sum,sum,mul_one]
  exact hf

theorem blend_close {f g : ZMod B → ℝ} (hf : unitMass f) (hg : unitMass g)
    {D C : ℝ} (a : close f D) (b : close g C) :
    close (blend f g) (D*C) := by
  intro x
  have sum : ∑ y, g (x-y) = 1 := (Equiv.sum_comp (Equiv.subLeft x) g).trans hg
  have pos : 0 < (B:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne B)
  have e :
      (B:ℝ) * ((B:ℝ)*blend f g x - 1) =
      ∑ y, ((B:ℝ)*f y - 1) * ((B:ℝ)*g (x-y) - 1) := by
    have rewrite (y : ZMod B) :
        ((B:ℝ)*f y - 1) * ((B:ℝ)*g (x-y) - 1) =
        (B:ℝ)^2*(f y*g (x-y)) - (B:ℝ)*f y - (B:ℝ)*g (x-y) + 1 := by ring
    unfold unitMass at hf
    simp only [rewrite,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
      Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,hf,sum,blend]
    ring
  apply le_of_mul_le_mul_left _ pos
  rw [← abs_of_pos pos,← abs_mul,abs_of_pos pos,e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have c : 0 ≤ D := (abs_nonneg _).trans (a 0)
  calc
    _ ≤ ∑ _ : ZMod B, D*C := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul (a _) (b _) (abs_nonneg _) c
    _ = _ := by simp [ZMod.card]

theorem shift_blend (r : ZMod B) (f g : ZMod B → ℝ) :
    blend (mix r f) g = mix r (blend f g) := by
  funext x
  have eq : ∑ y, f (y-r) * g (x-y) = blend f g (x-r) := by
    refine Fintype.sum_equiv (Equiv.subRight r) _ _ fun y => ?_
    change _ = f (y-r) * g (x-r-(y-r))
    rw [sub_sub_sub_cancel_right]
  simp only [blend,mix,div_mul_eq_mul_div,add_mul,← Finset.sum_div,Finset.sum_add_distrib]
  rw [eq]
  rfl

theorem blend_shift (r : ZMod B) (f g : ZMod B → ℝ) :
    blend f (mix r g) = mix r (blend f g) := by
  funext x
  simp only [blend,mix,mul_div_assoc',mul_add,← Finset.sum_div,Finset.sum_add_distrib,
    sub_right_comm x r]

def doubleInv (B : ℕ) : ZMod B := ↑((B+1)/2)

omit [NeZero B] in
theorem inverse_two (odd : Odd B) : (2:ZMod B) * doubleInv B = 1 := by
  have h : 2*((B+1)/2) = B+1 := by
    rw [Nat.odd_iff] at odd
    omega
  have e := congrArg (fun n : ℕ => (n:ZMod B)) h
  simpa [doubleInv,ZMod.natCast_self] using e

def stretch (odd : Odd B) (k : ℕ) : Equiv.Perm (ZMod B) where
  toFun x := doubleInv B ^ k * x
  invFun x := 2^k * x
  left_inv := by
    intro x
    dsimp only
    rw [←mul_assoc,←mul_pow,inverse_two odd,one_pow,one_mul]
  right_inv := by
    intro x
    dsimp only
    rw [←mul_assoc,mul_comm _ (2^k:ZMod B),←mul_pow,inverse_two odd,one_pow,one_mul]

omit [NeZero B] in
theorem stretch_shift (odd : Odd B) (k : ℕ) (r : ZMod B) (f : ZMod B → ℝ) :
    mix r f ∘ stretch odd k = mix ((2^k:ℕ) • r) (f ∘ stretch odd k) := by
  funext x
  have e : stretch odd k (x - (2^k:ℕ) • r) = stretch odd k x - r := by
    change doubleInv B ^ k * (x - (2^k:ℕ) • r) = doubleInv B ^ k * x - r
    rw [nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_sub,←mul_assoc,
      mul_comm _ (2^k:ZMod B),←mul_pow,inverse_two odd,one_pow,one_mul]
  simp only [mix,Function.comp_apply,e]

def stacked (odd : Odd B) (f : ZMod B → ℝ) : ℕ → ZMod B → ℝ
  | 0 => fun z => if z = 0 then 1 else 0
  | k+1 => blend (f ∘ stretch odd k) (stacked odd f k)

theorem stacked_one (odd : Odd B) (f : ZMod B → ℝ) : stacked odd f 1 = f := by
  funext x
  simp [stacked,blend,stretch,sub_eq_zero]

theorem stacked_mass (odd : Odd B) {f : ZMod B → ℝ} (hf : unitMass f) (k : ℕ) :
    unitMass (stacked odd f k) := by
  induction k with
  | zero => simp [stacked,unitMass]
  | succ k ih =>
    rw [stacked]
    exact blend_mass ((Equiv.sum_comp (stretch odd k) f).trans hf) ih

theorem stacked_close (odd : Odd B) {f : ZMod B → ℝ} (hf : unitMass f)
    {D : ℝ} (h : close f D) {k : ℕ} (hk : 0 < k) :
    close (stacked odd f k) (D^k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases e : k = 0
    · rw [e,Nat.zero_add,stacked_one,pow_one]
      exact h
    rw [stacked,pow_succ']
    exact blend_close ((Equiv.sum_comp (stretch odd k) f).trans hf) (stacked_mass odd hf k)
      (fun x => h (stretch odd k x)) (ih (Nat.pos_of_ne_zero e))

end Sums

/-! ## Uniform binary shifts and endpoint cancellation -/

section Interval

variable {B : ℕ}

def spread (r : ZMod B) : ℕ → (ZMod B → ℝ) → ZMod B → ℝ
  | 0, f => f
  | k+1, f => mix ((2^k:ℕ) • r) (spread r k f)

theorem blend_spread [NeZero B] (r : ZMod B) (k : ℕ) (f g : ZMod B → ℝ) :
    blend f (spread r k g) = spread r k (blend f g) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [spread,blend_shift,ih,spread]

theorem stacked_mix [NeZero B] (odd : Odd B) (r : ZMod B) (f : ZMod B → ℝ) (k : ℕ) :
    stacked odd (mix r f) k = spread r k (stacked odd f k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [stacked,stretch_shift,ih,shift_blend,blend_spread,spread,stacked]

theorem endpoints (r : ZMod B) (k : ℕ) (f : ZMod B → ℝ) (x : ZMod B) :
    f x - f (x - (2^k:ℕ) • r) =
      2^k * (spread r k f x - spread r k f (x-r)) := by
  induction k generalizing x with
  | zero => simp [spread]
  | succ k ih =>
    let t := (2^k:ℕ) • r
    have e : x - (2^(k+1):ℕ) • r = x - t - t := by
      rw [pow_succ,mul_two,add_nsmul,sub_add_eq_sub_sub]
    rw [e,show f x - f (x-t-t) = (f x - f (x-t)) + (f (x-t) - f (x-t-t)) by ring]
    unfold t
    rw [ih x,ih (x - (2^k:ℕ) • r),spread,mix,mix,sub_right_comm x r,pow_succ]
    ring

theorem scaled_step {r : ZMod B} {k : ℕ} {f : ZMod B → ℝ} {D : ℝ}
    (h : close (spread r k f) D) (x : ZMod B) :
    |(B:ℝ)*f x - B*f (x - (2^k:ℕ) • r)| ≤ 2*2^k*D := by
  let g := spread r k f
  have e : (B:ℝ)*f x - B*f (x - (2^k:ℕ) • r) =
      (2:ℝ)^k * ((B*g x - 1) - (B*g (x-r) - 1)) := by
    rw [←mul_sub,endpoints,sub_sub_sub_cancel_right]
    unfold g
    ring
  rw [e,abs_mul,abs_of_pos (by positivity : (0:ℝ)<2^k)]
  refine (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
    (add_le_add (h x) (h (x-r)))) (by positivity : (0:ℝ)≤2^k)).trans_eq ?_
  ring

theorem walk {r : ZMod B} {f : ZMod B → ℝ} {D : ℝ}
    (h : ∀ x, |(B:ℝ)*f x - B*f (x - r)| ≤ D) (x : ZMod B) (n : ℕ) :
    |(B:ℝ)*f x - B*f (x - n • r)| ≤ n*D := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul,add_comm,sub_add_eq_sub_sub,Nat.cast_succ,add_mul,one_mul]
    refine (abs_sub_le _ (B*f (x-r)) _).trans ?_
    rw [add_comm ((n:ℝ)*D)]
    exact add_le_add (h x) (ih (x-r))

theorem orbit_step [NeZero B] (odd : Odd B) {r : ZMod B} {k : ℕ}
    {f : ZMod B → ℝ} {D : ℝ} (h : close (spread r k f) D) (x : ZMod B) (i : ℕ) :
    |(B:ℝ)*f x - B*f (x - i • r)| ≤ B*(2*2^k*D) := by
  let u := doubleInv B ^ k * (i:ZMod B)
  have ht : u.val • ((2^k:ℕ) • r) = i • r := by
    rw [nsmul_eq_mul,ZMod.natCast_zmod_val,nsmul_eq_mul,nsmul_eq_mul,
      Nat.cast_pow,Nat.cast_ofNat]
    unfold u
    rw [←mul_assoc,mul_right_comm _ (i:ZMod B) (2^k),
      mul_comm _ (2^k:ZMod B),←mul_pow,inverse_two odd,one_pow,one_mul]
  have pos : 0 ≤ D := (abs_nonneg _).trans (h 0)
  rw [←ht]
  exact (walk (scaled_step h) x u.val).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (ZMod.val_lt u).le) (by positivity))

end Interval

/-! ## Inverting a whole family of shifts at once -/

section Invert

variable {B : ℕ}

theorem spread_bound {r : ZMod B} {x : ZMod B} {f : ZMod B → ℝ} {D : ℝ}
    (h : ∀ i : ℕ, |(B:ℝ)*f x - B*f (x - i • r)| ≤ D) (k i : ℕ) :
    |(B:ℝ)*f x - B*spread r k f (x - i • r)| ≤ D := by
  induction k generalizing i with
  | zero => exact h i
  | succ k ih =>
    have a := abs_le.mp (ih i)
    have b := abs_le.mp (ih (i+2^k))
    rw [add_nsmul,sub_add_eq_sub_sub] at b
    rw [spread,mix,abs_le]
    constructor <;> linarith only [a.1,a.2,b.1,b.2]

def factor (B k : ℕ) : ℝ := 1 + B*(2*2^k:ℝ)

theorem factor_pos (B k : ℕ) : 0 < factor B k := by unfold factor;positivity

theorem undo_spread [NeZero B] (odd : Odd B) {r : ZMod B} {k : ℕ}
    {f : ZMod B → ℝ} {D : ℝ} (h : close (spread r k f) D) :
    close f (factor B k * D) := by
  intro x
  have a := spread_bound (orbit_step odd h x) k 0
  rw [zero_smul,sub_zero] at a
  refine (abs_sub_le _ (B*spread r k f x) _).trans ((add_le_add a (h x)).trans_eq ?_)
  unfold factor
  ring

theorem undo_mix [NeZero B] (odd : Odd B) {r : ZMod B} {k : ℕ}
    {f : ZMod B → ℝ} {D : ℝ} (h : close (stacked odd (mix r f) k) D) :
    close (stacked odd f k) (factor B k * D) := by
  rw [stacked_mix] at h
  exact undo_spread odd h

theorem undo_digits [NeZero B] (odd : Odd B) {A : Type} [Fintype A]
    (c : A → ZMod B) (p q : ℤ) (m k : ℕ) {D : ℝ}
    (h : close (stacked odd (probability (shifted c p q m)) k) D) :
    close (stacked odd (probability c) k) (((factor B k)^2)^m*D) := by
  induction m generalizing p q D with
  | zero =>
    rw [pow_zero,one_mul]
    rwa [shift_zero] at h
  | succ m ih =>
    rw [shift_step] at h
    rw [pow_succ,mul_assoc,show (factor B k)^2 * D =
      factor B k * (factor B k * D) by ring]
    exact ih _ _ (undo_mix odd (undo_mix odd h))

end Invert

/-! ## A missing residue survives the weighted sum of carries -/

section Support

variable {B : ℕ} [NeZero B]

def supported (f : ZMod B → ℝ) (R : ℕ) :=
  ∀ z, f z ≠ 0 → ∃ a : ℤ, |a| ≤ (R:ℤ) ∧ (a:ZMod B) = z

theorem support_stack (odd : Odd B) {f : ZMod B → ℝ} {R : ℕ}
    (h : supported f R) (k : ℕ) : supported (stacked odd f k) (2^k*R) := by
  induction k with
  | zero =>
    intro z hz
    refine ⟨0,by simp,?_⟩
    rw [Int.cast_zero]
    by_contra bad
    simp [stacked,Ne.symm bad] at hz
  | succ k ih =>
    intro z hz
    rw [stacked,blend] at hz
    obtain ⟨y,_,ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
    obtain ⟨a,ha,ea⟩ := h (stretch odd k y) (left_ne_zero_of_mul ne)
    obtain ⟨b,hb,eb⟩ := ih (z-y) (right_ne_zero_of_mul ne)
    refine ⟨2^k*a + b,?_,?_⟩
    · refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_of_pos (by positivity : (0:ℤ)<2^k)]
      push_cast at hb ⊢
      exact (add_le_add (mul_le_mul_of_nonneg_left ha (by positivity : (0:ℤ)≤2^k)) hb).trans_eq
        (by ring)
    push_cast
    rw [ea,eb]
    have cancel : (2:ZMod B)^k * stretch odd k y = y :=
      (stretch odd k).symm_apply_apply y
    rw [cancel,add_sub_cancel]

omit [NeZero B] in
theorem support_hole {f : ZMod B → ℝ} {R : ℕ} (h : supported f R) (large : 2*R+1 < B) :
    ∃ z, f z = 0 := by
  refine ⟨(((R:ℤ)+1:ℤ):ZMod B),?_⟩
  by_contra bad
  obtain ⟨a,ha,e⟩ := h _ bad
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at e
  rw [abs_le] at ha
  have := Int.le_of_dvd (show (0:ℤ)< (R:ℤ)+1-a by omega) e
  omega

end Support

theorem support_carry (p q : ℤ) (k m : ℕ) :
    supported (probability (projectedCarry p q k m)) (widthCost p q) := by
  intro z hz
  unfold probability at hz
  obtain ⟨x,_,ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
  refine ⟨carry p q x,abs_le.mpr (bounded_carry p q x),?_⟩
  change projectedCarry p q k m x = z
  by_contra bad
  simp [bad] at ne

/-! ## From the missing residue to a polynomial deficit -/

theorem amplified_deviation {B : ℕ} [NeZero B] (odd : Odd B) {A : Type}
    [Fintype A] [Nonempty A] (c : A → ZMod B) (p q : ℤ) {m : ℕ}
    (hm : 0 < m) (hole : ∃ x, stacked odd (probability c) m x = 0) :
    ∃ z, 1 / ((B:ℝ)*(factor B m)^2) ≤
      |probability (shifted c p q m) z - (B:ℝ)⁻¹| := by
  let f := probability (shifted c p q m)
  obtain ⟨z,_,top⟩ := Finset.exists_max_image Finset.univ
    (fun z => |f z - (B:ℝ)⁻¹|) Finset.univ_nonempty
  have pos : 0 < (B:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne B)
  let D := (B:ℝ)*|f z - (B:ℝ)⁻¹|
  have h : close f D := by
    intro y
    rw [show (B:ℝ)*f y - 1 = B*(f y - (B:ℝ)⁻¹) by
      rw [mul_sub,mul_inv_cancel₀ pos.ne'],abs_mul,abs_of_pos pos]
    exact mul_le_mul_of_nonneg_left (top y (Finset.mem_univ y)) pos.le
  have copies := stacked_close odd (prob_total (shifted c p q m)) h hm
  obtain ⟨x,hx⟩ := hole
  have back := undo_digits odd c p q m m copies x
  rw [hx,mul_zero,zero_sub,abs_neg,abs_one,←mul_pow,←show (1:ℝ)^m = 1 from one_pow _] at back
  have bound := le_of_pow_le_pow_left₀ hm.ne'
    (by unfold D;positivity : 0 ≤ (factor B m)^2 * D) back
  refine ⟨z,(div_le_iff₀ (by have := factor_pos B m;positivity :
    0 < (B:ℝ)*(factor B m)^2)).mpr (bound.trans_eq ?_)⟩
  unfold D f
  ring

def powerLoss (m : ℕ) : ℝ :=
  (1 / ((↑(3^m:ℕ):ℝ)*(factor (3^m) m)^2))^2 / (4 * Real.log 2)

theorem powerLoss_pos (m : ℕ) : 0 < powerLoss m := by
  unfold powerLoss
  have := log_two_pos
  have := factor_pos (3^m) m
  positivity

theorem power_drop (p q : ℤ) (k m : ℕ)
    (large : 2*(2^m*widthCost p q)+1 < 3^m) :
    residueCost p q (k+m) ≤ residueCost p q k + ((m:ℝ)*exponent - powerLoss m) := by
  have odd : Odd (3^m:ℕ) := (by decide : Odd (3:ℕ)).pow
  let c := projectedCarry p q k m
  have hole := support_hole (support_stack odd (support_carry p q k m) m) large
  have pos : 0 < m := by
    by_contra! bad
    rw [show m = 0 by omega,pow_zero,pow_zero] at large
    omega
  obtain ⟨z,h⟩ := amplified_deviation odd c p q pos hole
  refine (chunk_upper p q k m).trans (add_le_add le_rfl ?_)
  have d := deficit (shifted c p q m) z
    (show 0 ≤ 1 / ((↑(3^m:ℕ):ℝ)*(factor (3^m) m)^2) by positivity)
    (by rw [ZMod.card];exact h)
  rw [ZMod.card,logSize,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,mul_div_assoc] at d
  unfold powerLoss exponent
  push_cast
  exact d

/-! ## Choosing a block from the coefficient height -/

def height (p q : ℤ) := (↑(2*widthCost p q+1:ℕ):ℝ)

theorem height_one (p q : ℤ) : 1 ≤ height p q := by
  unfold height
  exact_mod_cast Nat.le_add_left 1 _

theorem choose_length (p q : ℤ) :
    ∃ m : ℕ, 0 < m ∧ 2*(2^m*widthCost p q)+1 < 3^m ∧
      (3/2:ℝ)^m ≤ 3/2*height p q := by
  have h := pow_unbounded_of_one_lt (height p q) (by norm_num : (1:ℝ)<3/2)
  let m := Nat.find h
  have lo : height p q < (3/2:ℝ)^m := Nat.find_spec h
  have pos : 0 < m := by
    by_contra! bad
    rw [show m = 0 by omega,pow_zero] at lo
    exact (height_one p q).not_gt lo
  refine ⟨m,pos,?_,?_⟩
  · rw [div_pow,lt_div_iff₀ (by positivity)] at lo
    have h' : (2*widthCost p q+1)*2^m < 3^m := by
      unfold height at lo
      exact_mod_cast lo
    have : 1 ≤ (2:ℕ)^m := Nat.one_le_pow _ _ (by decide)
    rw [add_mul,one_mul,mul_assoc,mul_comm (widthCost p q)] at h'
    omega
  have prev : (3/2:ℝ)^(m-1) ≤ height p q :=
    le_of_not_gt (Nat.find_min h (show m-1 < m by omega))
  rw [← Nat.sub_add_cancel pos,pow_succ']
  exact mul_le_mul_of_nonneg_left prev (by norm_num)

theorem size_bound (m : ℕ) : (m:ℝ) ≤ 2 * (3/2:ℝ)^m - 2 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have h : 1 ≤ (3/2:ℝ)^m := one_le_pow₀ (by norm_num)
    rw [Nat.cast_succ,pow_succ]
    linarith

def penalty (m : ℕ) : ℝ := (↑(3^m:ℕ):ℝ)*(factor (3^m) m)^2

theorem penalty_pos (m : ℕ) : 0 < penalty m := by
  have := factor_pos (3^m) m
  unfold penalty
  positivity

theorem penalty_bound (m : ℕ) : penalty m ≤ 9*((3/2:ℝ)^m)^12 := by
  have cap : factor (3^m) m ≤ 3*(6:ℝ)^m := by
    have h : 1 ≤ (6:ℝ)^m := one_le_pow₀ (by norm_num)
    unfold factor
    push_cast
    rw [mul_left_comm _ (2:ℝ),←mul_pow,show (3:ℝ)*2 = 6 by norm_num]
    linarith
  unfold penalty
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (factor_pos _ _).le cap 2)
    (Nat.cast_nonneg _)).trans ?_
  push_cast
  calc
    _ = 9*((3:ℝ)*6^2)^m := by rw [mul_pow,mul_pow,←pow_mul,mul_comm m 2,pow_mul];ring
    _ ≤ 9*((3/2:ℝ)^12)^m := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by norm_num)
    _ = _ := by rw [←pow_mul,←pow_mul,mul_comm 12 m]

/-! ## A coefficient-only bound on the dimension gap and on recovery -/

/-- The same number controls the reciprocal gap and the time to
permanently recover the limiting minimizer. -/
def scaleTime (m : ℕ) := 4*(m:ℝ)*(penalty m)^2

def polynomial (H : ℝ) : ℝ := 972*H*(3/2*H)^24

theorem time_bound {p q : ℤ} {m : ℕ} (short : (3/2:ℝ)^m ≤ 3/2*height p q) :
    scaleTime m ≤ polynomial (height p q) := by
  have a : (m:ℝ) ≤ 3*height p q := by linarith only [size_bound m,short]
  have b : penalty m ≤ 9*(3/2*height p q)^12 :=
    (penalty_bound m).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) short _) (by norm_num))
  have hp := height_one p q
  refine (mul_le_mul (mul_le_mul_of_nonneg_left a (by norm_num : (0:ℝ)≤4))
    (pow_le_pow_left₀ (penalty_pos m).le b 2) (sq_nonneg _) (by positivity)).trans_eq ?_
  unfold polynomial
  ring

theorem scaleTime_pos {m : ℕ} (hm : 0 < m) : 0 < scaleTime m := by
  have := penalty_pos m
  unfold scaleTime
  positivity

theorem loss_identity {m : ℕ} (hm : 0 < m) :
    powerLoss m / m / exponent = 1 / (scaleTime m * Real.log 3) := by
  have hp := penalty_pos m
  have hl := log_two_pos
  have ht : 0 < Real.log 3 := Real.log_pos (by norm_num)
  change (1/penalty m)^2/(4*Real.log 2) / m / exponent = _
  unfold exponent scaleTime
  field_simp

theorem height_gap {p q : ℤ} (nz : p ≠ 0 ∨ q ≠ 0) :
    projected third bias source (kernel p q) ≤
      1 - 1 / (polynomial (height p q) * Real.log 3) := by
  obtain ⟨m,pos,big,short⟩ := choose_length p q
  have bound := upper_gap nz pos (loss:=powerLoss m) (fun k => power_drop p q k m big)
  rw [loss_identity pos] at bound
  have ht : 0 < Real.log 3 := Real.log_pos (by norm_num)
  exact bound.trans (sub_le_sub_left
    (one_div_le_one_div_of_le (mul_pos (scaleTime_pos pos) ht)
      (mul_le_mul_of_nonneg_right (time_bound short) ht.le)) 1)

theorem loss_allowance (p q : ℤ) (m : ℕ) :
    (m:ℝ) * allowance p q = scaleTime m * Real.log (height p q) * powerLoss m := by
  have hp := penalty_pos m
  have hl := log_two_pos
  change (m:ℝ) * (Real.log (height p q) / Real.log 2) =
    scaleTime m * Real.log (height p q) * ((1/penalty m)^2 / (4*Real.log 2))
  unfold scaleTime
  field_simp

/-- For a nonzero integer normal of height H = 2 (|p| + |q|) + 1,
every length beyond 972 H (3H/2)^24 log H selects the exact limiting
minimizer, strictly. The estimate is sufficient and need not be sharp. -/
theorem polynomial_recovery {p q : ℤ} (nz : p ≠ 0 ∨ q ≠ 0) {n : ℕ}
    (enough : polynomial (height p q) * Real.log (height p q) < n) :
    let V := kernel p q
    trial source third bias V n V < 1 ∧
      (∀ X, best source third bias V (projected third bias source V) X ↔ X = V) ∧
      ∀ X, V ≤ X → (average third (trial source third bias V n) X =
        optimum source third bias V n ↔ X = V) := by
  obtain ⟨m,pos,big,short⟩ := choose_length p q
  have lo := Real.log_nonneg (height_one p q)
  have e := (mul_le_mul_of_nonneg_right (time_bound short) lo).trans_lt enough
  have hn : 0 < n := by
    exact_mod_cast (mul_nonneg (scaleTime_pos pos).le lo).trans_lt e
  apply recovery nz pos (loss:=powerLoss m) (fun k => power_drop p q k m big) hn
  rw [loss_allowance]
  exact mul_lt_mul_of_pos_right e (powerLoss_pos m)

namespace Spectrum

/-! ## Unit phases and the length of a chord -/

def phase3 (n : ℕ) (z : ℤ) : ℂ :=
  Complex.exp (Complex.I * ((2 * Real.pi * (z:ℝ) / (3:ℝ)^n : ℝ):ℂ))

theorem phase_norm (n : ℕ) (z : ℤ) : ‖phase3 n z‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

theorem phase_add (n : ℕ) (x y : ℤ) :
    phase3 n (x+y) = phase3 n x * phase3 n y := by
  unfold phase3
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

theorem phase_unit (n : ℕ) (z : ℤ) : phase3 n (3^n*z) = 1 := by
  refine Eq.trans ?_ (Complex.exp_int_mul_two_pi_mul_I z)
  unfold phase3
  push_cast
  congr 1
  field_simp

theorem phase_mod {n : ℕ} {x y : ℤ} (h : x ≡ y [ZMOD 3^n]) :
    phase3 n x = phase3 n y := by
  obtain ⟨t,e⟩ := Int.modEq_iff_dvd.mp h
  rw [sub_eq_iff_eq_add'.mp e,phase_add,phase_unit,mul_one]

theorem phase_scale (n m : ℕ) (z : ℤ) : phase3 (n+m) (3^m*z) = phase3 n z := by
  unfold phase3
  push_cast
  congr 1
  rw [pow_add]
  field_simp

theorem close_arc (n : ℕ) (z : ℤ) :
    ‖phase3 n z - 1‖ ≤ 8 * |(z:ℝ)| / 3^n := by
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (by positivity : (0:ℝ)<3^n),
    abs_mul,abs_of_pos (show 0 < 2*Real.pi by positivity)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by linarith [Real.pi_lt_four] : 2*Real.pi ≤ 8) (abs_nonneg _)) (by positivity)

theorem short_chord (n : ℕ) (z : ℤ) (ne : ¬ (3:ℤ)^n ∣ z) :
    4 / (3:ℝ)^n ≤ ‖phase3 n z - 1‖ := by
  let d := z.bmod (3^n)
  have eq : d + (3:ℤ)^n * z.bdiv (3^n) = z := by
    simpa using Int.bmod_add_bdiv z (3^n)
  have nz : d ≠ 0 := by
    rintro e
    rw [e,zero_add] at eq
    exact ne ⟨_,eq.symm⟩
  have h : phase3 n z = phase3 n d := by
    rw [←eq,phase_add,phase_unit,mul_one]
  have pos : 0 < (3:ℕ)^n := by positivity
  have small : 2 * |(d:ℝ)| ≤ (3:ℝ)^n := by
    have a := Int.le_bmod (x:=z) pos
    have b := Int.bmod_lt (x:=z) pos
    have t : 2 * |d| ≤ (↑(3^n:ℕ):ℤ) := by
      rcases le_total d 0 with hd|hd
      · rw [abs_of_nonpos hd];unfold d at *;omega
      rw [abs_of_nonneg hd];unfold d at *;omega
    exact_mod_cast t
  have large : (1:ℝ) ≤ |(d:ℝ)| := by
    exact_mod_cast (show (1:ℤ) ≤ |d| by have := abs_pos.mpr nz;omega)
  have pi := Real.pi_pos
  have scale : |2 * Real.pi * (d:ℝ) / (3:ℝ)^n / 2| =
      Real.pi * |(d:ℝ)| / 3^n := by
    rw [abs_div,abs_div,abs_mul,abs_of_pos (by positivity : (0:ℝ)<2*Real.pi),
      abs_of_pos (by positivity : (0:ℝ)<3^n),abs_of_pos (by norm_num : (0:ℝ)<2)]
    ring
  have edge : |2 * Real.pi * (d:ℝ) / (3:ℝ)^n / 2| ≤ Real.pi / 2 := by
    rw [scale,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_left small pi.le]
  have u := Real.mul_abs_le_abs_sin edge
  rw [scale] at u
  rw [h,phase3,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left u (by norm_num : (0:ℝ) ≤ 2))
  field_simp
  linarith

/-! ## Entropy cost of a nonzero Fourier coefficient -/

private theorem tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ok : 0 < x → 0 < y)
    (t : ℝ) :
    x - y + t*|x-y| - ((x+y)/2)*t^2 ≤ x * (Real.log x - Real.log y) := by
  rcases hx.eq_or_lt with e|p
  · subst x
    rw [zero_sub,abs_neg,abs_of_nonneg hy]
    linarith only [hy,mul_nonneg hy (sq_nonneg (t-1))]
  let m := (x+y)/2
  have pm : 0 < m := by dsimp [m];positivity
  have a := mul_le_mul_of_nonneg_left (compare_log p pm) pm.le
  have b := mul_le_mul_of_nonneg_left (compare_log pm (ok p)) p.le
  have e : m*(x-m)+x*(m-y) = m*(x-y)+(x-y)^2/4 := by unfold m; ring
  have u := sq_nonneg (|x-y|/2-m*t)
  rw [sub_sq,div_pow,sq_abs] at u
  apply le_of_mul_le_mul_left _ pm
  change m*(x-y+t*|x-y|-m*t^2) ≤ _
  linarith only [a,b,e,u]

section Entropy

variable {A B : Type} [Fintype A] [Fintype B]

theorem expectation (f : A → B) (g : B → ℝ) :
    ∑ y, probability f y * g y = ∑ x, (Fintype.card A : ℝ)⁻¹ * g (f x) := by
  simp only [probability,Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  simp

theorem expectation_complex (f : A → B) (g : B → ℂ) :
    ∑ y, (probability f y:ℂ) * g y = ∑ x, (Fintype.card A : ℂ)⁻¹ * g (f x) := by
  unfold probability
  simp only [Complex.ofReal_sum,apply_ite Complex.ofReal,Complex.ofReal_zero,
    Complex.ofReal_inv,Complex.ofReal_natCast,Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  simp

theorem variation (f : A → B) (Q : B → ℝ) (g : B → ℂ) (unit : ∀ y, ‖g y‖ = 1)
    (center : ∑ y, (Q y:ℂ) * g y = 0) :
    ‖∑ x, (Fintype.card A : ℂ)⁻¹ * g (f x)‖ ≤ ∑ y, |probability f y - Q y| := by
  rw [←expectation_complex,← sub_zero (∑ y, (probability f y:ℂ) * g y),←center,
    ←Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans_eq ?_
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [←sub_mul,←Complex.ofReal_sub,norm_mul,unit,mul_one,Complex.norm_real,Real.norm_eq_abs]

theorem tv_loss [Nonempty A] (f : A → B) (Q : B → ℝ) (nonneg : ∀ y, 0 ≤ Q y)
    (positive : ∀ y, 0 < probability f y → 0 < Q y) (total : ∑ y, Q y = 1)
    {D : ℝ} (pd : 0 ≤ D) (gap : D ≤ ∑ y, |probability f y - Q y|) :
    info f + D^2 / (4*Real.log 2) ≤ ∑ y, probability f y * CutOverlaps.bits (Q y) := by
  have each (y : B) :
      probability f y * CutOverlaps.bits (probability f y) +
        ((probability f y - Q y) + (D/2)*|probability f y-Q y| -
        ((probability f y+Q y)/2)*(D/2)^2) / Real.log 2 ≤
      probability f y * CutOverlaps.bits (Q y) := by
    have h := tangent (prob_nonnegative f y) (nonneg y) (positive y) (D/2)
    unfold CutOverlaps.bits
    have := log_two_pos
    field_simp
    linarith only [h]
  have e := Finset.sum_le_sum (s:=Finset.univ) (fun y _ => each y)
  rw [Finset.sum_add_distrib,←prob_sum,←Finset.sum_div,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.sum_mul,
    ←Finset.sum_div,Finset.sum_add_distrib,prob_total,total] at e
  refine le_trans (add_le_add le_rfl ?_) e
  rw [div_mul_eq_div_div]
  exact div_le_div_of_nonneg_right (by nlinarith only [mul_le_mul_of_nonneg_left gap pd])
    log_two_pos.le

end Entropy

/-! ## The transform of two independent rows of digits -/

def sample (p q k : ℤ) (n d : ℕ) :=
  ∑ w : Word Digit n, (Fintype.card (Word Digit n):ℂ)⁻¹ * phase3 d (k * label p q w)

def coeff (p q k : ℤ) (n : ℕ) := sample p q k n n

def coin (n : ℕ) (z : ℤ) := ‖(1 + phase3 n z) / 2‖

theorem split_sample (p q k : ℤ) (n m : ℕ) :
    coeff p q k (n+m) = sample p q k n (n+m) * coeff p q k m := by
  unfold coeff sample
  rw [Fintype.card_congr (cutWord n m),Fintype.card_prod,Nat.cast_mul,mul_inv,
    Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (cutWord n m) _ _ fun w => ?_
  have scaled (z : ℤ) : phase3 (n+m) (3^n*z) = phase3 m z := by
    rw [Nat.add_comm n m,phase_scale]
  rw [paste_cost p q n m w,mul_add,mul_left_comm k (3^n),phase_add,scaled]
  ring

theorem csum_four (h : Digit → ℂ) :
    ∑ a, h a = h ![0,0] + h ![0,1] + (h ![1,0] + h ![1,1]) := by
  rw [← (finTwoArrowEquiv Bit).symm.sum_comp h, Fintype.sum_prod_type]
  simp only [Bit,Fin.sum_univ_two]
  rfl

theorem first_coin (p q k : ℤ) (m : ℕ) :
    sample p q k 1 m = (1 + phase3 m (k*p))/2 * ((1 + phase3 m (k*q))/2) := by
  let e : Digit ≃ Word Digit 1 := (Equiv.funUnique (Fin 1) Digit).symm
  have read (d : Digit) : label p q (e d) = p*(d 0).val + q*(d 1).val := by
    change p*val3 (fun _ : Fin 1 => d 0) + q*val3 (fun _ : Fin 1 => d 1) = _
    simp [val3]
  have size : Fintype.card Digit = 4 := by simp [Digit,Bit]
  unfold sample
  rw [←e.sum_comp,←Fintype.card_congr e,size,csum_four]
  have zero : phase3 m 0 = 1 := by simp [phase3]
  norm_num [read,Bit,zero,mul_add,phase_add]
  ring

theorem coeff_step (p q k : ℤ) (n : ℕ) :
    ‖coeff p q k (n+1)‖ = coin (n+1) (k*p) * coin (n+1) (k*q) * ‖coeff p q k n‖ := by
  rw [Nat.add_comm n 1,split_sample,first_coin,norm_mul,norm_mul]
  rfl

theorem sample_bound (p q k : ℤ) (n d : ℕ) : ‖sample p q k n d‖ ≤ 1 := by
  refine (norm_sum_le _ _).trans_eq ?_
  simp [phase_norm]

theorem coeff_decreases (p q k : ℤ) : Antitone (fun n => ‖coeff p q k n‖) := by
  intro m n le
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le le
  dsimp only
  rw [Nat.add_comm m t,split_sample,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (sample_bound _ _ _ _ _)

theorem tail_small {p q k : ℤ} {m : ℕ}
    (h : 16*|k| * (widthCost p q:ℤ) ≤ 3^m) (n : ℕ) :
    1/2 ≤ ‖sample p q k n (n+m)‖ := by
  let weight := (Fintype.card (Word Digit n):ℂ)⁻¹
  have total : ∑ _ : Word Digit n, weight = 1 := by simp [weight]
  have point (w : Word Digit n) : ‖phase3 (n+m) (k*label p q w) - 1‖ ≤ 1/2 := by
    apply (close_arc _ _).trans
    rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
    have t := (mul_le_mul_of_nonneg_left (magnitude p q w)
      (show (0:ℤ) ≤ 16*|k| by positivity)).trans_eq
      (show 16*|k| * ((widthCost p q:ℤ)*3^n) = 16*|k| * (widthCost p q:ℤ)*3^n by ring)
    have a := t.trans (mul_le_mul_of_nonneg_right h (by positivity : (0:ℤ) ≤ 3^n))
    rw [mul_assoc 16,←abs_mul] at a
    rw [pow_add,mul_comm (3^n:ℝ)]
    have b : 16*|(↑(k*label p q w):ℝ)| ≤ 3^m*3^n := by exact_mod_cast a
    linarith only [b]
  have one : ‖sample p q k n (n+m) - 1‖ ≤ 1/2 := by
    unfold sample
    rw [←total,←Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum (g:=fun _ => ‖weight‖*(1/2)) ?_).trans_eq ?_
    · intro w _
      change ‖weight * phase3 _ _ - weight‖ ≤ _
      rw [←mul_sub_one,norm_mul]
      exact mul_le_mul_of_nonneg_left (point _) (norm_nonneg _)
    rw [←Finset.sum_mul]
    simp [weight]
  have low := norm_sub_norm_le (1:ℂ) (sample p q k n (n+m))
  rw [norm_one,norm_sub_rev] at low
  linarith only [low,one]

theorem all_lengths {p q k : ℤ} {m : ℕ}
    (h : 16*|k| * (widthCost p q:ℤ) ≤ 3^m) (n : ℕ) :
    ‖coeff p q k m‖ / 2 ≤ ‖coeff p q k n‖ := by
  rcases le_total n m with a|a
  · exact (half_le_self (norm_nonneg _)).trans (coeff_decreases p q k a)
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le a
  rw [Nat.add_comm m t,split_sample,norm_mul,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right (by simpa using tail_small h t) (norm_nonneg _)

/-! ## Resampling just the highest digit -/

theorem fresh_digit {A B : Type} [Fintype A] [Fintype B] [Nonempty A]
    (f : A → B × Fin 3) (g : B × Fin 3 → ℂ)
    (unit : ∀ x, ‖g x‖ = 1) (center : ∀ y, ∑ j, g (y,j) = 0)
    {D : ℝ} (pd : 0 ≤ D) (gap : D ≤ ‖∑ x, (Fintype.card A : ℂ)⁻¹ * g (f x)‖) :
    info f ≤ info (Prod.fst ∘ f) + (exponent - D^2 / (4*Real.log 2)) := by
  let low := Prod.fst ∘ f
  let Q := fun x : B × Fin 3 => probability low x.1 / 3
  have total : ∑ x, Q x = 1 := by
    rw [Fintype.sum_prod_type]
    simp [Q]
    simpa only [←Finset.mul_sum,←Finset.sum_div,prob_total] using (by norm_num : (3:ℝ)*(1/3) = 1)
  have nonnegative (x : B × Fin 3) : 0 ≤ Q x :=
    div_nonneg (prob_nonnegative _ _) (by norm_num)
  have positive (y : B × Fin 3) (h : 0 < probability f y) : 0 < Q y := by
    apply div_pos _ (by norm_num)
    refine h.trans_le (Finset.sum_le_sum fun x _ => ?_)
    by_cases he : f x = y
    · simp [low,he]
    simp only [if_neg he]
    split <;> positivity
  have vanish : ∑ x, (Q x:ℂ)*g x = 0 := by
    rw [Fintype.sum_prod_type]
    simp only [Q,← Finset.mul_sum,center,mul_zero,Finset.sum_const_zero]
  have a := tv_loss f Q nonnegative positive total pd
    (gap.trans (variation f Q g unit vanish))
  have cost : ∑ y, probability f y * CutOverlaps.bits (Q y) = info low + exponent := by
    rw [expectation,prob_sum,expectation]
    have e (x : A) : CutOverlaps.bits (Q (f x)) =
        CutOverlaps.bits (probability low (low x)) + exponent := by
      have pos : 0 < probability low (low x) :=
        Finset.sum_pos' (fun _ _ => by split <;> positivity) ⟨x,Finset.mem_univ _,by simp [Fintype.card_pos]⟩
      change CutOverlaps.bits (probability low (low x) / 3) = _
      unfold CutOverlaps.bits exponent
      rw [Real.log_div pos.ne' (by norm_num)]
      ring
    simp only [e,mul_add,Finset.sum_add_distrib]
    simp
  rw [cost] at a
  change info f ≤ info low + _
  linarith only [a]

def pair3 (n : ℕ) (z : ℤ) : ZMod (3^n) × Fin 3 :=
  ((z:ZMod (3^n)),⟨((z / 3^n)%3).toNat,by omega⟩)

def whole (n : ℕ) (x : ZMod (3^n) × Fin 3) : ℤ := x.1.val + (3:ℤ)^n*x.2.val

theorem whole_value (n : ℕ) (z : ℤ) : whole n (pair3 n z) ≡ z [ZMOD 3^(n+1)] := by
  unfold whole pair3
  simp only [ZMod.val_intCast,Nat.cast_pow,Nat.cast_ofNat,
    Int.toNat_of_nonneg (by omega : (0:ℤ) ≤ (z / 3^n)%3)]
  rw [Int.modEq_iff_dvd,pow_succ]
  have h := Int.emod_add_mul_ediv z (3^n)
  have v := Int.emod_add_mul_ediv (z / 3^n) 3
  exact ⟨z / 3^n / 3,by linear_combination -h - (3:ℤ)^n * v⟩

def observer (n : ℕ) (k : ℤ) (x : ZMod (3^n) × Fin 3) :=
  phase3 (n+1) (k*whole n x)

theorem three_cancel (k : ℤ) (hk : ¬3 ∣ k) :
    1 + phase3 1 k + phase3 1 (k+k) = 0 := by
  let z := phase3 1 k
  have nz : z - 1 ≠ 0 := by
    have h := short_chord 1 k (by simpa using hk)
    exact norm_pos_iff.mp ((show 0 < (4:ℝ)/3^1 by norm_num).trans_le h)
  have cube : z^3 = 1 := by
    change phase3 1 k ^ 3 = _
    rw [pow_succ,sq,←phase_add,←phase_add,show k+k+k = 3^1*k by ring,phase_unit]
  rw [phase_add]
  apply (mul_eq_zero.mp (show (z-1)*(1+z+z*z) = 0 by linear_combination cube)).resolve_left nz

theorem centered (n : ℕ) (k : ℤ) (hk : ¬3 ∣ k) (y : ZMod (3^n)) :
    ∑ j, observer n k (y,j) = 0 := by
  have term (j : Fin 3) : observer n k (y,j) =
      phase3 (n+1) (k*y.val) * phase3 1 (k*j.val) := by
    rw [observer,whole,mul_add,mul_left_comm k (3^n),phase_add,Nat.add_comm n 1,phase_scale]
  simp only [term,←Finset.mul_sum]
  have h : ∑ j : Fin 3, phase3 1 (k*j.val) = 0 := by
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
    have zero : phase3 1 0 = 1 := by simp [phase3]
    norm_num [zero,mul_two,←add_assoc]
    exact three_cancel k hk
  rw [h,mul_zero]

theorem digit_loss (p q k : ℤ) (hk : ¬3 ∣ k) (n : ℕ)
    {D : ℝ} (pd : 0 ≤ D) (gap : D ≤ ‖coeff p q k (n+1)‖) :
    residueCost p q (n+1) ≤ residueCost p q n + (exponent - D^2 / (4*Real.log 2)) := by
  let f := fun w : Word Digit (n+1) => pair3 n (label p q w)
  have e (w : Word Digit (n+1)) :
      observer n k (f w) = phase3 (n+1) (k*label p q w) :=
    phase_mod ((whole_value n _).mul_left k)
  have c := fresh_digit f (observer n k) (fun _ => phase_norm _ _) (centered n k hk) pd
    (by simp only [e];exact gap)
  have low : info (Prod.fst ∘ f) = residueCost p q n := by
    rw [←low_cost p q n 1]
    refine transport (Equiv.refl _) _ _ fun x y => ?_
    change (label p q x:ZMod (3^n)) = (label p q y:ZMod (3^n)) ↔ _
    rw [ZMod.intCast_eq_intCast_iff,Nat.cast_pow,Nat.cast_ofNat]
    rfl
  rw [low] at c
  refine le_trans ?_ c
  apply recover
  intro x y eq
  change label p q x ≡ label p q y [ZMOD 3^(n+1)]
  apply (whole_value n (label p q x)).symm.trans
  change whole n (f x) ≡ _ [ZMOD 3^(n+1)]
  rw [eq]
  exact whole_value _ _

/-! ## Doubling the frequency without paying for small denominators twice -/

theorem doubled (n : ℕ) (z : ℤ) (L : ℕ) :
    ‖phase3 n (2^L*z) - 1‖ =
      ‖phase3 n z - 1‖ * 2^L * ∏ i ∈ Finset.range L, coin n (2^i*z) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [pow_succ',mul_assoc 2,two_mul,phase_add,
      show phase3 n (2^L*z) * phase3 n (2^L*z) - 1 =
        (phase3 n (2^L*z) - 1)*(1+phase3 n (2^L*z)) by ring,
      norm_mul,ih,Finset.prod_range_succ,pow_succ]
    unfold coin
    rw [norm_div,Complex.norm_ofNat]
    ring

theorem coin_bound (n : ℕ) (c : ℤ) (L s : ℕ)
    (cap : s = n ∨ 16*|c| ≤ (3:ℤ)^s) :
    1 ≤ ((2:ℝ)^L * 3^s) * ∏ i ∈ Finset.range L, coin n (2^i*c) := by
  by_cases zero : (3:ℤ)^n ∣ c
  · obtain ⟨u,rfl⟩ := zero
    have term (i : ℕ) : coin n (2^i*(3^n*u)) = 1 := by
      rw [coin,mul_left_comm,phase_unit]
      norm_num
    simp only [term,Finset.prod_const_one,mul_one]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
  have cop : IsCoprime (3:ℤ) 2 := ⟨1,-1,by norm_num⟩
  have ne : ¬ (3:ℤ)^n ∣ 2^L*c :=
    fun h => zero (cop.pow_left.pow_right.dvd_of_dvd_mul_left h)
  have upper : ‖phase3 n c - 1‖ ≤ 4 / (3:ℝ)^n * 3^s := by
    rcases cap with rfl|small
    · rw [div_mul_cancel₀ _ (by positivity)]
      exact (norm_sub_le _ _).trans (by rw [phase_norm,norm_one];norm_num)
    apply (close_arc n c).trans
    rw [div_mul_eq_mul_div]
    have h : 16*|(c:ℝ)| ≤ (3:ℝ)^s := by exact_mod_cast small
    exact div_le_div_of_nonneg_right (by linarith [abs_nonneg (c:ℝ)]) (by positivity)
  have h := short_chord n _ ne
  rw [doubled] at h
  have a : 0 ≤ ∏ i ∈ Finset.range L, coin n (2^i*c) :=
    Finset.prod_nonneg fun i _ => norm_nonneg _
  apply le_of_mul_le_mul_left _ (show 0 < 4 / (3:ℝ)^n by positivity)
  rw [mul_one]
  exact h.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right upper (by positivity : (0:ℝ)≤2^L)) a).trans_eq (by ring))

def batch (p q : ℤ) (L n : ℕ) := ∏ i ∈ Finset.range L, ‖coeff p q (2^i) n‖

theorem batch_pos (p q : ℤ) (L n : ℕ) : 0 ≤ batch p q L n :=
  Finset.prod_nonneg fun _ _ => norm_nonneg _

theorem batch_step (p q : ℤ) (n L s : ℕ)
    (cap : s = n+1 ∨ 16*(widthCost p q:ℤ) ≤ 3^s) :
    batch p q L n ≤ ((2:ℝ)^L * 3^s)^2 * batch p q L (n+1) := by
  have sum : (widthCost p q:ℤ) = |p| + |q| := by simp [widthCost]
  have a := coin_bound (n+1) p L s (cap.imp_right (by intro h;rw [sum] at h;linarith [abs_nonneg q]))
  have b := coin_bound (n+1) q L s (cap.imp_right (by intro h;rw [sum] at h;linarith [abs_nonneg p]))
  refine (le_mul_of_one_le_left (batch_pos p q L n)
    (one_le_mul_of_one_le_of_one_le a b)).trans_eq ?_
  unfold batch
  simp only [coeff_step,Finset.prod_mul_distrib]
  ring

theorem batch_initial (p q : ℤ) (L n : ℕ) :
    1 ≤ ((2:ℝ)^L)^(2*n) * 3^(n*(n+1)) * batch p q L n := by
  induction n with
  | zero =>
    have h (k : ℤ) : coeff p q k 0 = 1 := by simp [coeff,sample,label,val3,phase3]
    simp [batch,h]
  | succ n ih =>
    refine ih.trans ((mul_le_mul_of_nonneg_left (batch_step p q n L (n+1) (Or.inl rfl))
      (by positivity : 0 ≤ ((2:ℝ)^L)^(2*n) * 3^(n*(n+1)))).trans_eq ?_)
    rw [show 2*(n+1) = 2*n+2 by ring,
      show (n+1)*(n+1+1) = n*(n+1)+(n+1)*2 by ring,pow_add (2^L:ℝ) (2*n) 2,pow_add (3:ℝ) (n*(n+1)) ((n+1)*2),
      pow_mul (3:ℝ) (n+1) 2]
    ring

theorem batch_final (p q : ℤ) (L u : ℕ)
    (cap : 16*(widthCost p q:ℤ) ≤ 3^u) (n : ℕ) :
    1 ≤ ((2:ℝ)^L)^(2*(u+n)) * 3^(u*(u+1)+u*2*n) * batch p q L (u+n) := by
  induction n with
  | zero => simpa using batch_initial p q L u
  | succ n ih =>
    refine ih.trans ((mul_le_mul_of_nonneg_left (batch_step p q (u+n) L u (Or.inr cap))
      (by positivity : 0 ≤ ((2:ℝ)^L)^(2*(u+n)) * 3^(u*(u+1)+u*2*n))).trans_eq ?_)
    rw [← Nat.add_assoc u n 1,show 2*(u+n+1) = 2*(u+n)+2 by ring,
      show u*(u+1)+u*2*(n+1) = (u*(u+1)+u*2*n)+u*2 by ring,pow_add (2^L:ℝ) (2*(u+n)) 2,
      pow_add (3:ℝ) (u*(u+1)+u*2*n) (u*2),pow_mul (3:ℝ) u 2]
    ring

/-! ## One frequency works at every length -/

theorem batch_bound (p q : ℤ) (L r : ℕ)
    (cap : 16*(widthCost p q:ℤ) ≤ 3^(3*r)) (size : (3:ℝ)^(2*r) ≤ 2^L) :
    1 ≤ ((2:ℝ)^(41*r+3))^L * batch p q L (5*r)^2 := by
  have b := batch_final p q L (3*r) cap (2*r)
  rw [show 3*r+2*r = 5*r by ring] at b
  have c := pow_le_pow_left₀ (by norm_num) b 2
  rw [one_pow,mul_pow,mul_pow,←pow_mul (2^L:ℝ) _ 2,←pow_mul (3:ℝ) _ 2,
    show (3*r*(3*r+1)+3*r*2*(2*r))*2 = 2*r*(21*r+3) by ring,
    pow_mul (3:ℝ) (2*r) (21*r+3)] at c
  have d := pow_le_pow_left₀ (by positivity) size (21*r+3)
  have e := mul_le_mul_of_nonneg_left d (by positivity : (0:ℝ) ≤ (2^L:ℝ)^(2*(5*r)*2))
  refine c.trans ((mul_le_mul_of_nonneg_right e (sq_nonneg _)).trans_eq ?_)
  rw [←pow_add,←pow_mul,←pow_mul]
  congr 2
  ring

theorem pick_frequency (p q : ℤ) (r : ℕ)
    (cap : 16*(widthCost p q:ℤ) ≤ 3^(3*r)) :
    ∃ k : ℤ, ¬3 ∣ k ∧ ∀ n, 1 ≤ (2:ℝ)^(41*r+5)*‖coeff p q k n‖^2 := by
  have ex := pow_unbounded_of_one_lt ((3:ℝ)^(2*r)) (by norm_num : (1:ℝ)<2)
  let L := Nat.find ex
  have size : (3:ℝ)^(2*r) < 2^L := Nat.find_spec ex
  have pos : 0 < L := by
    by_contra! bad
    rw [show L = 0 by omega,pow_zero] at size
    exact size.not_ge (one_le_pow₀ (by norm_num))
  obtain ⟨i,hi,top⟩ := Finset.exists_max_image (Finset.range L)
    (fun i => ‖coeff p q (2^i) (5*r)‖) (Finset.nonempty_range_iff.mpr pos.ne')
  let k : ℤ := 2^i
  have h : batch p q L (5*r) ≤ ‖coeff p q k (5*r)‖^L := by
    simpa only [Finset.prod_const,Finset.card_range] using
      (Finset.prod_le_prod (s:=Finset.range L)
        (f:=fun j => ‖coeff p q (2^j) (5*r)‖)
        (g:=fun _ => ‖coeff p q k (5*r)‖) (fun _ _ => norm_nonneg _) top)
  have raw := (batch_bound p q L r cap size.le).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (batch_pos _ _ _ _) h 2) (by positivity))
  have lower : 1 ≤ (2:ℝ)^(41*r+3)*‖coeff p q k (5*r)‖^2 := by
    apply le_of_pow_le_pow_left₀ pos.ne' (by positivity)
    rw [one_pow,mul_pow,←pow_mul _ 2 L,mul_comm 2 L,pow_mul _ L 2]
    exact raw
  have cop : IsCoprime (3:ℤ) 2 := ⟨1,-1,by norm_num⟩
  have indiv : ¬3 ∣ k := by
    intro e
    have h : (3:ℤ) ∣ 1 := (cop.pow_right (n:=i)).dvd_of_dvd_mul_left (by rw [mul_one];exact e)
    omega
  have small : |k| ≤ (3:ℤ)^(2*r) := by
    rw [abs_of_nonneg (by unfold k;positivity : 0 ≤ k)]
    unfold k
    exact_mod_cast (le_of_not_gt (Nat.find_min ex (Finset.mem_range.mp hi)) :
      (2:ℝ)^i ≤ 3^(2*r))
  have tail : 16*|k| * (widthCost p q:ℤ) ≤ 3^(5*r) := by
    rw [mul_comm 16,mul_assoc,show 5*r = 2*r+3*r by ring,pow_add]
    exact mul_le_mul small cap (by positivity) (by positivity)
  refine ⟨k,indiv,fun n => ?_⟩
  have d := pow_le_pow_left₀ (by positivity) (all_lengths tail n) 2
  rw [show 41*r+5 = 41*r+3+2 by omega,pow_add (2:ℝ) (41*r+3) 2]
  refine lower.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith only [d]) (by positivity)

/-! ## A ninth-degree bound with a logarithmic factor -/

def time (r : ℕ) := (2:ℝ)^(41*r+7)

def upper (p q : ℤ) := 128 * (432 * (widthCost p q:ℝ))^9

theorem width_pos {p q : ℤ} (nz : p ≠ 0 ∨ q ≠ 0) : 0 < widthCost p q := by
  unfold widthCost
  omega

theorem short_time {p q : ℤ} (nz : p ≠ 0 ∨ q ≠ 0) :
    ∃ r, 16*(widthCost p q:ℤ) ≤ 3^(3*r) ∧ time r ≤ upper p q := by
  have ex := pow_unbounded_of_one_lt (16*(widthCost p q:ℤ)) (by norm_num : (1:ℤ)<27)
  let r := Nat.find ex
  have h : 16*(widthCost p q:ℤ) < 27^r := Nat.find_spec ex
  have pos : 0 < r := by
    by_contra! bad
    rw [show r = 0 by omega,pow_zero] at h
    have := width_pos nz
    omega
  have prev : (27:ℤ)^(r-1) ≤ 16*(widthCost p q:ℤ) :=
    le_of_not_gt (Nat.find_min ex (show r-1<r by omega))
  have size : (27:ℝ)^r ≤ 432 * (widthCost p q:ℝ) := by
    have a : (27:ℝ)^(r-1) ≤ 16*(widthCost p q:ℝ) := by exact_mod_cast prev
    rw [← Nat.sub_add_cancel pos,pow_succ]
    linarith only [a]
  refine ⟨r,by rw [pow_mul,show (3:ℤ)^3 = 27 by decide];exact h.le,?_⟩
  unfold time upper
  rw [pow_add,pow_mul,mul_comm _ ((2:ℝ)^7),show (2:ℝ)^7 = 128 by norm_num]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    _ ≤ ((27:ℝ)^9)^r := pow_le_pow_left₀ (by norm_num) (by norm_num) r
    _ = ((27:ℝ)^r)^9 := by rw [←pow_mul,←pow_mul,mul_comm 9 r]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) size _

theorem uniform_loss (p q : ℤ) {r : ℕ} (cap : 16*(widthCost p q:ℤ) ≤ 3^(3*r)) :
    loses p q 1 (1/(time r * Real.log 2)) := by
  obtain ⟨k,indiv,all⟩ := pick_frequency p q r cap
  intro n
  have h := digit_loss p q k indiv n (norm_nonneg _) le_rfl
  rw [Nat.cast_one,one_mul]
  refine h.trans (add_le_add le_rfl (sub_le_sub_left ?_ _))
  have l := log_two_pos
  unfold time
  rw [show 41*r+7 = 41*r+5+2 by omega,pow_add (2:ℝ) (41*r+5) 2]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have t := mul_le_mul_of_nonneg_right (all (n+1)) l.le
  linarith only [t]

theorem upper_pos {p q : ℤ} (nz : p ≠ 0 ∨ q ≠ 0) : 0 < upper p q := by
  have := width_pos nz
  unfold upper
  positivity

theorem ninth_loss {p q : ℤ} (nz : p ≠ 0 ∨ q ≠ 0) :
    loses p q 1 (1/(upper p q * Real.log 2)) := by
  obtain ⟨r,cap,t⟩ := short_time nz
  intro k
  have l := log_two_pos
  exact (uniform_loss p q cap k).trans (add_le_add le_rfl (sub_le_sub_left
    (one_div_le_one_div_of_le (by unfold time;positivity)
      (mul_le_mul_of_nonneg_right t l.le)) _))

theorem ninth_gap {p q : ℤ} (nz : p ≠ 0 ∨ q ≠ 0) :
    projected third bias source (kernel p q) ≤ 1 - 1 / (upper p q * Real.log 3) := by
  refine (upper_gap nz (by decide : (0:ℕ)<1) (ninth_loss nz)).trans_eq ?_
  have h := upper_pos nz
  have l := log_two_pos
  have t : 0 < Real.log 3 := Real.log_pos (by norm_num)
  rw [Nat.cast_one,div_one,exponent]
  field_simp

/-- Every length beyond 128 (432 S)^9 log(2S+1) works, for S = |p|+|q|.
The bound uses a uniform Fourier coefficient of the finite residue laws. -/
theorem ninth_recovery {p q : ℤ} (nz : p ≠ 0 ∨ q ≠ 0) {n : ℕ}
    (enough : upper p q * Real.log (↑(2*widthCost p q+1:ℕ):ℝ) < n) :
    let V := kernel p q
    trial source third bias V n V < 1 ∧
      (∀ X, best source third bias V (projected third bias source V) X ↔ X = V) ∧
      ∀ X, V ≤ X → (average third (trial source third bias V n) X =
        optimum source third bias V n ↔ X = V) := by
  have a := upper_pos nz
  have b := log_two_pos
  have c := Real.log_nonneg (show 1 ≤ (↑(2*widthCost p q+1:ℕ):ℝ)
    by exact_mod_cast Nat.le_add_left 1 _)
  have pos : 0 < n := by exact_mod_cast (mul_nonneg a.le c).trans_lt enough
  apply recovery nz (by decide : (0:ℕ)<1) (ninth_loss nz) pos
  rw [Nat.cast_one,one_mul,allowance,logSize,←mul_div_assoc,mul_one,
    div_lt_div_iff₀ b (mul_pos a b)]
  simpa only [mul_left_comm (Real.log _) (upper p q),mul_assoc]
    using mul_lt_mul_of_pos_right enough b

end Spectrum

namespace Scalar
/-! ## The scalar random series of Section 1

The path law assigns mass 4⁻ⁿ to each length-n word of digit pairs.
We first identify the series pointwise, then transfer local dimensions
on the perpendicular image to the real line. -/

theorem fair_word {n : ℕ} (w : Word Digit n) :
    source.law.real (MobiusOverlaps.Cuts.cylinder 0 w) = (1/4:ℝ)^n :=
  (Iid.probability coin w).trans (word_mass w)

def series (x : Path Digit) (j : Bit) : ℝ :=
  ∑' i : ℕ, (x i j : ℝ) / 3^(i+1)

theorem series_sum (x : Path Digit) (j : Bit) :
    HasSum (fun i : ℕ => (x i j : ℝ) / 3^(i+1)) (coding third bias x j) := by
  have scaled (n : ℕ) :
      (3:ℝ)^n * (∑ i ∈ Finset.range n, (x i j : ℝ) / 3^(i+1)) =
        (encode (col x j) n : ℝ) := by
    induction n with
    | zero => simp [encode]
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, mul_div_cancel₀ _ (by positivity), pow_succ',
        mul_assoc, ih, encode]
      simp [col]
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun i => by positivity) _).mpr
  have lim := ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.tendsto _).comp (legal.tends x 0)
  refine lim.congr fun n => ?_
  change atWord third bias n x 0 j = _
  apply mul_left_cancel₀ (show (3:ℝ)^n ≠ 0 by positivity)
  rw [scaled, expand]
  exact add_zero _

def readout (p q : ℝ) : E →ₗ[ℝ] ℝ where
  toFun z := p * z 0 + q * z 1
  map_add' := by intros; simp; ring
  map_smul' := by intros; simp; ring

def pair (a b : ℝ) : E := WithLp.toLp 2 ![a,b]

theorem on_pair (p q a b : ℝ) : readout p q (pair a b) = p*a + q*b := rfl

variable {p q : ℝ}

theorem section_point (nz : p ≠ 0 ∨ q ≠ 0) : ∃ z, readout p q z = 1 := by
  rcases nz with h|h
  · exact ⟨pair p⁻¹ 0, by rw [on_pair, mul_inv_cancel₀ h, mul_zero, add_zero]⟩
  exact ⟨pair 0 q⁻¹, by rw [on_pair, mul_inv_cancel₀ h, mul_zero, zero_add]⟩

theorem line_rank (nz : p ≠ 0 ∨ q ≠ 0) : finrank ℝ (readout p q).ker = 1 := by
  obtain ⟨z,hz⟩ := section_point nz
  have ne : readout p q ≠ 0 := by
    intro e
    rw [e] at hz
    exact zero_ne_one hz
  have e := Module.Dual.finrank_ker_add_one_of_ne_zero ne
  have num : finrank ℝ E = 2 := by simp [E, Space, Bit]
  omega

def imageLaw (p q : ℝ) : Measure ℝ :=
  source.law.map (fun x => p * series x 0 + q * series x 1)

def dimension (p q : ℝ) := (Ball.lowerDimension (imageLaw p q)).toReal

theorem projected_series (nz : p ≠ 0 ∨ q ≠ 0) :
    Ball.Hausdorff (imageLaw p q) (projected third bias source (readout p q).ker) := by
  let V := (readout p q).ker
  let P := perpendicular V
  obtain ⟨z,hz⟩ := section_point nz
  have factor (w : E) : P w = readout p q w • P z := by
    have ker : w - readout p q w • z ∈ V := by
      change readout p q _ = 0
      rw [map_sub, map_smul, hz, smul_eq_mul, mul_one, sub_self]
    have eq : P (w - readout p q w • z) = 0 := kills V ker
    rwa [map_sub, map_smul, sub_eq_zero] at eq
  have scale : 0 < ‖P z‖ := by
    apply norm_pos_iff.mpr
    intro h
    have proj := split_plane V z
    rw [show perpendicular V z = 0 from h, zero_add] at proj
    have hz' : z ∈ V := proj ▸ V.starProjection_apply_mem z
    exact one_ne_zero (hz.symm.trans (LinearMap.mem_ker.mp hz'))
  have point (w : E) : readout p q w = (readout p q).toContinuousLinearMap w := rfl
  let f := coding third bias
  let g := fun x => p * series x 0 + q * series x 1
  have repr (x : Path Digit) : g x = readout p q (f x) := by
    dsimp [g, series]
    rw [(series_sum x 0).tsum_eq, (series_sum x 1).tsum_eq]
    rfl
  have mg : Measurable g := by
    rw [show g = (readout p q).toContinuousLinearMap ∘ f from
      funext fun x => (repr x).trans (point _)]
    exact (readout p q).toContinuousLinearMap.continuous.measurable.comp legal.measurable
  have mp : Measurable P := P.continuous.measurable
  have dist_eq (x y : Path Digit) :
      dist ((P ∘ f) y) ((P ∘ f) x) = dist (g y) (g x) * ‖P z‖ := by
    rw [Function.comp_apply, Function.comp_apply, dist_eq_norm, factor (f y), factor (f x),
      ← sub_smul, norm_smul, dist_eq_norm, repr, repr]
  have h := (exact_projection (line_rank nz)).1
  rw [law, Measure.map_map mp legal.measurable] at h
  refine Curve.transport (mp.comp legal.measurable) mg
    (scale.trans_le (le_max_left ‖P z‖ ‖P z‖⁻¹)) ?_ ?_ ENNReal.toReal_nonneg h.pointwise
  · intro x y
    rw [dist_eq, mul_comm (dist _ _), ← mul_assoc]
    apply le_mul_of_one_le_left dist_nonneg
    exact (inv_mul_cancel₀ scale.ne').ge.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) scale.le)
  intro x y
  rw [dist_eq, mul_comm]
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg

theorem dimension_eq (nz : p ≠ 0 ∨ q ≠ 0) :
    dimension p q = projected third bias source (readout p q).ker := by
  rw [dimension, (projected_series nz).lower, ENNReal.toReal_ofReal]
  exact ENNReal.toReal_nonneg

/-! ## Comparing actual coefficients, including the two axes -/

theorem same_kernel (nz : p ≠ 0 ∨ q ≠ 0) {a b : ℝ} (ab : a ≠ 0 ∨ b ≠ 0) :
    (readout p q).ker = (readout a b).ker ↔ p*b = q*a := by
  constructor
  · intro h
    have mem : pair b (-a) ∈ (readout p q).ker := by
      rw [h,LinearMap.mem_ker,on_pair]
      ring
    rw [LinearMap.mem_ker,on_pair,mul_neg,← sub_eq_add_neg] at mem
    exact sub_eq_zero.mp mem
  intro h
  refine Submodule.eq_of_le_of_finrank_eq ?_ ((line_rank nz).trans (line_rank ab).symm)
  intro w hw
  change p*w 0 + q*w 1 = 0 at hw
  change a*w 0 + b*w 1 = 0
  rcases nz with hp|hq
  · apply mul_left_cancel₀ hp
    linear_combination a * hw + (w 1) * h
  apply mul_left_cancel₀ hq
  linear_combination b * hw - (w 0) * h

theorem same_normal (nz : p ≠ 0 ∨ q ≠ 0) {a b : ℤ} (ab : a ≠ 0 ∨ b ≠ 0) :
    (readout p q).ker = kernel a b ↔ p*(b:ℝ) = q*(a:ℝ) := by
  have nonzero : (a:ℝ) ≠ 0 ∨ (b:ℝ) ≠ 0 := by simpa using ab
  exact same_kernel nz nonzero

theorem axes (nz : p ≠ 0 ∨ q ≠ 0) :
    coordinate (readout p q).ker ↔ p*q = 0 := by
  rw [coordinate, same_normal nz (Or.inl (by decide)), same_normal nz (Or.inr (by decide))]
  simp [mul_eq_zero, or_comm, eq_comm]

theorem rational (nz : p ≠ 0 ∨ q ≠ 0) :
    integerLine (readout p q).ker ↔ p = 0 ∨ ∃ t : ℚ, q/p = (t:ℝ) := by
  by_cases hp : p = 0
  · have eq : (readout p q).ker = kernel 0 1 := by
      rw [same_normal nz (Or.inr (by decide))]
      simp [hp]
    exact iff_of_true ⟨0,1,by decide,eq⟩ (Or.inl hp)
  rw [or_iff_right hp]
  constructor
  · rintro ⟨a,b,ab,h⟩
    have eq := (same_normal nz ab).mp h
    have ha : (a:ℝ) ≠ 0 := by
      intro e
      rw [e,mul_zero] at eq
      exact (ab.resolve_left (not_not.mpr (by exact_mod_cast e)))
        (by exact_mod_cast (mul_eq_zero.mp eq).resolve_left hp)
    refine ⟨(b:ℚ) / a, ?_⟩
    push_cast
    exact (div_eq_div_iff hp ha).mpr (eq.symm.trans (mul_comm _ _))
  rintro ⟨t,ht⟩
  have hd : (t.den:ℝ) ≠ 0 := by exact_mod_cast t.den_ne_zero
  have eq : q/p = (t.num:ℝ) / t.den := by rw [ht]; exact Rat.cast_def t
  have h := (div_eq_div_iff hp hd).mp eq
  have valid : (t.den:ℤ) ≠ 0 ∨ t.num ≠ 0 := Or.inl (by exact_mod_cast t.den_ne_zero)
  refine ⟨t.den,t.num,valid,(same_normal nz valid).mpr ?_⟩
  rw [Int.cast_natCast, h, mul_comm]

theorem powers (nz : p ≠ 0 ∨ q ≠ 0) :
    powerLine (readout p q).ker ↔ p ≠ 0 ∧ ∃ k : ℤ, |q/p| = 3^k := by
  have criterion (a b : ℕ) :
      ((readout p q).ker = kernel (3^a) (3^b) ∨
        (readout p q).ker = kernel (3^a) (-(3^b))) ↔
          p ≠ 0 ∧ |q/p| = (3:ℝ)^b / 3^a := by
    have ne : (3:ℤ)^a ≠ 0 := by positivity
    rw [same_normal nz (Or.inl ne), same_normal nz (Or.inl ne)]
    push_cast
    by_cases hp : p = 0
    · have hq := nz.resolve_left (not_not.mpr hp)
      simp [hp, hq]
    rw [and_iff_right hp, abs_eq (by positivity), ← neg_div,
      div_eq_div_iff hp (by positivity), div_eq_div_iff hp (by positivity)]
    rw [mul_comm p, mul_comm p]
    exact or_congr eq_comm eq_comm
  constructor
  · rintro ⟨a,b,e⟩
    obtain ⟨hp,h⟩ := (criterion a b).mp e
    exact ⟨hp, (b:ℤ) - a, by rw [zpow_sub₀ (by norm_num : (3:ℝ) ≠ 0), zpow_natCast, zpow_natCast, h]⟩
  rintro ⟨hp,k,h⟩
  rcases le_total 0 k with hk|hk
  · refine ⟨0,k.toNat,(criterion _ _).mpr ⟨hp,?_⟩⟩
    rw [pow_zero, div_one, ← zpow_natCast, Int.toNat_of_nonneg hk, h]
  obtain ⟨a,rfl⟩ := Int.exists_eq_neg_ofNat hk
  exact ⟨a,0,(criterion _ _).mpr ⟨hp,by rw [h,zpow_neg,zpow_natCast,pow_zero,one_div]⟩⟩

/-- Theorem 1.1 for the actual real-valued series. The axes and the rational
directions are tested on the coefficients themselves. -/
theorem classification (nz : p ≠ 0 ∨ q ≠ 0) :
    let D := dimension p q
    let aligned := p ≠ 0 ∧ ∃ k : ℤ, |q/p| = 3^k
    let rat := p = 0 ∨ ∃ t : ℚ, q/p = (t:ℝ)
    Ball.Hausdorff (imageLaw p q) D ∧
    (D = 1 / exponent ↔ p*q = 0) ∧
    (D = 3/2 / exponent ↔ aligned) ∧
    (p*q ≠ 0 → 3/2 / exponent ≤ D) ∧
    (p*q ≠ 0 → ¬aligned → (17 - 3*exponent) / 8 / exponent ≤ D) ∧
    (D < 1 ↔ rat) ∧ (D = 1 ↔ ¬rat) := by
  dsimp only
  rw [dimension_eq nz]
  obtain ⟨_, ax, pw, lo, sep, _⟩ := isolated_minimum _ (line_rank nz)
  obtain ⟨lt, eq, _⟩ := strict_test _ (line_rank nz)
  rw [axes nz] at ax lo sep
  rw [powers nz] at pw sep
  rw [rational nz] at lt eq
  exact ⟨projected_series nz, ax, pw, lo, sep, lt, eq⟩

/-- Convert any of the bounds proved using the integer kernel. -/
theorem integer_dimension {a b : ℤ} (nz : a ≠ 0 ∨ b ≠ 0) :
    dimension a b = projected third bias source (kernel a b) :=
  dimension_eq (p := (a:ℝ)) (q := (b:ℝ)) (by simpa using nz)

theorem worked_example :
    Ball.Hausdorff (imageLaw 1 2) (dimension 1 2) ∧
    969675104952 / (10:ℝ)^12 ≤ dimension 1 2 ∧
    dimension 1 2 ≤ 969675116302 / (10:ℝ)^12 := by
  refine ⟨(classification (p := 1) (q := 2) (by norm_num)).1, ?_⟩
  have eq := integer_dimension (by decide : (1:ℤ) ≠ 0 ∨ (2:ℤ) ≠ 0)
  norm_num only [Int.cast_one, Int.cast_ofNat] at eq
  rw [eq]
  exact FourDigits.dimension_interval

end Scalar

end Isolation
end CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed
end
