import TernaryProjections.Isolation

/-!
# Integer carries and finite information

Residue entropies give lower bounds and full label entropies give upper
bounds. The difference costs at most one carry. Inverting each binary
shift on a finite odd cycle gives a strict gap at each integer direction.
The recovery argument accepts any certified block loss. The final two
sections show that the one-step increments give nested bounds and that
the first change of winner admits an exact integer test.
-/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module Cells Orbit CompactTurn Cone Dyadic Line

namespace Isolation

/-! ## Uniform laws and finite codomains -/

section Law

variable {A B C R S : Type} [Fintype A]

def probability (f : A → B) (b : B) : ℝ :=
  ∑ a, if f a = b then (Fintype.card A : ℝ)⁻¹ else 0

theorem prob_nonnegative (f : A → B) (b : B) : 0 ≤ probability f b :=
  Finset.sum_nonneg (fun _ _ => by split <;> positivity)

theorem prob_total [Fintype B] [Nonempty A] (f : A → B) : ∑ b, probability f b = 1 := by
  unfold probability
  rw [Finset.sum_comm]
  simp [Fintype.card_ne_zero]

theorem prob_at_most_one [Fintype B] [Nonempty A] (f : A → B) (b : B) :
    probability f b ≤ 1 := by
  rw [←prob_total f]
  exact Finset.single_le_sum (fun i _ => prob_nonnegative f i) (Finset.mem_univ b)

theorem prob_transport [Fintype C] (e : A ≃ C) (f : A → B) (g : C → B)
    (h : ∀ a, f a = g (e a)) (b : B) : probability f b = probability g b := by
  unfold probability
  rw [Fintype.card_congr e]
  exact Fintype.sum_equiv e _ _ fun x => by rw [h]

theorem prob_first [Fintype C] [Nonempty C] (f : A → B) (b : B) :
    probability (fun x : A × C => f x.1) b = probability f b := by
  unfold probability
  rw [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases eq : f a = b <;> simp [eq,Fintype.card_ne_zero]

theorem first_info [Fintype C] [Nonempty C] (f : A → R) :
    info (fun x : A × C => f x.1) = info f := by
  unfold info
  rw [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  have e (c : C) : atom (fun x : A × C => f x.1) (a,c) = atom f a := by
    unfold atom
    rw [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases eq : f r = f a <;> simp [eq,Fintype.card_ne_zero]
  simp only [e,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have t : (Fintype.card C:ℝ) ≠ 0 := by positivity
  rw [mul_inv]
  field_simp

theorem constant_info [Nonempty A] : info (fun _ : A => ()) = 0 := by
  simp [info,atom,CutOverlaps.bits,Fintype.card_ne_zero]

theorem prob_sum [Fintype B] (f : A → B) :
    info f = ∑ b, probability f b * CutOverlaps.bits (probability f b) := by
  unfold info
  rw [←Finset.sum_fiberwise Finset.univ f]
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold probability
  rw [←Finset.sum_filter,Finset.sum_mul]
  refine Finset.sum_congr rfl fun a ha => ?_
  have eq := (Finset.mem_filter.mp ha).2
  subst b
  rw [Finset.sum_filter]
  rfl

theorem joint_upper {n : ℕ} {f : Word Digit n → R} {g : Word Digit n → S}
    {h : Word Digit n → C} (recoverable : ∀ x y, f x = f y → g x = g y → h x = h y) :
    info h ≤ info f + info g := by
  rw [← reading_info,← reading_info,← reading_info]
  refine (le_add_of_nonneg_right (show 0 ≤ entropyOf source (trivialCells Digit)
    from entropy_nonneg _ MeasurableSet.univ _ _)).trans ?_
  apply submodular_entropy
  · exact fun x y e => recoverable (block 0 n y) (block 0 n x) e.1 e.2
  · exact fun _ _ _ => mem_univ _
  exact fun _ _ _ => mem_univ _

end Law

/-! ## A missing amount of mass forces a loss of entropy -/

theorem compare_log {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x - y ≤ x * (Real.log x - Real.log y) := by
  have e := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at e
  have r := mul_le_mul_of_nonneg_left e hx.le
  rw [mul_sub x (y/x),mul_div_cancel₀ _ hx.ne'] at r
  linarith only [r]

theorem quadratic_loss {x u : ℝ} (hx : 0 ≤ x) (mx : x ≤ 1) (hu : 0 < u) (mu : u ≤ 1) :
    (x - u) + (x-u)^2/4 ≤ x * (Real.log x - Real.log u) := by
  rcases hx.eq_or_lt with e|h
  · subst x
    nlinarith [mul_le_mul_of_nonneg_left mu hu.le]
  let m := (x+u)/2
  have pm : 0 < m := by dsimp [m];positivity
  have top : m ≤ 1 := by dsimp [m];linarith
  have l := mul_le_mul_of_nonneg_left (compare_log h pm) pm.le
  have r := mul_le_mul_of_nonneg_left (compare_log pm hu) h.le
  have extra := mul_le_mul_of_nonneg_right top (sq_nonneg (x-u))
  apply le_of_mul_le_mul_left _ pm
  have mix : m*(x-m) + x*(m-u) = m*(x-u) + (x-u)^2/4 := by dsimp [m];ring
  linarith only [mix,l,r,extra]

def logSize (m : ℕ) : ℝ := Real.log m / Real.log 2

section Gap
variable {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]

theorem quadratic_budget (f : A → B) :
    info f + (∑ b, (probability f b - (Fintype.card B:ℝ)⁻¹)^2) / (4 * Real.log 2) ≤
      logSize (Fintype.card B) := by
  let u : ℝ := (Fintype.card B:ℝ)⁻¹
  have cu : 0 < u := by dsimp [u];positivity
  have small : u ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Fintype.card_pos)
  have each (b : B) :
      probability f b * CutOverlaps.bits (probability f b) +
        (probability f b - u)^2 / (4*Real.log 2) ≤
      probability f b * logSize (Fintype.card B) + (u - probability f b)/Real.log 2 := by
    have h := quadratic_loss (prob_nonnegative f b) (prob_at_most_one f b) cu small
    have lu : Real.log u = - Real.log (Fintype.card B) := Real.log_inv _
    rw [lu] at h
    unfold CutOverlaps.bits logSize
    have pos := log_two_pos
    field_simp
    linarith only [h]
  have e : ∑ _ : B, u = 1 := by
    simp [u,Fintype.card_ne_zero]
  have b := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => each x)
  rw [Finset.sum_add_distrib,←Finset.sum_div,←prob_sum,
    Finset.sum_add_distrib,←Finset.sum_mul,←Finset.sum_div,Finset.sum_sub_distrib,
    e,prob_total,one_mul,sub_self,zero_div,add_zero] at b
  exact b

theorem budget (f : A → B) : info f ≤ logSize (Fintype.card B) :=
  (le_add_of_nonneg_right (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (by have := log_two_pos;positivity))).trans (quadratic_budget f)

theorem deficit (f : A → B) (b : B) {ε : ℝ} (h : 0 ≤ ε)
    (loss : ε ≤ |probability f b - (Fintype.card B:ℝ)⁻¹|) :
    info f ≤ logSize (Fintype.card B) - ε^2/(4*Real.log 2) := by
  rw [le_sub_iff_add_le]
  apply le_trans _ (quadratic_budget f)
  refine add_le_add le_rfl (div_le_div_of_nonneg_right ?_ (by have := log_two_pos;positivity))
  have power := pow_le_pow_left₀ h loss 2
  rw [sq_abs] at power
  exact power.trans (Finset.single_le_sum (fun i _ => sq_nonneg (probability f i - (Fintype.card B:ℝ)⁻¹)) (Finset.mem_univ b))

end Gap

/-! ## The residue entropy is superadditive -/

theorem val3_append {k m : ℕ} (x : Row k) (y : Row m) :
    val3 (Fin.append x y) = val3 x + 3^k * val3 y := by
  unfold val3
  rw [Fin.sum_univ_add,Finset.mul_sum]
  simp only [Fin.append_left,Fin.append_right,Fin.val_castAdd,Fin.val_natAdd,pow_add,mul_assoc]

theorem word_append (p q : ℤ) {k m : ℕ} (x : Word Digit k) (y : Word Digit m) :
    label p q (Fin.append x y) = label p q x + (3:ℤ)^k * label p q y := by
  have each (j : Bit) : (fun i => Fin.append x y i j) =
      Fin.append (fun i => x i j) (fun i => y i j) := by
    funext i
    refine Fin.addCases ?_ ?_ i <;> intro r <;> simp
  change p * val3 (fun i => Fin.append x y i 0) +
    q * val3 (fun i => Fin.append x y i 1) = _
  rw [each,each,val3_append,val3_append]
  change _ = (p * val3 (fun i => x i 0) + q * val3 (fun i => x i 1)) +
    3^k * (p * val3 (fun i => y i 0) + q * val3 (fun i => y i 1))
  ring

def residueCost (p q : ℤ) (n : ℕ) := bitsAt p q n n

def cutWord (k m : ℕ) := (Fin.appendEquiv (α:=Digit) k m).symm

theorem paste_cost (p q : ℤ) (k m : ℕ) (w : Word Digit (k+m)) :
    label p q w = label p q (cutWord k m w).1 + 3^k * label p q (cutWord k m w).2 := by
  have e : w = Fin.append (cutWord k m w).1 (cutWord k m w).2 :=
    ((Fin.appendEquiv (α:=Digit) k m).apply_symm_apply w).symm
  exact (congrArg (label p q) e).trans (word_append _ _ _ _)

theorem drop_high (p q : ℤ) (k m : ℕ) (w : Word Digit (k+m)) :
    residue p q k w = residue p q k (cutWord k m w).1 := by
  unfold residue
  rw [paste_cost p q k m,Int.add_mul_emod_self_left]

theorem low_cost (p q : ℤ) (k m : ℕ) :
    bitsAt p q (k+m) k = residueCost p q k := by
  have e := transport (cutWord k m) (residue p q k)
    (fun x : Word Digit k × Word Digit m => residue p q k x.1)
    (fun x y => by rw [drop_high p q k m x,drop_high p q k m y])
  rw [first_info] at e
  exact e

theorem residue_superadd (p q : ℤ) (k m : ℕ) :
    residueCost p q k + residueCost p q m ≤ residueCost p q (k+m) := by
  have step (x y : Word Digit (k+m)) (h : residue p q (k+m) x = residue p q (k+m) y) :
      residue p q k x = residue p q k y :=
    Int.ModEq.of_dvd (pow_dvd_pow 3 (Nat.le_add_right k m)) h
  let e := cutWord k m
  have preserve (x y : Word Digit (k+m)) (h : (e x).1 = (e y).1)
      (_ : () = ()) : residue p q k x = residue p q k y := by
    rw [drop_high p q k m x,drop_high p q k m y]
    exact congrArg _ h
  have observe (x y : Word Digit (k+m)) (h : (e x).1 = (e y).1)
      (_ : () = ()) (same : residue p q (k+m) x = residue p q (k+m) y) :
      residue p q m (e x).2 = residue p q m (e y).2 := by
    have v : (3:ℤ)^(k+m) ∣ label p q y - label p q x := Int.modEq_iff_dvd.mp same
    change (cutWord k m x).1 = (cutWord k m y).1 at h
    rw [paste_cost p q k m y,paste_cost p q k m x,h,add_sub_add_left_eq_sub,←mul_sub,pow_add] at v
    exact Int.modEq_iff_dvd.mpr ((mul_dvd_mul_iff_left (by positivity : (3:ℤ)^k ≠ 0)).mp v)
  have g := local_gain e (fun _ => ()) (residue p q m) (residue p q k)
    (residue p q (k+m)) step preserve observe
  rw [constant_info,sub_zero] at g
  rw [←low_cost p q k m,add_comm]
  exact (le_sub_iff_add_le.mp g)

theorem super_multiple (p q : ℤ) (k t : ℕ) :
    (t:ℝ) * residueCost p q k ≤ residueCost p q (k*t) := by
  induction t with
  | zero => rw [Nat.cast_zero,zero_mul];exact bitsAt_nonneg _ _ _ _
  | succ t h =>
    rw [Nat.mul_succ,Nat.cast_succ,add_mul,one_mul]
    exact (add_le_add h le_rfl).trans (residue_superadd _ _ _ _)

/-! ## Bounding the integer carry -/

def widthCost (p q : ℤ) : ℕ := p.natAbs + q.natAbs

def carry (p q : ℤ) {n : ℕ} (w : Word Digit n) : ℤ := label p q w / 3^n

theorem row_bound {n : ℕ} (x : Row n) : |val3 x| ≤ width n := by
  induction n with
  | zero => simp [width,val3]
  | succ n ih =>
    let y : Row n := fun i => x i.succ
    have e : x = Fin.cons (x 0) y := by
      funext i
      refine Fin.cases ?_ ?_ i
      · simp
      intro j
      simp [y]
    have h := abs_le.mp (ih y)
    have a := (x 0).isLt
    change (x 0).val < 2 at a
    rw [e,extend_row,width,abs_le]
    constructor <;> omega

theorem magnitude {n : ℕ} (p q : ℤ) (w : Word Digit n) :
    |label p q w| ≤ (widthCost p q:ℤ) * 3^n := by
  have e : (widthCost p q:ℤ) = |p|+|q| := by simp [widthCost]
  have le : width n ≤ (3:ℤ)^n := by
    have := width_formula n
    have := width_nonneg n
    omega
  unfold label
  rw [e,add_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((row_bound _).trans le) (abs_nonneg _)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left ((row_bound _).trans le) (abs_nonneg _)

theorem bounded_carry {n : ℕ} (p q : ℤ) (w : Word Digit n) :
    -(widthCost p q:ℤ) ≤ carry p q w ∧ carry p q w ≤ widthCost p q := by
  have e := abs_le.mp (magnitude p q w)
  have pos : 0 < (3:ℤ)^n := by positivity
  unfold carry
  constructor
  · rw [Int.le_ediv_iff_mul_le pos,neg_mul]
    exact e.1
  have upper : label p q w / 3^n < (widthCost p q:ℤ)+1 := by
    rw [Int.ediv_lt_iff_lt_mul pos,add_mul,one_mul]
    exact e.2.trans_lt (by omega)
  omega

def carryCode (p q : ℤ) {n : ℕ} (w : Word Digit n) : Fin (2*widthCost p q+1) :=
  ⟨(carry p q w + widthCost p q).toNat,by have := bounded_carry p q w;omega⟩

def allowance (p q : ℤ) := logSize (2*widthCost p q+1)

theorem cost_upper (p q : ℤ) (n : ℕ) :
    blockCost p q n ≤ residueCost p q n + allowance p q := by
  have h : info (carryCode p q (n:=n)) ≤ allowance p q := by
    have e := budget (carryCode p q (n:=n))
    rwa [Fintype.card_fin] at e
  refine le_trans ?_ (add_le_add le_rfl h)
  apply joint_upper
  intro x y residueEq carryEq
  have e := congrArg Fin.val carryEq
  unfold carryCode at e
  have hx := bounded_carry p q x
  have hy := bounded_carry p q y
  have eq : carry p q x = carry p q y := by simp only at e;omega
  unfold residue at residueEq
  unfold carry at eq
  exact (Int.mul_ediv_add_emod (label p q x) (3^n)).symm.trans
    (by rw [eq,residueEq,Int.mul_ediv_add_emod])

theorem residue_cap (p q : ℤ) (n : ℕ) : residueCost p q n ≤ (n:ℝ)*exponent := by
  let g := fun w : Word Digit n => (label p q w : ZMod (3^n))
  have h (x y : Word Digit n) : residue p q n x = residue p q n y ↔ g x = g y := by
    unfold g
    rw [ZMod.intCast_eq_intCast_iff,Nat.cast_pow,Nat.cast_ofNat]
    rfl
  have eq := transport (Equiv.refl _) (residue p q n) g h
  refine eq.le.trans ((budget g).trans_eq ?_)
  rw [ZMod.card,logSize,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,exponent,mul_div_assoc]

/-! ## An interval for the dimension at every positive length -/

theorem scaled_trial (p q : ℤ) (n : ℕ) :
    trial source third bias (kernel p q) n (kernel p q) =
      blockCost p q n / n / exponent := by
  rw [trial,sub_self,zero_add,contraction,exact_cost]

theorem residue_lower_bound (p q : ℤ) {n : ℕ} (hn : 0 < n) :
    residueCost p q n / n / exponent ≤
      objective third bias source (kernel p q) (kernel p q) := by
  have goes : Tendsto (fun t : ℕ => n*t) atTop atTop :=
    tendsto_atTop_mono (fun t => Nat.le_mul_of_pos_left t hn) tendsto_id
  have lim := (trial_limit source third bias (kernel p q) (stable (kernel p q))).comp goes
  apply ge_of_tendsto lim
  filter_upwards [eventually_gt_atTop (0:ℕ)] with t ht
  rw [Function.comp_apply,scaled_trial]
  apply div_le_div_of_nonneg_right _ exponent_pos.le
  have a := (super_multiple p q n t).trans (bitsAt_le p q (n*t) (n*t))
  have h := div_le_div_of_nonneg_right a (by positivity : (0:ℝ) ≤ (↑(n*t):ℝ))
  rw [Nat.cast_mul, mul_comm (n:ℝ), mul_div_mul_left _ _ (by positivity : (t:ℝ) ≠ 0),
    mul_comm (t:ℝ)] at h
  rwa [Nat.cast_mul]

/-- The lower price uses only a residue, losing at most one integer
carry. The upper price uses the full distribution of the integer label. -/
theorem bracket {p q : ℤ} (nz : p ≠ 0 ∨ q ≠ 0) {n : ℕ} (hn : 0 < n) :
    let D := projected third bias source (kernel p q)
    let low := residueCost p q n / n / exponent
    let high := blockCost p q n / n / exponent
    low ≤ D ∧ D ≤ high ∧ high - low ≤ allowance p q / n / exponent := by
  dsimp only
  rw [(exact_projection (kernel_rank nz)).2]
  have pos : 0 < Natural.chi source third := by rw [contraction];exact exponent_pos
  have bound := objective_le source third bias pos (kernel p q) (stable (kernel p q)) hn.ne'
  rw [scaled_trial] at bound
  have h : 0 < (n:ℝ) := by positivity
  refine ⟨le_min (residue_lower_bound p q hn) ?_,(min_le_left _ _).trans bound,?_⟩
  · rw [div_le_iff₀ exponent_pos,one_mul,div_le_iff₀ h,mul_comm]
    exact residue_cap p q n
  rw [←sub_div,←sub_div]
  apply div_le_div_of_nonneg_right _ exponent_pos.le
  exact div_le_div_of_nonneg_right (sub_le_iff_le_add'.mpr (cost_upper p q n)) h.le

theorem carry_zero (p q : ℤ) :
    Tendsto (fun n : ℕ => allowance p q / n / exponent) atTop (𝓝 0) := by
  have e : Tendsto (fun n : ℕ => allowance p q / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  simpa only [zero_div] using e.div_const exponent

/-- At every integer direction the limiting raw price already equals
the projected dimension, even before using the strict gap at the top. -/
theorem integer_value {p q : ℤ} (nz : p ≠ 0 ∨ q ≠ 0) :
    objective third bias source (kernel p q) (kernel p q) =
      projected third bias source (kernel p q) := by
  let D := projected third bias source (kernel p q)
  have top : Tendsto (fun n : ℕ => D + allowance p q / n / exponent) atTop (𝓝 D) := by
    simpa only [add_zero] using (tendsto_const_nhds (x:=D)).add (carry_zero p q)
  apply tendsto_nhds_unique (trial_limit source third bias (kernel p q) (stable _))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x:=D)) top ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [scaled_trial]
    exact (bracket nz hn).2.1
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [scaled_trial]
  exact (sub_le_iff_le_add'.mp (bracket nz hn).2.2).trans
    (add_le_add (bracket nz hn).1 le_rfl)

/-! ## Fair binary noise on an odd cycle -/

section Cycle
variable {B : ℕ}

def mix (r : ZMod B) (f : ZMod B → ℝ) (z : ZMod B) := (f z + f (z-r))/2

private theorem alternate (g : ZMod B → ℝ) (r : ZMod B) {C : ℝ}
    (bound : ∀ z, |g z + g (z-r)| ≤ 2*C) (k : ℕ) (x : ZMod B) :
    |g x - (-1:ℝ)^k * g (x - k • r)| ≤ 2*(k:ℝ)*C := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have e : x - (k+1) • r = x - r - k • r := by
      rw [succ_nsmul,add_comm,sub_add_eq_sub_sub]
    rw [e,pow_succ]
    have eq : g x - (-1:ℝ)^k * -1 * g (x-r-k • r) =
        (g x + g (x-r)) - (g (x-r) - (-1)^k * g (x-r-k • r)) := by ring
    rw [eq,Nat.cast_succ]
    exact (abs_sub _ _).trans ((add_le_add (bound x) (ih (x-r))).trans_eq (by ring))

/-- A fair translate is invertible on an odd cycle. An alternating
sum bounds the inverse in the maximum norm by the size of the cycle. -/
theorem keep_deviation [NeZero B] (odd : Odd B) (r : ZMod B)
    (f : ZMod B → ℝ) (u : ℝ) (x : ZMod B) :
    ∃ y, |f x - u| / B ≤ |mix r f y - u| := by
  obtain ⟨y,_,top⟩ := Finset.exists_max_image Finset.univ
      (fun z => |mix r f z - u|) Finset.univ_nonempty
  let g := fun z => f z - u
  let C := |mix r f y - u|
  have bound (z : ZMod B) : |g z + g (z-r)| ≤ 2*C := by
    rw [show g z + g (z-r) = 2*(mix r f z-u) by unfold g mix;ring,
      abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul_of_nonneg_left (top z (Finset.mem_univ z)) (by norm_num)
  have h := alternate g r bound B x
  have stop : B • r = 0 := by rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]
  rw [stop,sub_zero,odd.neg_one_pow,neg_one_mul,sub_neg_eq_add,← two_mul,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
  refine ⟨y,(div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne B) : (0:ℝ)<B)).mpr ?_⟩
  change |g x| ≤ C*B
  linarith only [h]

end Cycle

/-! ## Propagating a missing residue through independent digits -/

section Convolution

variable {A : Type} [Fintype A] {B : ℕ}

def noisy (p q : ZMod B) (f : A → ZMod B) (x : Digit × A) :=
  f x.2 + p * (x.1 0).val + q * (x.1 1).val

theorem mix_formula (p q : ZMod B) (f : A → ZMod B) :
    probability (noisy p q f) = mix p (mix q (probability f)) := by
  funext z
  refine Eq.trans (b := ∑ a : Digit, probability f (z - q * (a 1).val - p * (a 0).val)/4) ?_ ?_
  · unfold probability
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    have e : noisy p q f (a,x) = z ↔ f x = z - q * (a 1).val - p * (a 0).val := by
      rw [eq_sub_iff_add_eq,eq_sub_iff_add_eq]
      rfl
    split <;> split
    · have size : Fintype.card Digit = 4 := by simp [Digit,Bit]
      rw [Fintype.card_prod,size,Nat.cast_mul,mul_inv]
      push_cast
      ring
    · exact False.elim (by tauto)
    · exact False.elim (by tauto)
    norm_num
  rw [four]
  norm_num [Bit,mix]
  rw [sub_right_comm z q p]
  ring

def shifted (c : A → ZMod B) (p q : ℤ) (m : ℕ) (w : A × Word Digit m) :=
  c w.1 + (label p q w.2 : ZMod B)

theorem label_cons (p q : ℤ) (m : ℕ) (a : Digit) (w : Word Digit m) :
    label p q (Fin.cons a w : Word Digit (m+1)) =
      label (3*p) (3*q) w + p * (a 0).val + q * (a 1).val := by
  have col_eq (j : Bit) :
      (fun i => (Fin.cons a w : Word Digit (m+1)) i j) =
        (Fin.cons (a j) (fun i => w i j) : Row (m+1)) := by
    funext i
    refine Fin.cases ?_ ?_ i <;> simp
  change p * val3 (fun i => (Fin.cons a w : Word Digit (m+1)) i 0) +
    q * val3 (fun i => (Fin.cons a w : Word Digit (m+1)) i 1) =
    (3*p*val3 (fun i => w i 0)+3*q*val3 (fun i => w i 1)) + _ + _
  rw [col_eq,col_eq,extend_row,extend_row]
  ring

theorem shift_step (c : A → ZMod B) (p q : ℤ) (m : ℕ) :
    probability (shifted c p q (m+1)) =
      mix (p:ZMod B) (mix (q:ZMod B) (probability (shifted c (3*p) (3*q) m))) := by
  let e : Digit × (A × Word Digit m) ≃ A × Word Digit (m+1) :=
    (Equiv.prodAssoc _ _ _).symm.trans
      ((Equiv.prodCongr (Equiv.prodComm _ _) (Equiv.refl _)).trans
        ((Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl _)
          (Fin.consEquiv (fun _ : Fin (m+1) => Digit)))))
  rw [←mix_formula]
  funext z
  symm
  refine prob_transport e _ _ ?_ z
  rintro ⟨a,x,w⟩
  change c x + (label (3*p) (3*q) w : ZMod B) + p * ((a 0).val:ZMod B) +
      q * ((a 1).val:ZMod B) = c x + (label p q (Fin.cons a w : Word Digit (m+1)):ZMod B)
  rw [label_cons]
  push_cast
  ring

theorem shift_zero (c : A → ZMod B) (p q : ℤ) :
    probability (shifted c p q 0) = probability c := by
  have e : shifted c p q 0 = fun x : A × Word Digit 0 => c x.1 := by
    funext x
    simp [shifted,label,val3]
  rw [e]
  exact funext (prob_first _)

theorem shift_deviation [NeZero B] (odd : Odd B) (c : A → ZMod B)
    (absent : ∃ z, ∀ x, c x ≠ z) (p q : ℤ) (m : ℕ) :
    ∃ z, ((B:ℝ)⁻¹)^(2*m+1) ≤ |probability (shifted c p q m) z - (B:ℝ)⁻¹| := by
  induction m generalizing p q with
  | zero =>
    obtain ⟨z,h⟩ := absent
    refine ⟨z,?_⟩
    rw [shift_zero]
    simp [probability,h,abs_of_nonneg]
  | succ m ih =>
    obtain ⟨z,e⟩ := ih (3*p) (3*q)
    obtain ⟨y,v⟩ := keep_deviation odd (q:ZMod B)
      (probability (shifted c (3*p) (3*q) m)) (B:ℝ)⁻¹ z
    obtain ⟨x,w⟩ := keep_deviation odd (p:ZMod B)
      (mix (q:ZMod B) (probability (shifted c (3*p) (3*q) m))) (B:ℝ)⁻¹ y
    refine ⟨x,?_⟩
    rw [shift_step,show 2*(m+1)+1 = (2*m+1)+1+1 by omega,pow_succ,pow_succ,
      ←div_eq_mul_inv,←div_eq_mul_inv]
    have h : (0:ℝ) ≤ B := Nat.cast_nonneg _
    exact (div_le_div_of_nonneg_right ((div_le_div_of_nonneg_right e h).trans v) h).trans w

end Convolution

/-! ## Every full block loses a definite amount -/

def high {n : ℕ} (p q : ℤ) (k : ℕ) (w : Word Digit n) :=
  label p q w / 3^k

def projectedCarry (p q : ℤ) (k m : ℕ) (w : Word Digit k) : ZMod (3^m) :=
  (carry p q w : ZMod (3^m))

def chunk (p q : ℤ) (k m : ℕ) (w : Word Digit (k+m)) : ZMod (3^m) :=
  (high p q k w : ZMod (3^m))

theorem chunk_value (p q : ℤ) (k m : ℕ) (w : Word Digit (k+m)) :
    chunk p q k m w = shifted (projectedCarry p q k m) p q m (cutWord k m w) := by
  unfold chunk high shifted projectedCarry carry
  rw [paste_cost p q k m,Int.add_mul_ediv_left _ _ (by positivity),Int.cast_add]

theorem recover_pair (p q : ℤ) (k m : ℕ) (x y : Word Digit (k+m))
    (h : residue p q k x = residue p q k y) (e : chunk p q k m x = chunk p q k m y) :
    residue p q (k+m) x = residue p q (k+m) y := by
  unfold chunk at e
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub,Nat.cast_pow,Nat.cast_ofNat] at e
  have eq (w : Word Digit (k+m)) :
      label p q w = 3^k * high p q k w + residue p q k w :=
    (Int.mul_ediv_add_emod _ _).symm
  change label p q x ≡ label p q y [ZMOD 3^(k+m)]
  rw [Int.modEq_iff_dvd,eq y,eq x,h,add_sub_add_right_eq_sub,←mul_sub,pow_add]
  exact mul_dvd_mul_left _ e

theorem chunk_upper (p q : ℤ) (k m : ℕ) :
    residueCost p q (k+m) ≤ residueCost p q k +
      info (shifted (projectedCarry p q k m) p q m) := by
  have e := transport (cutWord k m) (chunk p q k m)
    (shifted (projectedCarry p q k m) p q m)
    (fun x y => by rw [chunk_value p q k m x,chunk_value p q k m y])
  rw [←low_cost p q k m,←e]
  exact joint_upper (recover_pair p q k m)

theorem carry_hole (p q : ℤ) (k m : ℕ) (large : 2*widthCost p q+1 < 3^m) :
    ∃ z, ∀ x, projectedCarry p q k m x ≠ z := by
  refine ⟨(((widthCost p q:ℤ)+1:ℤ):ZMod (3^m)),?_⟩
  intro x bad
  unfold projectedCarry at bad
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at bad
  have h := bounded_carry p q x
  have lo : (0:ℤ) < (widthCost p q:ℤ)+1 - carry p q x := by omega
  have hi := Int.le_of_dvd lo bad
  omega

def cycleLoss (m : ℕ) : ℝ :=
  ((((↑(3^m:ℕ):ℝ)⁻¹)^(2*m+1))^2)/(4 * Real.log 2)

theorem cycleLoss_pos (m : ℕ) : 0 < cycleLoss m := by
  unfold cycleLoss
  have := log_two_pos
  positivity

theorem drop (p q : ℤ) (k m : ℕ) (large : 2*widthCost p q+1 < 3^m) :
    residueCost p q (k+m) ≤ residueCost p q k + ((m:ℝ)*exponent - cycleLoss m) := by
  have odd : Odd (3^m:ℕ) := (by decide : Odd (3:ℕ)).pow
  let c := projectedCarry p q k m
  obtain ⟨z,h⟩ := shift_deviation odd c (carry_hole p q k m large) p q m
  refine (chunk_upper p q k m).trans (add_le_add le_rfl ?_)
  have d := deficit (shifted c p q m) z
    (show 0 ≤ ((↑(3^m:ℕ):ℝ)⁻¹)^(2*m+1) by positivity) (by rw [ZMod.card];exact h)
  rw [ZMod.card,logSize,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,mul_div_assoc] at d
  unfold cycleLoss exponent
  push_cast
  exact d

/-! ## Strict upper bound and effective recovery -/

def loses (p q : ℤ) (m : ℕ) (loss : ℝ) :=
  ∀ k, residueCost p q (k+m) ≤ residueCost p q k + ((m:ℝ)*exponent - loss)

theorem successive_blocks (p q : ℤ) {m : ℕ} {loss : ℝ} (step : loses p q m loss)
    (t : ℕ) :
    residueCost p q (m*t) ≤ t*((m:ℝ)*exponent - loss) := by
  induction t with
  | zero =>
    rw [Nat.mul_zero,Nat.cast_zero,zero_mul]
    simpa using residue_cap p q 0
  | succ t ih =>
    rw [Nat.mul_succ,Nat.cast_succ,add_mul,one_mul]
    exact (step (m*t)).trans (add_le_add ih le_rfl)

theorem block_positive {p q : ℤ} {m : ℕ} (large : 2*widthCost p q+1 < 3^m) :
    0 < m := by
  by_contra! bad
  rw [show m = 0 by omega,pow_zero] at large
  omega

theorem upper_gap {p q : ℤ} (nz : p ≠ 0 ∨ q ≠ 0) {m : ℕ}
    {loss : ℝ} (pos : 0 < m) (step : loses p q m loss) :
    projected third bias source (kernel p q) ≤ 1 - loss / m / exponent := by
  have multiple : Tendsto (fun t : ℕ => m*t) atTop atTop :=
    tendsto_atTop_mono (fun t => Nat.le_mul_of_pos_left t pos) tendsto_id
  have limit := (tendsto_const_nhds (x:=1 - loss / m / exponent)).add
      ((carry_zero p q).comp multiple)
  rw [add_zero] at limit
  apply ge_of_tendsto limit
  filter_upwards [eventually_gt_atTop (0:ℕ)] with t ht
  have rise := (cost_upper p q (m*t)).trans
    (add_le_add (successive_blocks p q step t) le_rfl)
  refine (bracket nz (Nat.mul_pos pos ht)).2.1.trans ?_
  refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right rise
    (Nat.cast_nonneg _)) exponent_pos.le).trans_eq ?_
  simp only [Function.comp_apply,Nat.cast_mul]
  have pm : 0 < (m:ℝ) := by positivity
  have pt : 0 < (t:ℝ) := by positivity
  have pe := exponent_pos
  field_simp

theorem integer_drop {p q : ℤ} (nz : p ≠ 0 ∨ q ≠ 0) :
    projected third bias source (kernel p q) < 1 := by
  let m := 2*widthCost p q+1
  have small : 2*widthCost p q+1 < 3^m := Nat.lt_pow_self (by decide : (1:ℕ)<3)
  apply (upper_gap nz (block_positive small) (loss:=cycleLoss m) (fun k => drop p q k m small)).trans_lt
  have hm : 0 < (m:ℝ) := by exact_mod_cast block_positive small
  exact sub_lt_self _ (div_pos (div_pos (cycleLoss_pos m) hm) exponent_pos)

theorem strict_test (V : AxisLine) (r : finrank ℝ V = 1) :
    (projected third bias source V < 1 ↔ integerLine V) ∧
    (projected third bias source V = 1 ↔ ¬integerLine V) ∧
    (projected third bias source V < 1 ↔ ∃ N, determines N V) := by
  have low : integerLine V → projected third bias source V < 1 := by
    rintro ⟨p,q,nz,rfl⟩
    exact integer_drop nz
  have high (h : ¬integerLine V) : projected third bias source V = 1 :=
    free_dimension r (fun _ a => h (integer_of_hit r a))
  have eq : projected third bias source V < 1 ↔ integerLine V :=
    ⟨fun h => by_contra (fun u => h.ne (high u)),low⟩
  exact ⟨eq,⟨fun h e => (low e).ne h,high⟩,eq.trans (finite_decision V r).symm⟩

/-- The inequality gives a finite upper bound on recovery time using
a uniform entropy loss in the residue blocks. -/
theorem recovery {p q : ℤ} (nz : p ≠ 0 ∨ q ≠ 0) {m n : ℕ}
    {loss : ℝ} (pos : 0 < m) (step : loses p q m loss) (hn : 0 < n)
    (enough : (m:ℝ) * allowance p q < n * loss) :
    let V := kernel p q
    trial source third bias V n V < 1 ∧
      (∀ X, best source third bias V (projected third bias source V) X ↔ X = V) ∧
      ∀ X, V ≤ X → (average third (trial source third bias V n) X =
        optimum source third bias V n ↔ X = V) := by
  have below : trial source third bias (kernel p q) n (kernel p q) < 1 := by
    have pm : 0 < (m:ℝ) := by exact_mod_cast pos
    have pn : 0 < (n:ℝ) := by positivity
    have gap : allowance p q / n / exponent < loss / m / exponent := by
      apply div_lt_div_of_pos_right _ exponent_pos
      rw [div_lt_div_iff₀ pn pm,mul_comm,mul_comm loss]
      exact enough
    have h := bracket nz hn
    rw [scaled_trial]
    linarith only [h.1,h.2.2,gap,upper_gap nz pos step]
  have proper : kernel p q ≠ ⊤ := by
    intro top
    have r := kernel_rank nz
    rw [top,finrank_top] at r
    simp [Bit] at r
  have chi : 0 < Natural.chi source third := by rw [contraction];exact exponent_pos
  have report := spanning_formula (ρ := fun _ : Digit => (1:ℝ)/3)
    (U := fun _ => (1 : Module.End ℝ E)) (by intros;norm_num)
    (by intros;norm_num) (by intros;rfl) source Dyadic.positive bias spans
  exact ⟨below,certify chi (stable _) proper (report.2.2 _ (stable _)) hn.ne'
    ⟨le_rfl,stable _⟩ (below.trans_le (one_le_barrier chi bias (stable _) proper))⟩

/-! ## Nested bounds from one-step increments -/

def stepCost (f : ℕ → ℝ) (n : ℕ) := f (n+1) - f n

theorem rises (p q : ℤ) : Monotone (stepCost (residueCost p q)) := by
  apply monotone_nat_of_le_succ
  intro n
  let e := cutWord 1 (n+1)
  have a (x y : Word Digit (1+(n+1))) (equal : (e x).1 = (e y).1)
      (depth : ℕ) :
      residue p q depth (e x).2 = residue p q depth (e y).2 ↔
        residue p q (depth+1) x = residue p q (depth+1) y := by
    change label p q (e x).2 ≡ label p q (e y).2 [ZMOD 3^depth] ↔
      label p q x ≡ label p q y [ZMOD 3^(depth+1)]
    dsimp [e] at equal ⊢
    rw [Int.modEq_iff_dvd,Int.modEq_iff_dvd,paste_cost p q 1 (n+1) x,
      paste_cost p q 1 (n+1) y,equal,add_sub_add_left_eq_sub,←mul_sub,pow_one,
      pow_succ',mul_dvd_mul_iff_left (by norm_num : (3:ℤ)≠0)]
  have h := local_gain e (residue p q n) (residue p q (n+1))
    (residue p q (n+1)) (residue p q (n+2))
    (fun _ _ => residue_step)
    (fun x y same => (a x y same n).mp)
    (fun x y same _ => (a x y same (n+1)).mpr)
  change bitsAt p q (n+1) (n+1) - bitsAt p q (n+1) n ≤
    bitsAt p q (1+(n+1)) (n+2) - bitsAt p q (1+(n+1)) (n+1) at h
  rw [Nat.add_comm 1 (n+1),low_cost p q n 1,low_cost p q (n+1) 1] at h
  exact h

def tagged (p q : ℤ) {n : ℕ} (x : Word Digit (n+1)) :=
  (x 0, label p q x)

theorem tagged_info (p q : ℤ) (n : ℕ) :
    info (tagged p q (n:=n)) = CutOverlaps.bits (Fintype.card Digit:ℝ)⁻¹ + blockCost p q n := by
  rw [blockCost,←kept_info]
  symm
  refine transport (Fin.consEquiv (fun _ : Fin (n+1) => Digit)) _ _ ?_
  rintro ⟨u,x⟩ ⟨v,y⟩
  change (u,label p q x) = (v,label p q y) ↔
    ((Fin.cons u x : Word Digit (n+1)) 0,label p q (Fin.cons u x : Word Digit (n+1))) =
      ((Fin.cons v y : Word Digit (n+1)) 0,label p q (Fin.cons v y : Word Digit (n+1)))
  simp only [Fin.cons_zero,Prod.mk.injEq,label_cons]
  by_cases h : u = v
  · subst v
    simp only [true_and,add_left_inj]
    unfold label
    constructor <;> intro e <;> linarith
  simp [h]

theorem falls (p q : ℤ) : Antitone (stepCost (blockCost p q)) := by
  apply antitone_nat_of_succ_le
  intro n
  let e := (cutWord (n+1) 1).trans (Equiv.prodComm _ _)
  have a (x y : Word Digit (n+1+1)) (same : (e x).1 = (e y).1) :
      label p q x = label p q y ↔ label p q (e x).2 = label p q (e y).2 := by
    change (cutWord (n+1) 1 x).2 = (cutWord (n+1) 1 y).2 at same
    rw [paste_cost p q (n+1) 1 x,paste_cost p q (n+1) 1 y,same,add_left_inj]
    rfl
  have fst (x : Word Digit (n+1+1)) : (e x).2 0 = x 0 := by
    let w := cutWord (n+1) 1 x
    have h : Fin.append w.1 w.2 = x := (Fin.appendEquiv (α:=Digit) (n+1) 1).apply_symm_apply _
    have eq := congrFun h (Fin.castAdd 1 (0:Fin (n+1)))
    rw [Fin.append_left] at eq
    exact eq
  have h := local_gain e (label p q) (tagged p q) (label p q) (tagged p q)
    (fun _ _ same => (Prod.mk.inj same).2)
    (fun x y same => (a x y same).mpr)
    (fun x y same _ eq => Prod.ext (by simp only [tagged];rw [fst,fst];exact (Prod.mk.inj eq).1)
      ((a x y same).mp (Prod.mk.inj eq).2))
  rw [tagged_info,tagged_info] at h
  unfold stepCost
  unfold blockCost at *
  linarith only [h]

section Slopes

theorem below_average {f : ℕ → ℝ} (h : Monotone (stepCost f)) (k : ℕ) :
    f (k+1) - f 0 ≤ (↑(k+1:ℕ):ℝ) * stepCost f k := by
  suffices ∀ n : ℕ, n ≤ k+1 → f n - f 0 ≤ (n:ℝ)*stepCost f k from this (k+1) le_rfl
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro b
    have a := ih (by omega)
    have e := h (show n ≤ k by omega)
    rw [Nat.cast_succ,add_mul,one_mul]
    unfold stepCost at *
    linarith only [a,e]

theorem rate_above {f g : ℕ → ℝ} (h : Monotone (stepCost f))
    (le : ∀ n, f n ≤ g n) {D : ℝ}
    (lim : Tendsto (fun n : ℕ => g n / n / exponent) atTop (𝓝 D)) (k : ℕ) :
    stepCost f k / exponent ≤ D := by
  let slope := stepCost f k
  let A := f k - k*slope
  have support (n : ℕ) (hk : k ≤ n) : (n:ℝ)*slope + A ≤ f n := by
    induction n, hk using Nat.le_induction with
    | base => unfold A;linarith
    | succ n hn ih =>
      have rise : slope ≤ f (n+1)-f n := h hn
      rw [Nat.cast_succ,add_mul,one_mul]
      linarith only [rise,ih]
  have v : Tendsto (fun n : ℕ => A / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have w := ((tendsto_const_nhds (x:=slope)).add v).div_const exponent
  rw [add_zero] at w
  apply le_of_tendsto_of_tendsto w lim
  filter_upwards [eventually_ge_atTop k,eventually_gt_atTop (0:ℕ)] with n hn pos
  apply div_le_div_of_nonneg_right _ exponent_pos.le
  change slope + A/(n:ℝ) ≤ _
  have a : (n:ℝ) ≠ 0 := by positivity
  field_simp
  linarith only [support n hn,le n]

theorem mirror {f : ℕ → ℝ} (h : Antitone (stepCost f)) :
    Monotone (stepCost (fun n => -f n)) := by
  intro i j le
  have a := h le
  simp only [stepCost] at *
  linarith only [a]

theorem empty_cost (p q : ℤ) : blockCost p q 0 = 0 := by
  simp [blockCost,info,atom,label,val3,CutOverlaps.bits]

theorem mean_steps (p q : ℤ) (k : ℕ) :
    residueCost p q (k+1) / (↑(k+1:ℕ):ℝ) ≤ stepCost (residueCost p q) k ∧
    stepCost (blockCost p q) k ≤ blockCost p q (k+1) / (↑(k+1:ℕ):ℝ) := by
  have a := below_average (rises p q) k
  have b := below_average (mirror (falls p q)) k
  have z : residueCost p q 0 ≤ 0 := by simpa using residue_cap p q 0
  have pos : 0 < (↑(k+1:ℕ):ℝ) := by positivity
  rw [div_le_iff₀ pos,le_div_iff₀ pos]
  constructor
  · linarith only [z,a]
  simp only [empty_cost,stepCost] at b ⊢
  linarith only [b]

theorem step_bracket {p q : ℤ} (nz : p ≠ 0 ∨ q ≠ 0) (k : ℕ) :
    let D := projected third bias source (kernel p q)
    let low := stepCost (residueCost p q) k / exponent
    let high := stepCost (blockCost p q) k / exponent
    residueCost p q (k+1) / (↑(k+1:ℕ):ℝ) / exponent ≤ low ∧
    low ≤ D ∧ D ≤ high ∧ high ≤ blockCost p q (k+1) / (↑(k+1:ℕ):ℝ) / exponent ∧
    high - low ≤ allowance p q / (↑(k+1:ℕ):ℝ) / exponent := by
  have h := trial_limit source third bias (kernel p q) (stable (kernel p q))
  simp only [integer_value nz,scaled_trial] at h
  have rise := rate_above (rises p q) (fun n => bitsAt_le p q n n) h k
  have neg := h.neg
  simp only [←neg_div] at neg
  have fall := rate_above (mirror (falls p q)) (fun _ => le_rfl) neg k
  have u := div_le_div_of_nonneg_right (mean_steps p q k).1 exponent_pos.le
  have v := div_le_div_of_nonneg_right (mean_steps p q k).2 exponent_pos.le
  refine ⟨u,rise,?_,v,(sub_le_sub v u).trans (bracket nz (Nat.succ_pos k)).2.2⟩
  simp only [stepCost] at fall ⊢
  rw [show -blockCost p q (k+1) - -blockCost p q k =
    -(blockCost p q (k+1) - blockCost p q k) by ring,neg_div] at fall
  exact neg_le_neg_iff.mp fall

/-- The increment bounds spend a summable total width.  At a fixed normal,
their width is little-o of the reciprocal block length. -/
theorem summable_width {p q : ℤ} (nz : p ≠ 0 ∨ q ≠ 0) :
    let w := fun i => stepCost (blockCost p q) i - stepCost (residueCost p q) i
    (∃ c : ℝ, c ≤ allowance p q ∧ HasSum w c) ∧
      Tendsto (fun n : ℕ => (↑(n+1 : ℕ) : ℝ) * w n) atTop (𝓝 0) := by
  let w := fun i => stepCost (blockCost p q) i - stepCost (residueCost p q) i
  have nonneg (n : ℕ) : 0 ≤ w n := by
    have h := step_bracket nz n
    exact sub_nonneg.mpr ((div_le_div_iff_of_pos_right exponent_pos).mp
      (h.2.1.trans h.2.2.1))
  have decreasing : Antitone w :=
    fun _ _ h => sub_le_sub (falls p q h) (rises p q h)
  let total := fun n => ∑ i ∈ Finset.range n, w i
  have mono : Monotone total := by
    apply monotone_nat_of_le_succ
    intro n
    simp only [total, Finset.sum_range_succ]
    exact le_add_of_nonneg_right (nonneg n)
  have bound (n : ℕ) : total n ≤ allowance p q := by
    have zero : residueCost p q 0 = 0 := by
      simp [residueCost, bitsAt, info, atom, residue, label, val3, CutOverlaps.bits]
    unfold total w stepCost
    rw [Finset.sum_sub_distrib, Finset.sum_range_sub (blockCost p q),
      Finset.sum_range_sub (residueCost p q), empty_cost, zero, sub_zero, sub_zero]
    linarith only [cost_upper p q n]
  have limit := tendsto_atTop_ciSup mono
    (show BddAbove (Set.range total) from ⟨allowance p q, by
      rintro _ ⟨n, rfl⟩
      exact bound n⟩)
  refine ⟨⟨_, ciSup_le bound, (hasSum_iff_tendsto_nat_of_nonneg nonneg _).mpr limit⟩, ?_⟩
  have halves : Tendsto (fun n : ℕ => n / 2) atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [eventually_ge_atTop (2*k)] with n hn
    change k ≤ n / 2
    omega
  have excess := (limit.comp (tendsto_add_atTop_nat 1)).sub (limit.comp halves)
  have small := excess.const_mul (2:ℝ)
  rw [sub_self, mul_zero] at small
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds small
    (fun n => mul_nonneg (Nat.cast_nonneg _) (nonneg n)) ?_
  intro n
  change (↑(n+1 : ℕ) : ℝ) * w n ≤ 2 * (total (n+1) - total (n/2))
  have tail (j : ℕ) (lo : n/2 ≤ j) (hi : j ≤ n+1) :
      ((j : ℝ) - (↑(n/2 : ℕ) : ℝ)) * w n ≤ total j - total (n/2) := by
    induction j, lo using Nat.le_induction with
    | base => simp
    | succ j _ ih =>
      have added : total (j+1) = total j + w j := Finset.sum_range_succ w j
      rw [added, Nat.cast_succ]
      linarith only [ih (by omega), decreasing (show j ≤ n by omega)]
  have length : (↑(n+1 : ℕ) : ℝ) ≤ 2 * ((↑(n+1 : ℕ) : ℝ) - (↑(n/2 : ℕ) : ℝ)) := by
    have h : 2 * (↑(n/2 : ℕ) : ℝ) ≤ (↑(n+1 : ℕ) : ℝ) := by
      exact_mod_cast (show 2*(n/2) ≤ n+1 by omega)
    linarith only [h]
  refine (mul_le_mul_of_nonneg_right length (nonneg n)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (tail (n+1) (by omega) le_rfl) (by norm_num)

end Slopes

/-! ## Exact arithmetic at the switch -/

section Counts

variable {A B : Type} [Fintype A]

def fibre (f : A → B) (x : A) : ℕ := (Finset.univ.filter fun y => f y = f x).card

def massProduct (f : A → B) := ∏ x, fibre f x

theorem fibre_pos (f : A → B) (x : A) : 0 < fibre f x :=
  Finset.card_pos.mpr ⟨x,by simp⟩

theorem massProduct_pos (f : A → B) : 0 < massProduct f :=
  Finset.prod_pos fun _ _ => fibre_pos _ _

theorem counted_atom (f : A → B) (x : A) :
    atom f x = (fibre f x:ℝ) / Fintype.card A := by
  rw [atom,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,div_eq_mul_inv]
  rfl

theorem entropy_log [Nonempty A] (f : A → B) :
    (Fintype.card A:ℝ) * info f * Real.log 2 =
      Real.log (↑((Fintype.card A)^(Fintype.card A)):ℝ) - Real.log (massProduct f) := by
  have pos : 0 < (Fintype.card A:ℝ) := by positivity
  have log2 := log_two_pos
  have e (x : A) : CutOverlaps.bits (atom f x) =
      (Real.log (Fintype.card A) - Real.log (fibre f x)) / Real.log 2 := by
    have z : 0 < (fibre f x:ℝ) := by exact_mod_cast fibre_pos f x
    rw [CutOverlaps.bits,counted_atom,Real.log_div z.ne' pos.ne',neg_sub]
  have u : (∑ x, Real.log (fibre f x)) = Real.log (massProduct f) := by
    rw [massProduct,Nat.cast_prod,Real.log_prod]
    exact fun x _ => by exact_mod_cast (fibre_pos f x).ne'
  simp only [info,e,←Finset.mul_sum,←Finset.sum_div,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,u,Nat.cast_pow,Real.log_pow]
  field_simp

end Counts

def labelsProduct (p q : ℤ) (n : ℕ) := massProduct (label p q (n:=n))

def leftCount (n : ℕ) : ℕ := (4^n)^(4^n:ℕ)

def rightCount (p q : ℤ) (n : ℕ) : ℕ := (3^n)^(4^n:ℕ) * labelsProduct p q n

theorem no_tie (p q : ℤ) {n : ℕ} (hn : 0 < n) :
    leftCount n ≠ rightCount p q n := by
  intro eq
  have dvd : 3 ∣ rightCount p q n :=
    dvd_mul_of_dvd_left (dvd_pow (dvd_pow_self 3 hn.ne') (by positivity : (4^n:ℕ) ≠ 0)) _
  rw [←eq] at dvd
  exact (by decide : ¬(3:ℕ) ∣ 4)
    (Nat.prime_three.dvd_of_dvd_pow (Nat.prime_three.dvd_of_dvd_pow dvd))

theorem trial_counts (p q : ℤ) {n : ℕ} (hn : 0 < n) :
    let score := trial source third bias (kernel p q) n (kernel p q)
    (score < 1 ↔ leftCount n < rightCount p q n) ∧
      (1 < score ↔ rightCount p q n < leftCount n) := by
  have size : Fintype.card (Word Digit n) = 4^n := by simp [Word,Digit,Bit]
  have e := entropy_log (label p q (n:=n))
  rw [size] at e
  have hl : 0 < (leftCount n:ℝ) := by unfold leftCount;positivity
  have prodpos : 0 < (labelsProduct p q n:ℝ) := by exact_mod_cast massProduct_pos _
  have hr : 0 < (rightCount p q n:ℝ) := by
    rw [rightCount,Nat.cast_mul]
    exact mul_pos (by positivity) prodpos
  have eq : Real.log (rightCount p q n) =
      (↑(4^n:ℕ):ℝ)*n*Real.log 3 + Real.log (labelsProduct p q n) := by
    rw [rightCount,Nat.cast_mul,Real.log_mul (by positivity) prodpos.ne',Nat.cast_pow,
      Real.log_pow,Nat.cast_pow (α:=ℝ) (m:=3) (n:=n),Nat.cast_ofNat,Real.log_pow,mul_assoc]
  change (↑(4^n:ℕ):ℝ) * blockCost p q n * Real.log 2 =
    Real.log (leftCount n) - Real.log (labelsProduct p q n) at e
  have l : (leftCount n < rightCount p q n) ↔
      Real.log (leftCount n) < Real.log (rightCount p q n) := by
    rw [Real.log_lt_log_iff hl hr,Nat.cast_lt]
  have r : (rightCount p q n < leftCount n) ↔
      Real.log (rightCount p q n) < Real.log (leftCount n) := by
    rw [Real.log_lt_log_iff hr hl,Nat.cast_lt]
  dsimp only
  have pos : 0 < (n:ℝ) := by positivity
  have a : 0 < (↑(4^n:ℕ):ℝ) := by positivity
  rw [l,r,eq,scaled_trial,div_lt_iff₀ exponent_pos,lt_div_iff₀ exponent_pos,one_mul,
    div_lt_iff₀ pos,lt_div_iff₀ pos,exponent,div_mul_eq_mul_div,lt_div_iff₀ log_two_pos,
    div_lt_iff₀ log_two_pos]
  constructor <;> rw [← mul_lt_mul_iff_right₀ a] <;> constructor <;> intro u <;> linarith only [e,u]

theorem irreversible (p q : ℤ) {n m : ℕ} (hn : 0 < n) (le : n ≤ m) :
    trial source third bias (kernel p q) m (kernel p q) ≤
      trial source third bias (kernel p q) n (kernel p q) := by
  rw [scaled_trial,scaled_trial]
  apply div_le_div_of_nonneg_right _ exponent_pos.le
  induction m, le using Nat.le_induction with
  | base => exact le_rfl
  | succ m h ih =>
    have e := (mean_steps p q m).2
    have pos : 0 < (m:ℝ) := by exact_mod_cast hn.trans_le h
    have step : 0 < (↑(m+1:ℕ):ℝ) := by positivity
    apply le_trans _ ih
    rw [div_le_div_iff₀ step pos]
    rw [stepCost,le_div_iff₀ step] at e
    rw [Nat.cast_succ] at e ⊢
    linarith only [e]

theorem plane_trial {T : AxisLine} (r : finrank ℝ T = 1) (n : ℕ) :
    trial source third bias T n ⊤ = 1 := by
  have h := upper_cost 0 n
  rw [trial,base_rank] at h
  rw [trial,r]
  exact h

theorem strict_winner {n : ℕ} {T Y : AxisLine} (covers : T ≤ Y)
    (strict : ∀ V : AxisLine, T ≤ V → V ≠ Y →
      trial source third bias T n Y < trial source third bias T n V) :
    ∀ V, T ≤ V →
      (average third (trial source third bias T n) V =
        optimum source third bias T n ↔ V = Y) := by
  obtain ⟨X,x,_,e,h,_⟩ := selector source third bias legal.positive (stable T) n
  have low := h.2 (show trial source third bias T n Y ∈
    values source third bias T n from ⟨Y,covers,average_fixed _ (stable _)⟩)
  have eq : X = Y := by
    by_contra ne
    exact (strict X x ne).not_ge (e.trans_le low)
  rw [eq] at e
  intro V v
  rw [average_fixed _ (stable _),←e]
  exact ⟨fun cost => by_contra fun ne => (strict V v ne).ne' cost,fun h => h.symm ▸ rfl⟩

theorem counts_select {p q : ℤ} (nz : p ≠ 0 ∨ q ≠ 0) {n : ℕ} (hn : 0 < n) :
    let V := kernel p q
    ∀ X, V ≤ X → (average third (trial source third bias V n) X =
      optimum source third bias V n ↔ X = if leftCount n < rightCount p q n then V else ⊤) := by
  dsimp only
  have r := kernel_rank nz
  rcases lt_or_gt_of_ne (no_tie p q hn) with a|a
  · rw [if_pos a]
    apply strict_winner le_rfl
    intro Y le ne
    rw [(above_line r le).resolve_left ne,plane_trial r]
    exact (trial_counts p q hn).1.mpr a
  rw [if_neg a.not_gt]
  apply strict_winner le_top
  intro Y le ne
  rw [(above_line r le).resolve_right ne,plane_trial r]
  exact (trial_counts p q hn).2.mpr a

/-- For each nonzero integer normal there is a first successful length.
The comparison is strict on both sides and can never reverse. -/
theorem exact_switch {p q : ℤ} (nz : p ≠ 0 ∨ q ≠ 0) :
    let V := kernel p q
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, 0 < n →
      (N ≤ n ↔ leftCount n < rightCount p q n) ∧
      (∀ X, V ≤ X → (average third (trial source third bias V n) X =
        optimum source third bias V n ↔ X = if N ≤ n then V else ⊤)) := by
  dsimp only
  have lim := trial_limit source third bias (kernel p q) (stable (kernel p q))
  rw [integer_value nz] at lim
  have ex : ∃ n : ℕ, 0 < n ∧ leftCount n < rightCount p q n := by
    obtain ⟨n,hn,e⟩ := ((eventually_gt_atTop (0:ℕ)).and
      (lim.eventually (gt_mem_nhds (integer_drop nz)))).exists
    exact ⟨n,hn,(trial_counts p q hn).1.mp e⟩
  let N := Nat.find ex
  obtain ⟨pos,first⟩ := Nat.find_spec ex
  refine ⟨N,pos,fun n hn => ?_⟩
  have criteria : N ≤ n ↔ leftCount n < rightCount p q n :=
    ⟨fun le => (trial_counts p q hn).1.mp ((irreversible p q pos le).trans_lt
      ((trial_counts p q pos).1.mpr first)),fun h => Nat.find_min' ex ⟨hn,h⟩⟩
  refine ⟨criteria,fun X cover => ?_⟩
  simpa only [criteria] using counts_select nz hn X cover

end Isolation
end CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed
end
