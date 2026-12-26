import TernaryProjections.Recovery

/-!
# The third dimension of a real Cantor projection

A uniform gap above the shifted doubles follows from three observations
on at most five digit pairs. The open-ended search over integer normals
reduces to seven finite checks. The last theorem is for the law of the
real random series, including irrational coefficients.
-/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module Cells Orbit CompactTurn Cone Dyadic Line

namespace Isolation.ThirdValue

section Table

/-! ## Finite entropy certificates

Enumerate each word once. Sorting into binary buckets before counting
does not change the multiplicity of any element. This avoids building
the full equivalence relation on 1024 words in the kernel. -/

variable {m : ℕ}

def consPair (a b : Bit) (w : Word Digit m) : Word Digit (m+1) :=
  Fin.cons ![a,b] w

def table : (m : ℕ) → List (Word Digit m)
  | 0 => [Fin.elim0]
  | m+1 =>
    let l := table m
    l.map (consPair 0 0) ++ l.map (consPair 0 1) ++
      (l.map (consPair 1 0) ++ l.map (consPair 1 1))

theorem prod_table {M : Type} [CommMonoid M] (f : Word Digit m → M) :
    ((table m).map f).prod = ∏ x, f x := by
  induction m with
  | zero =>
    have eq : (Finset.univ : Finset (Word Digit 0)) = {Fin.elim0} :=
      Finset.univ_unique.trans (by congr 1)
    rw [eq, Finset.prod_singleton]
    simp [table]
  | succ m ih =>
    let e := (Equiv.prodCongr digitEquiv.symm (Equiv.refl (Word Digit m))).trans
      (Fin.consEquiv (fun _ => Digit))
    rw [← e.prod_comp f, Fintype.prod_prod_type, Fintype.prod_prod_type,
      Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two]
    simp only [table, List.map_append, List.prod_append, List.map_map, ih]
    rfl

def rawProduct (l : List ℤ) := (l.map (fun i => l.count i)).prod

theorem count_table (f : Word Digit m → ℤ) (x : Word Digit m) :
    ((table m).map f).count (f x) = fibre f x := by
  have count (l : List (Word Digit m)) :
      (l.map f).count (f x) = (l.map (fun y => if f y = f x then 1 else 0)).sum := by
    induction l with
    | nil => rfl
    | cons a l h => by_cases e : f a = f x <;> simp [h, e, Nat.add_comm]
  let g := fun y => if f y = f x then (1:ℕ) else 0
  have sums : ((table m).map g).sum = ∑ y, g y := by
    have u := prod_table (fun y => Multiplicative.ofAdd (g y))
    exact congrArg Multiplicative.toAdd u
  rw [count, sums]
  simp only [g, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, fibre, Nat.cast_id]
  congr 1
  ext y
  simp

theorem split_product (p : ℤ → Bool) (l : List ℤ) :
    rawProduct (l.filter p) * rawProduct (l.filter fun a => !(p a)) = rawProduct l := by
  have eq (r : ℤ → Bool) :
      rawProduct (l.filter r) = ((l.filter r).map (fun x => l.count x)).prod := by
    apply congrArg List.prod
    apply List.map_congr_left
    intro x hx
    apply List.count_filter
    exact (List.mem_filter.mp hx).2
  rw [eq, eq, rawProduct]
  clear eq
  generalize (fun a => l.count a) = f
  induction l with
  | nil => simp
  | cons x l ih =>
    cases h : p x <;> simp [h, ← ih] <;> ac_rfl

def buckets : ℕ → List ℤ → ℕ
  | 0, l => rawProduct l
  | d+1, l =>
    let test := fun a : ℤ => a / (2:ℤ)^d % 2 == 0
    buckets d (l.filter test) * buckets d (l.filter fun a => !(test a))

theorem buckets_eq (d : ℕ) (l : List ℤ) : buckets d l = rawProduct l := by
  induction d generalizing l with
  | zero => rfl
  | succ d ih => simp only [buckets, ih, split_product]

def productFor (f : Word Digit m → ℤ) := buckets 6 ((table m).map f)

theorem product_eq (f : Word Digit m → ℤ) : productFor f = massProduct f := by
  rw [productFor, buckets_eq, rawProduct, List.map_map, prod_table]
  exact Finset.prod_congr rfl fun x _ => count_table f x

abbrev Pattern (m : ℕ) := Word Digit m → ℤ

def nextKey (h g : Pattern m) (w : Word Digit m) := 3 * h w + g w % 3

def floorRate : ℝ := 9718 / 10000 * exponent

open FourDigits in
def test (h g : Pattern m) : Bool :=
  decide (9718 * 4^m * FourDigits.high 24 3 + 10000 * FourDigits.high 24 (productFor (nextKey h g)) <
    10000 * FourDigits.low 24 (productFor h))

open FourDigits in
theorem certified {h g : Pattern m} (ok : test h g = true) :
    floorRate < info (nextKey h g) - info h := by
  let f := nextKey h g
  let n := Fintype.card (Word Digit m)
  have size : n = 4^m := by simp [n, Digit, Bit]
  rw [test, decide_eq_true_eq, product_eq, product_eq, ← size] at ok
  have plane (v : Pattern m) :
      (FourDigits.low 24 (massProduct v):ℝ) ≤ (2:ℝ)^24 * (Real.log (massProduct v) / Real.log 2) ∧
      (2:ℝ)^24 * (Real.log (massProduct v) / Real.log 2) ≤ FourDigits.high 24 (massProduct v) := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using log_bounds 24 _ (massProduct_pos v)
  have three : (2:ℝ)^24 * exponent ≤ FourDigits.high 24 3 := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat,exponent] using (log_bounds 24 3 (by decide)).2
  have re : (9718:ℝ) * n * FourDigits.high 24 3 + 10000 * FourDigits.high 24 (massProduct f) <
      10000 * FourDigits.low 24 (massProduct h) := by exact_mod_cast ok
  have log_diff :
      Real.log (massProduct h) / Real.log 2 - Real.log (massProduct f) / Real.log 2 =
        (n:ℝ) * (info f - info h) := by
    rw [← sub_div, div_eq_iff log_two_pos.ne']
    unfold n
    linarith only [entropy_log h,entropy_log f]
  have top := mul_le_mul_of_nonneg_left three (by positivity : 0 ≤ (9718:ℝ) * n)
  have hn : (0:ℝ) < n := by rw [size]; positivity
  change (9718:ℝ) / 10000 * exponent < info f - info h
  apply lt_of_mul_lt_mul_left _ hn.le
  rw [← log_diff]
  linarith only [top, re, (plane h).1, (plane f).2]

/-! ## The three observation schemes, from three to five digit pairs -/

def x (w : Word Digit m) (i : Fin m) : ℤ := (w i 0).val
def y (w : Word Digit m) (i : Fin m) : ℤ := (w i 1).val
def c (w : Word Digit m) (i : Fin m) : ℤ := x w i + y w i

def base3 (w : Word Digit 3) := x w 0 - 2*y w 0 + 3*(x w 1 - 2*y w 1)
def low3 (w : Word Digit 3) := base3 w % 9
def high3 (s : ℤ) (w : Word Digit 3) := c w 2 + s*y w 0 + base3 w / 9

def low4 (w : Word Digit 4) :=
  c w 0 + 3*(x w 1 - y w 0) + 9*y w 1 + 18*c w 2
def high4 (s : ℤ) (w : Word Digit 4) := c w 3 - y w 2 + s*y w 0

def carry5 (w : Word Digit 5) := c w 4 - y w 3
def low5 (w : Word Digit 5) :=
  c w 0 + 3*(c w 1 - y w 0) + 12*c w 3 + 36*(carry5 w % 3)
def high5 (s : ℤ) (w : Word Digit 5) := c w 2 - y w 1 + s*y w 0 + carry5 w / 3

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
theorem checks :
    test low3 (high3 1) = true ∧ test low3 (high3 (-1)) = true ∧
    test low4 (high4 1) = true ∧ test low4 (high4 (-1)) = true ∧
    test low5 (high5 1) = true ∧ test low5 (high5 (-1)) = true ∧
    test low5 (high5 0) = true := by
  decide +kernel

end Table

section Selected

/-! ## Restrict the observation to selected coordinates -/

variable {m n : ℕ}

abbrev Unused (i : Fin m ↪ Fin n) := {j : Fin n // j ∉ Set.range i} → Bit

def order (i : Fin m ↪ Fin n) : Fin m ⊕ {j : Fin n // j ∉ Set.range i} ≃ Fin n :=
  (Equiv.sumCongr (Equiv.ofInjective i i.injective) (Equiv.refl _)).trans
    (Equiv.sumCompl (· ∈ Set.range i))

def pick (i : Fin m ↪ Fin n) : Row n ≃ Unused i × Row m :=
  (Equiv.arrowCongr (order i).symm (Equiv.refl Bit)).trans
    ((Equiv.sumArrowEquivProdArrow _ _ _).trans (Equiv.prodComm _ _))

def scan (i j : Fin m ↪ Fin n) :
    Word Digit n ≃ (Unused i × Unused j) × Word Digit m :=
  (rows n).trans ((Equiv.prodCongr (pick i) (pick j)).trans
    ((Equiv.prodProdProdComm _ _ _ _).trans (Equiv.prodCongr (Equiv.refl _) (rows m).symm)))

def column (s : Fin m → ℕ) (u : Row m) : ℤ :=
  ∑ h, (3:ℤ)^(s h) * (u h).val

theorem pick_sub {i : Fin m ↪ Fin n} {u v : Row n} (e : (pick i u).1 = (pick i v).1) :
    val3 u - val3 v = column (fun r => (i r).val) (pick i u).2 -
      column (fun r => (i r).val) (pick i v).2 := by
  have parts (z : Row n) : val3 z =
      column (fun r => (i r).val) (pick i z).2 +
        ∑ r : {j : Fin n // j ∉ Set.range i}, (3:ℤ)^r.val.val * ((pick i z).1 r).val := by
    unfold val3
    rw [← (order i).sum_comp, Fintype.sum_sum_type]
    rfl
  rw [parts u, parts v, e, add_sub_add_right_eq_sub]

theorem column_at (s : Fin m → ℕ) (i : Fin m ↪ Fin n) {k b : ℕ}
    (hi : ∀ r, b + (i r).val = k + s r) (p : ℤ) (u : Row m) :
    3^b * p * column (fun r => (i r).val) u = 3^k * (p * column s u) := by
  simp only [column, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  have ep := congrArg (fun d => (3:ℤ)^d) (hi r)
  simp only [pow_add] at ep
  linear_combination p * (u r).val * ep

def pattern (p q : ℤ) (s t : Fin m → ℕ) (w : Word Digit m) : ℤ :=
  p * column s (rows m w).1 + q * column t (rows m w).2

theorem scan_sub (s t : Fin m → ℕ) (i j : Fin m ↪ Fin n) {k a b : ℕ}
    (hi : ∀ r, a + (i r).val = k + s r) (hj : ∀ r, b + (j r).val = k + t r)
    (p q : ℤ) (w z : Word Digit n) (outside : (scan i j w).1 = (scan i j z).1) :
    label (3^a*p) (3^b*q) w - label (3^a*p) (3^b*q) z =
      3^k * (pattern p q s t (scan i j w).2 - pattern p q s t (scan i j z).2) := by
  have left : (pick i (rows n w).1).1 = (pick i (rows n z).1).1 := congrArg (fun z : Unused i × Unused j => z.1) outside
  have right : (pick j (rows n w).2).1 = (pick j (rows n z).2).1 := congrArg (fun z : Unused i × Unused j => z.2) outside
  have eq (w : Word Digit n) : rows m (scan i j w).2 =
      ((pick i (rows n w).1).2, (pick j (rows n w).2).2) :=
    (rows m).apply_symm_apply _
  unfold label pattern
  rw [eq, eq, add_sub_add_comm, ← mul_sub, ← mul_sub, pick_sub left, pick_sub right,
    mul_sub, mul_sub (3^b*q), column_at s i hi, column_at s i hi,
    column_at t j hj, column_at t j hj]
  ring

def place {s : Fin m → ℕ} (hs : Function.Injective s) {a o : ℕ} (ha : a ≤ o)
    (range : ∀ i, o+s i < n) : Fin m ↪ Fin n where
  toFun i := ⟨o+s i-a,by have := range i;omega⟩
  inj' := by
    intro i j e
    apply hs
    have eq : o+s i-a = o+s j-a := congrArg Fin.val e
    omega

theorem place_val {s : Fin m → ℕ} (hs : Function.Injective s) {a o : ℕ} (ha : a ≤ o)
    (range : ∀ i, o+s i < n) (i : Fin m) : a + (place hs ha range i).val = o+s i := by
  change a + (o + s i - a) = _
  omega

/-! ## Moving either row by a finite number of ternary places -/

theorem flat {A : Type} [Fintype A] [Nonempty A] : info (fun _ : A => (0:ℤ)) = 0 := by
  have ne : (Fintype.card A : ℝ) ≠ 0 := by positivity
  simp [info,atom,nsmul_eq_mul,ne,CutOverlaps.bits]

theorem pattern_offset (u v : ℕ) (p q : ℤ) (w : Word Digit m) :
    pattern p q (fun i => u+i.val) (fun i => v+i.val) w = label (3^u*p) (3^v*q) w := by
  have col_eq (a : ℕ) (z : Row m) : column (fun i => a+i.val) z = 3^a * val3 z := by
    simp only [column,val3,pow_add,Finset.mul_sum,mul_assoc]
  rw [pattern,col_eq,col_eq,label]
  ring

theorem block_compare (a b u v : ℕ) (p q : ℤ) (m : ℕ) :
    blockCost (3^u*p) (3^v*q) m ≤ blockCost (3^a*p) (3^b*q) (m+(a+b+u+v)) := by
  let n := m+(a+b+u+v)
  let s : Fin m → ℕ := fun h => u + h.val
  let t : Fin m → ℕ := fun h => v + h.val
  have hs : Function.Injective s := fun i j e => Fin.ext (Nat.add_left_cancel e)
  have ht : Function.Injective t := fun i j e => Fin.ext (Nat.add_left_cancel e)
  have is : ∀ r, a+b+s r < n := by intro r;unfold n s;omega
  have it : ∀ r, a+b+t r < n := by intro r;unfold n t;omega
  have ha : a ≤ a+b := by omega
  have hb : b ≤ a+b := by omega
  let i := place hs ha is
  let j := place ht hb it
  let e := scan i j
  have gain := local_gain e (fun _ => (0:ℤ)) (label (3^u*p) (3^v*q))
    (fun _ => (0:ℤ)) (label (3^a*p) (3^b*q)) (by intros;rfl) (by intros;rfl)
  have bound := gain (by
    intro w z outside _ same
    have h := scan_sub s t i j (place_val hs ha is) (place_val ht hb it) p q w z outside
    rw [same,sub_self] at h
    have eq := (mul_eq_zero.mp h.symm).resolve_left (by positivity)
    rw [sub_eq_zero] at eq
    simpa only [s,t,pattern_offset] using eq)
  rw [flat,flat,sub_zero,sub_zero] at bound
  exact bound

def D (p q : ℤ) : ℝ := projected third bias source (kernel p q)

theorem block_limit {p q : ℤ} (nz : p ≠ 0 ∨ q ≠ 0) :
    Tendsto (fun n : ℕ => blockCost p q n / n / exponent) atTop (𝓝 (D p q)) := by
  have t := trial_limit source third bias (kernel p q) (stable (kernel p q))
  simp only [scaled_trial,integer_value nz] at t
  exact t

theorem rate_compare {p q r s : ℤ} (pq : p ≠ 0 ∨ q ≠ 0) (rs : r ≠ 0 ∨ s ≠ 0)
    (k : ℕ) (le : ∀ m, blockCost p q m ≤ blockCost r s (m+k)) : D p q ≤ D r s := by
  have eps : Tendsto (fun m : ℕ => (k:ℝ) / m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have bound := ((block_limit rs).comp (tendsto_add_atTop_nat k)).mul
    ((tendsto_const_nhds (x := (1:ℝ))).add eps)
  rw [add_zero,mul_one] at bound
  apply le_of_tendsto_of_tendsto (block_limit pq) bound
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m pos
  refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (le m)
    (Nat.cast_nonneg _)) exponent_pos.le).trans_eq ?_
  rw [Function.comp_apply,Nat.cast_add]
  have hm : 0 < (m:ℝ) := by positivity
  have h := exponent_pos
  field_simp

theorem shifts (a b : ℕ) {p q : ℤ} (pq : p ≠ 0 ∨ q ≠ 0) :
    D (3^a*p) (3^b*q) = D p q := by
  have ab : (3:ℤ)^a*p ≠ 0 ∨ (3:ℤ)^b*q ≠ 0 := by simpa using pq
  apply le_antisymm
  · apply rate_compare ab pq (0+0+a+b)
    intro m
    simpa only [pow_zero,one_mul] using block_compare 0 0 a b p q m
  apply rate_compare pq ab (a+b+0+0)
  intro m
  simpa only [pow_zero,one_mul] using block_compare a b 0 0 p q m

end Selected

section Windows

/-! ## The highest digit after a coarse observation -/

variable {m k : ℕ} {p q : ℤ}

def Encodes (p q : ℤ) (k : ℕ) (s : Fin m → ℕ) (h g : Pattern m) :=
  ∃ lowPart : Pattern m, (∀ w z, h w = h z → lowPart w = lowPart z) ∧
    ∀ w, ∃ t : ℤ, pattern p q s s w = lowPart w + 3^k * (p*g w + 3*t)

/-- Positions outside the window can be revealed, as can the coarse
observation. The remaining digit is read up to a unit and a translation. -/
theorem window_bound (hp : ¬3 ∣ p) (s : Fin m → ℕ) (hs : Function.Injective s)
    (bound : ∀ i, s i < k+1) {h g : Pattern m}
    (ok : test h g = true) (enc : Encodes p q k s h g) :
    9718/10000 < D p q := by
  let i : Fin m ↪ Fin (k+1) := ⟨fun j => ⟨s j, bound j⟩,fun _ _ e => hs (congrArg Fin.val e)⟩
  let e := scan i i
  obtain ⟨lowPart,coarse_eq,rule⟩ := enc
  have change {w z : Word Digit (k+1)}
      (outside : (e w).1 = (e z).1) (same : h (e w).2 = h (e z).2) :
      ∃ t : ℤ, label p q w - label p q z = 3^k * (p * (g (e w).2 - g (e z).2) + 3*t) := by
    have col := scan_sub (k:=0) (a:=0) (b:=0) s s i i
      (fun _ => rfl) (fun _ => rfl) p q w z outside
    obtain ⟨a,f⟩ := rule (e w).2
    obtain ⟨b,u⟩ := rule (e z).2
    simp only [pow_zero,one_mul] at col
    refine ⟨a-b,?_⟩
    rw [col, f, u, coarse_eq _ _ same]
    ring
  have gain : info (nextKey h g) - info h ≤
      bitsAt p q (k+1) (k+1) - bitsAt p q (k+1) k := by
    refine local_gain e h (nextKey h g) (residue p q k) (residue p q (k+1))
      (fun _ _ => residue_step) ?_ ?_
    · intro w z outside same
      obtain ⟨t,eq⟩ := change outside same
      exact Int.ModEq.symm (Int.modEq_iff_dvd.mpr ⟨_,eq⟩)
    intro w z outside same last
    obtain ⟨t,eq⟩ := change outside same
    have div : (3:ℤ)^(k+1) ∣ label p q w - label p q z := (Int.ModEq.symm last).dvd
    rw [pow_succ,eq] at div
    have div' := (mul_dvd_mul_iff_left (by positivity : (3:ℤ)^k ≠ 0)).mp div
    have prime : Prime (3:ℤ) := by norm_num
    have step := (prime.dvd_or_dvd ((dvd_add_left (dvd_mul_right (3:ℤ) t)).mp div')).resolve_left hp
    have geq : g (e z).2 ≡ g (e w).2 [ZMOD 3] := Int.modEq_iff_dvd.mpr step
    rw [nextKey,nextKey,same,show g (e w).2 % 3 = g (e z).2 % 3 from geq.symm]
  have nz : p ≠ 0 ∨ q ≠ 0 := Or.inl (by intro e;exact hp (e.symm ▸ dvd_zero _))
  refine lt_of_lt_of_le ?_ (step_bracket nz k).2.1
  rw [lt_div_iff₀ exponent_pos,stepCost,← low_cost p q k 1]
  exact (certified ok).trans_le gain

theorem as_sum (p q : ℤ) (s : Fin m → ℕ) (w : Word Digit m) :
    pattern p q s s w = ∑ i, (3:ℤ)^(s i) * (p*x w i + q*y w i) := by
  rw [pattern,column,column,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change p * (3^s i * x w i) + q * (3^s i * y w i) = _
  ring

theorem x_bounds (w : Word Digit m) (i : Fin m) : 0 ≤ x w i ∧ x w i ≤ 1 := by
  have t := (w i 0).isLt
  unfold x
  omega

theorem y_bounds (w : Word Digit m) (i : Fin m) : 0 ≤ y w i ∧ y w i ≤ 1 := by
  have t := (w i 1).isLt
  unfold y
  omega

theorem c_bounds (w : Word Digit m) (i : Fin m) : 0 ≤ c w i ∧ c w i ≤ 2 := by
  unfold c
  have := x_bounds w i
  have := y_bounds w i
  omega

/-! ## The three coefficient identities -/

set_option maxHeartbeats 2000000 in
theorem adjacent (hp : ¬3 ∣ p) (s t : ℤ) (hs : s = 1 ∨ s = -1)
    (hq : q = -2*p + 9*(s*p + 3*t)) : 9718/10000 < D p q := by
  have ok : test low3 (high3 s) = true := by
    rcases hs with rfl|rfl
    · exact checks.1
    exact checks.2.1
  refine window_bound (k:=2) hp ![0,1,2] (by decide) (by decide) ok
    ⟨fun w => p * low3 w, fun _ _ e => congrArg (p * ·) e, ?_⟩
  intro w
  refine ⟨-p*y w 2 + t*y w 0 + (s*p + 3*t)*(y w 1 + 3*y w 2),?_⟩
  rw [as_sum, hq]
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ, low3, high3, c]
  have split := Int.emod_add_mul_ediv (base3 w) 9
  unfold base3 at split ⊢
  linear_combination (norm := ring!) -p * split

set_option maxHeartbeats 2000000 in
theorem apart (hp : ¬3 ∣ p) (s t : ℤ) (hs : s = 1 ∨ s = -1)
    {d e : ℕ} (hd : 0 < d) (he : 0 < e) (ne : d ≠ e)
    (hq : q = (1-3^d)*p + 3^d * 3^e * (s*p + 3*t)) :
    9718/10000 < D p q := by
  have ok : test low4 (high4 s) = true := by
    rcases hs with rfl|rfl
    · exact checks.2.2.1
    exact checks.2.2.2.1
  let seen := fun w : Word Digit 4 =>
    p*c w 0 + 3^d * (p*(x w 1-y w 0)+q*y w 1) + 3^e*p*c w 2
  refine window_bound (k:=d+e) hp ![0,d,e,d+e] ?_ ?_ ok ⟨seen,?_,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp <;> omega
  · intro i
    fin_cases i <;> simp
  · intro w z eq
    have same : c w 0 = c z 0 ∧ x w 1-y w 0 = x z 1-y z 0 ∧
        y w 1 = y z 1 ∧ c w 2 = c z 2 := by
      unfold low4 at eq
      have := c_bounds w 0
      have := c_bounds z 0
      have := x_bounds w 1
      have := x_bounds z 1
      have := y_bounds w 0
      have := y_bounds z 0
      have := y_bounds w 1
      have := y_bounds z 1
      omega
    unfold seen
    rw [same.1,same.2.1,same.2.2.1,same.2.2.2]
  intro w
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  refine ⟨t*y w 0 + 3^j*(s*p+3*t)*y w 2 +
    3^i*(-p+3^(j+1)*(s*p+3*t))*y w 3,?_⟩
  dsimp only [seen]
  rw [as_sum, hq]
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ, high4, c, Nat.succ_eq_add_one, pow_add]
  ring!

set_option maxHeartbeats 2000000 in
theorem stacked (hp : ¬3 ∣ p) (s t : ℤ) (hs : s = 1 ∨ s = -1 ∨ s = 0)
    {d : ℕ} (hd : 2 ≤ d)
    (hq : q = (1-3^d)*p + 3^d * 3^d * (s*p + 3*t)) :
    9718/10000 < D p q := by
  have ok : test low5 (high5 s) = true := by
    rcases hs with rfl|rfl|rfl
    · exact checks.2.2.2.2.1
    · exact checks.2.2.2.2.2.1
    exact checks.2.2.2.2.2.2
  let seen := fun w : Word Digit 5 =>
    p*c w 0 + 3^d*p*(c w 1-y w 0) + 3^(d-1)*p*c w 3 +
      3^((d-1)+d)*p*(carry5 w % 3)
  refine window_bound (k:=d+d) hp ![0,d,d+d,d-1,(d-1)+d] ?_ ?_ ok ⟨seen,?_,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp <;> omega
  · intro i
    fin_cases i <;> simp
    omega
  · intro w z eq
    have same : c w 0 = c z 0 ∧ c w 1-y w 0 = c z 1-y z 0 ∧
        c w 3 = c z 3 ∧ carry5 w % 3 = carry5 z % 3 := by
      unfold low5 at eq
      have := c_bounds w 0
      have := c_bounds z 0
      have := c_bounds w 1
      have := c_bounds z 1
      have := y_bounds w 0
      have := y_bounds z 0
      have := c_bounds w 3
      have := c_bounds z 3
      omega
    unfold seen
    rw [same.1,same.2.1,same.2.2.1,same.2.2.2]
  intro w
  obtain ⟨a,ha⟩ : ∃ a, d = a+2 := ⟨d-2,by omega⟩
  subst d
  let r := s*p + 3*t
  let z := -p + 3^(a+2)*r
  refine ⟨t*y w 0 + 3^(a+1)*r*y w 1 + 3^(a+1)*z*y w 2 +
    3^a*r*y w 3 + 3^a*z*y w 4,?_⟩
  dsimp only [seen,z,r]
  rw [as_sum, hq]
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ, high5, c, show a + 2 - 1 = a + 1 by omega, pow_add]
  have split := Int.emod_add_mul_ediv (carry5 w) 3
  unfold carry5 c at split
  simp only [carry5,c]
  linear_combination (norm := ring!) -(3^(a+1)*3^(a+2)*p) * split

end Windows

section Levels

/-! ## All pairs of ternary units -/

variable {p q : ℤ}

theorem symmetry (hp : p ≠ 0) (q : ℤ) : D p q = D q p := by
  apply tendsto_nhds_unique (block_limit (q:=q) (Or.inl hp))
  exact (block_limit (p:=q) (Or.inr hp)).congr fun i => by rw [exchange]

theorem reflect (hp : p ≠ 0) (q : ℤ) : D p (-q) = D p q := by
  apply tendsto_nhds_unique (block_limit (q:=-q) (Or.inl hp))
  exact (block_limit (q:=q) (Or.inl hp)).congr fun i => by rw [reverse_sign]

theorem signed_unit {u : ℤ} (hp : ¬3 ∣ p) (hu : ¬3 ∣ u) :
    ∃ s t : ℤ, (s = 1 ∨ s = -1) ∧ u = s*p + 3*t := by
  rcases units_mod_three hp hu with a|a
  · obtain ⟨t,h⟩ := a.symm.dvd
    exact ⟨1,t,Or.inl rfl,by omega⟩
  obtain ⟨t,h⟩ := a.symm.dvd
  exact ⟨-1,t,Or.inr rfl,by omega⟩

theorem oriented (hp : ¬3 ∣ p) (away : q ≠ -2*p) {d : ℕ} (hd : 0 < d)
    {r : ℤ} (div : 3 ∣ r) (eq : q = (1-3^d)*p + 3^d*r) :
    9718/10000 < D p q := by
  by_cases zero : r = 0
  · have large : 2 ≤ d := by
      by_contra! short
      have := show d = 1 by omega
      rw [this,pow_one,zero] at eq
      omega
    apply stacked hp 0 0 (Or.inr (Or.inr rfl)) large
    simpa [zero] using eq
  obtain ⟨e,u,hu,exp⟩ := extract_three zero
  have he : 0 < e := by
    by_contra! small
    rw [Nat.eq_zero_of_le_zero small,pow_zero,one_mul] at exp
    exact hu (exp ▸ div)
  obtain ⟨s,t,sign,rfl⟩ := signed_unit hp hu
  rw [exp, ← mul_assoc] at eq
  by_cases same : d = e
  · subst e
    by_cases short : d = 1
    · subst d
      apply adjacent hp s t sign
      rw [eq]
      ring
    exact stacked hp s t (sign.imp_right Or.inl) (by omega) eq
  exact apart hp s t sign hd he same eq

theorem unit_bound (hp : ¬3 ∣ p) (hq : ¬3 ∣ q) (cong : q ≡ p [ZMOD 3])
    (diff : q ≠ p) (a : q ≠ -2*p) (b : p ≠ -2*q) : 9718/10000 < D p q := by
  obtain ⟨d,t,ht,gap,hd⟩ := gap_exists cong diff
  rcases units_mod_three hp ht with s|s
  · rw [symmetry (p:=p) (fun h => hp (h.symm ▸ dvd_zero _))]
    have multiple : 3 ∣ q-t := (s.trans cong.symm).dvd
    apply oriented hq b hd multiple
    linear_combination -gap
  have multiple : 3 ∣ p+t := by
    have := s.symm.dvd
    omega
  apply oriented hp a hd multiple
  linear_combination gap

/-- A family of lines, allowing arbitrary independent row shifts and signs. -/
def family (V : AxisLine) (r s : ℤ) : Prop :=
  ∃ a b : ℕ, V = kernel (3^a*r) (3^b*s) ∨ V = kernel (3^a*r) (-(3^b*s))

def doubled (V : AxisLine) : Prop := family V 1 2 ∨ family V 2 1

theorem family_mem {r s z : ℤ} (a b : ℕ) (hz : z ≠ 0) (left : p = z*r)
    (right : q = z*s ∨ q = -(z*s)) :
    family (kernel (3^a*p) (3^b*q)) r s := by
  refine ⟨a,b,?_⟩
  rcases right with rfl|rfl
  · left
    rw [left,mul_left_comm (3^a) z,mul_left_comm (3^b) z,kernel_scale hz]
  right
  rw [left,mul_left_comm (3^a) z,mul_neg,mul_left_comm (3^b) z,← mul_neg,kernel_scale hz]

theorem family_dimension {V : AxisLine} {r s : ℤ} (hr : r ≠ 0) (mem : family V r s) :
    projected third bias source V = D r s := by
  obtain ⟨a,b,f|f⟩ := mem
  · rw [f]
    exact shifts a b (Or.inl hr)
  rw [f]
  have ne : (3:ℤ)^a*r ≠ 0 := by simp [hr]
  exact (reflect ne _).trans (shifts a b (Or.inl hr))

theorem doubled_dimension {V : AxisLine} (mem : doubled V) :
    projected third bias source V = D 1 2 := by
  rcases mem with h|h
  · exact family_dimension (by decide) h
  exact (family_dimension (by decide) h).trans (symmetry (by decide) _)

theorem separated (V : AxisLine) (rank : finrank ℝ V = 1)
    (axis : ¬ coordinate V) (power : ¬ powerLine V) (two : ¬ doubled V) :
    9718/10000 < projected third bias source V := by
  by_cases rational : integerLine V
  case neg =>
    rw [((strict_test V rank).2.1.mpr rational)]
    norm_num
  obtain ⟨P,Q,nz,rfl⟩ := rational
  have pne : P ≠ 0 := by
    rintro rfl
    have qne := nz.resolve_left (by simp)
    apply axis
    right
    simpa using kernel_scale qne 0 1
  have qne : Q ≠ 0 := by
    rintro rfl
    apply axis
    left
    simpa using kernel_scale pne 1 0
  obtain ⟨a,p,hp,rfl⟩ := extract_three pne
  obtain ⟨b,q,hq,rfl⟩ := extract_three qne
  have np : p ≠ 0 := fun h => hp (h.symm ▸ dvd_zero _)
  obtain ⟨v,hv,cong,eq⟩ : ∃ v : ℤ, ¬3 ∣ v ∧ v ≡ p [ZMOD 3] ∧ (q = v ∨ q = -v) := by
    rcases units_mod_three hq hp with r|r
    · exact ⟨q,hq,r.symm,Or.inl rfl⟩
    exact ⟨-q,by simpa using hq,r.symm,Or.inr (neg_neg q).symm⟩
  have nv : v ≠ 0 := fun h => hv (h.symm ▸ dvd_zero _)
  have diff : v ≠ p := by
    intro h
    have mem := family_mem (p:=p) (q:=q) (r:=1) (s:=1) a b np (by ring) (by omega)
    apply power
    simpa [family,powerLine] using mem
  have notLeft : v ≠ -2*p := by
    intro h
    exact two (Or.inl (family_mem a b np (by ring) (by omega)))
  have notRight : p ≠ -2*v := by
    intro h
    exact two (Or.inr (family_mem a b (neg_ne_zero.mpr nv) (by omega) (by omega)))
  have gain := unit_bound hp hv cong diff notLeft notRight
  refine gain.trans_eq ?_
  change D p v = D (3^a*p) (3^b*q)
  rw [shifts a b (Or.inl np)]
  rcases eq with rfl|rfl
  · rfl
  exact (reflect np v).symm

/-! ## Equality and isolation for arbitrary real coefficients -/

theorem order_of_values :
    3/2/exponent < D 1 2 ∧ D 1 2 < 9718/10000 := by
  have h := Real.log_lt_log (by positivity : (0:ℝ) < 2^11) (show (2:ℝ)^11 < 3^7 by norm_num)
  rw [Real.log_pow,Real.log_pow] at h
  norm_num at h
  have lo : 11/7 < exponent := by
    rw [exponent,lt_div_iff₀ log_two_pos]
    linarith only [h]
  obtain ⟨a,b⟩ := FourDigits.dimension_interval
  refine ⟨lt_of_lt_of_le ?_ a,lt_of_le_of_lt b (by norm_num)⟩
  rw [div_lt_iff₀ exponent_pos]
  linarith only [lo]

theorem third_value (V : AxisLine) (rank : finrank ℝ V = 1) :
    let val := projected third bias source V
    (val = D 1 2 ↔ doubled V) ∧
    (¬coordinate V → ¬powerLine V → D 1 2 ≤ val) ∧
    (¬coordinate V → ¬powerLine V → ¬doubled V → 9718/10000 < val) := by
  have low := separated V rank
  have mid := order_of_values
  refine ⟨⟨?_,doubled_dimension⟩,?_,low⟩
  · intro eq
    have na : ¬coordinate V := fun ax =>
      (separation.1.trans mid.1).ne ((coordinate_dimension ax rank).symm.trans eq)
    have np : ¬powerLine V := fun pow =>
      mid.1.ne ((power_dimension pow rank).symm.trans eq)
    by_contra h
    exact (mid.2.trans (low na np h)).ne eq.symm
  intro na np
  by_cases h : doubled V
  · exact (doubled_dimension h).ge
  exact (mid.2.trans (low na np h)).le

theorem ratio {P Q : ℝ} (nz : P ≠ 0 ∨ Q ≠ 0) {r s : ℤ} (hr : 0 < r) (hs : 0 < s) :
    family (Scalar.readout P Q).ker r s ↔ P ≠ 0 ∧ ∃ z : ℤ, |Q/P| = ((s:ℝ)/r) * 3^z := by
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  have eq (a b : ℕ) :
      ((Scalar.readout P Q).ker = kernel (3^a*r) (3^b*s) ∨
        (Scalar.readout P Q).ker = kernel (3^a*r) (-(3^b*s))) ↔
        P ≠ 0 ∧ |Q/P| = ((s:ℝ)/r) * (3^b/3^a) := by
    have ne : (3:ℤ)^a*r ≠ 0 := by positivity
    rw [Scalar.same_normal nz (Or.inl ne),Scalar.same_normal nz (Or.inl ne)]
    push_cast
    by_cases hp : P = 0
    · have hq := nz.resolve_left (not_not.mpr hp)
      simp [hp,hq,hr.ne']
    rw [and_iff_right hp, show ((s:ℝ)/r) * (3^b/3^a) = (3^b*s)/(3^a*r) by
      rw [div_mul_div_comm,mul_comm (s:ℝ),mul_comm (r:ℝ)]]
    rw [abs_eq (by positivity),← neg_div,div_eq_div_iff hp (by positivity),
      div_eq_div_iff hp (by positivity),mul_comm P,mul_comm P]
    exact or_congr eq_comm eq_comm
  constructor
  · rintro ⟨a,b,h⟩
    obtain ⟨hp,u⟩ := (eq a b).mp h
    exact ⟨hp,(b:ℤ)-a,by rw [u,zpow_sub₀ (by norm_num : (3:ℝ) ≠ 0),zpow_natCast,zpow_natCast]⟩
  rintro ⟨hp,z,h⟩
  rcases le_total 0 z with pos|neg
  · refine ⟨0,z.toNat,(eq _ _).mpr ⟨hp,?_⟩⟩
    rw [pow_zero,div_one,← zpow_natCast,Int.toNat_of_nonneg pos,h]
  obtain ⟨a,rfl⟩ := Int.exists_eq_neg_ofNat neg
  exact ⟨a,0,(eq _ _).mpr ⟨hp,by rw [h,zpow_neg,zpow_natCast,pow_zero,one_div]⟩⟩

theorem doubled_iff {P Q : ℝ} (nz : P ≠ 0 ∨ Q ≠ 0) :
    doubled (Scalar.readout P Q).ker ↔
      P ≠ 0 ∧ ∃ z : ℤ, |Q/P| = 2*3^z ∨ |Q/P| = 3^z/2 := by
  rw [doubled,ratio nz (by decide) (by decide),ratio nz (by decide) (by decide)]
  simp only [Int.cast_ofNat,Int.cast_one,div_one,← and_or_left,← exists_or]
  simp [div_eq_mul_inv,mul_comm]

/-- The third smallest dimension of the real series is an isolated value.
Both shifted signs and both row orders occur. -/
theorem scalar_third {P Q : ℝ} (nz : P ≠ 0 ∨ Q ≠ 0) :
    let val := Scalar.dimension P Q
    let aligned := P ≠ 0 ∧ ∃ z : ℤ, |Q/P| = 3^z
    let twice := P ≠ 0 ∧ ∃ z : ℤ, |Q/P| = 2*3^z ∨ |Q/P| = 3^z/2
    (val = Scalar.dimension 1 2 ↔ twice) ∧
      (P*Q ≠ 0 → ¬aligned → Scalar.dimension 1 2 ≤ val) ∧
      (P*Q ≠ 0 → ¬aligned → ¬twice → 9718/10000 < val) := by
  have e : Scalar.dimension 1 2 = D 1 2 := by
    simpa [D] using Scalar.integer_dimension (by decide : (1:ℤ) ≠ 0 ∨ (2:ℤ) ≠ 0)
  have t := third_value _ (Scalar.line_rank nz)
  dsimp only at t ⊢
  rw [Scalar.dimension_eq nz,e]
  rw [doubled_iff nz,Scalar.axes nz,Scalar.powers nz] at t
  exact t

end Levels


end Isolation.ThirdValue
end CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed
end
