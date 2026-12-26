import TernaryProjections.Delayed

/-!
# Isolating the smallest non-coordinate dimension

We use the four uniform maps of Delayed.lean throughout. The proof counts
an extra bit of information at a delayed ternary position. It works for
both signs of the coefficients. See height_test and isolated_minimum.
-/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module Cells Orbit CompactTurn Cone Dyadic Line

namespace Isolation

/-! ## Uniform entropy and conditioning on the complementary digits -/

section Uniform
variable {A B R S : Type} [Fintype A] [Fintype B]

def atom (f : A → R) (a : A) : ℝ :=
  ∑ b, if f b = f a then (Fintype.card A : ℝ)⁻¹ else 0

def info (f : A → R) : ℝ :=
  ∑ a, (Fintype.card A : ℝ)⁻¹ * CutOverlaps.bits (atom f a)

theorem atom_pos (f : A → R) (a : A) : 0 < atom f a := by
  haveI : Nonempty A := ⟨a⟩
  exact Finset.sum_pos' (fun _ _ => by split <;> positivity)
    ⟨a,Finset.mem_univ _,by simp; positivity⟩

theorem transport (e : A ≃ B) (f : A → R) (g : B → S)
    (h : ∀ x y, f x = f y ↔ g (e x) = g (e y)) : info f = info g := by
  unfold info atom
  rw [Fintype.card_congr e]
  refine Fintype.sum_equiv e _ _ fun x => congrArg (_ * ·) (congrArg CutOverlaps.bits ?_)
  exact Fintype.sum_equiv e _ _ fun y => if_congr (h y x) rfl rfl

def kept (B : Type) (f : A → R) (x : B × A) := (x.1, f x.2)

theorem kept_atom (f : A → R) (b : B) (a : A) :
    atom (kept B f) (b,a) = (Fintype.card B : ℝ)⁻¹ * atom f a := by
  unfold atom
  rw [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,mul_inv,Finset.mul_sum,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases eq : f c = f a <;> simp [kept,eq,mul_comm]

theorem kept_info [Nonempty A] [Nonempty B] (f : A → R) :
    info (kept B f) = CutOverlaps.bits (Fintype.card B : ℝ)⁻¹ + info f := by
  have b : (Fintype.card B : ℝ) ≠ 0 := by positivity
  have a : (Fintype.card A : ℝ) ≠ 0 := by positivity
  have step (x : B) (y : A) :
      CutOverlaps.bits (atom (kept B f) (x,y)) =
        CutOverlaps.bits (Fintype.card B : ℝ)⁻¹ + CutOverlaps.bits (atom f y) := by
    rw [kept_atom,CutOverlaps.bits,CutOverlaps.bits,CutOverlaps.bits,
      Real.log_mul (inv_ne_zero b) (atom_pos f y).ne',neg_add,add_div]
  unfold info
  rw [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul]
  simp only [step,mul_add,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,←Finset.mul_sum]
  field_simp

variable {n : ℕ}

def observation (f : Word Digit n → R) : Cells (Path Digit) :=
  byLabel (fun x => f (block 0 n x)) (fun b => prefix_measurable (fun w => f w = b))
    ((finite_range f).subset (by rintro _ ⟨x,rfl⟩;exact mem_range_self _))

theorem word_weight (n : ℕ) :
    (Fintype.card (Word Digit n):ℝ)⁻¹ = (1/4:ℝ)^n := by
  simp [Word,Digit,Bit,inv_pow,one_div]

theorem reading_atom (f : Word Digit n → R) (x : Path Digit) :
    source.law.real ((observation f).atPoint x) = atom f (block 0 n x) := by
  let t := Finset.univ.filter (fun w => f w = f (block 0 n x))
  have e : (observation f).atPoint x = {y | block 0 n y ∈ t} := by
    ext y
    change f (block 0 n y) = f (block 0 n x) ↔ block 0 n y ∈ t
    simp [t]
  have prob (w : Word Digit n) : wordProb source w = (1/4:ℝ)^n :=
    (Iid.probability coin w).trans (word_mass w)
  rw [e,← mass_words source]
  unfold t atom
  simp only [Finset.sum_filter,word_weight,prob]

theorem reading_info (f : Word Digit n → R) :
    entropyOf source (observation f) = info f := by
  have h : Cells.score source.law univ (observation f) (trivialCells Digit) =
      fun x => CutOverlaps.bits (atom f (block 0 n x)) := by
    funext x
    rw [one_score,reading_atom]
  rw [entropyOf,Cells.entropy,h,Measure.restrict_univ]
  change (∫ x, (fun w => CutOverlaps.bits (atom f w)) (block 0 n x) ∂Line.independent coin) = _
  rw [Iid.average coin n (fun w => CutOverlaps.bits (atom f w))]
  simp only [word_mass,info,word_weight]

theorem recover {f : Word Digit n → R} {g : Word Digit n → S}
    (h : ∀ x y, f x = f y → g x = g y) : info g ≤ info f := by
  rw [← reading_info,← reading_info]
  exact entropy_refinement source (fun x y => h (block 0 n y) (block 0 n x))

/-- The gain of a refinement is bounded below by its gain after fixing
all unused coordinates and giving away the coarse local observation. -/
theorem local_gain {T U : Type} [Nonempty A] [Nonempty B]
    (e : Word Digit n ≃ B × A) (coarse : A → R) (fine : A → S)
    (old : Word Digit n → T) (next : Word Digit n → U)
    (step : ∀ x y, next x = next y → old x = old y)
    (preserve : ∀ x y, (e x).1 = (e y).1 → coarse (e x).2 = coarse (e y).2 →
      old x = old y)
    (read : ∀ x y, (e x).1 = (e y).1 → coarse (e x).2 = coarse (e y).2 →
      next x = next y → fine (e x).2 = fine (e y).2) :
    info fine - info coarse ≤ info next - info old := by
  let low := kept B coarse ∘ e
  let high := kept B fine ∘ e
  have gain : entropyOf source (observation high) + entropyOf source (observation old) ≤
      entropyOf source (observation next) + entropyOf source (observation low) := by
    apply submodular_entropy
    · intro x y h
      have t := Prod.mk.inj (show kept B coarse (e (block 0 n y)) =
          kept B coarse (e (block 0 n x)) from h.2)
      exact Prod.ext t.1 (read _ _ t.1 t.2 h.1)
    · intro x y h
      exact step (block 0 n y) (block 0 n x) h
    intro x y h
    have t := Prod.mk.inj (show kept B coarse (e (block 0 n y)) =
        kept B coarse (e (block 0 n x)) from h)
    exact preserve _ _ t.1 t.2
  simp only [reading_info] at gain
  rw [transport e high (kept B fine) (by intros; rfl),
    transport e low (kept B coarse) (by intros; rfl),kept_info,kept_info] at gain
  linarith only [gain]

end Uniform

/-! ## Two neighbouring observations, possibly separated by many places -/

abbrev Window := Digit × Digit

def coarse (w : Window) := merge w.2

def combined (side : Bit) (w : Window) :=
  (coarse w, (merge w.1 + (w.2 side).val) % 3)

def gain : ℝ := (17 - 3 * exponent) / 8

theorem gain_bounds : 3/2 < gain ∧ gain < exponent := by
  have h := window
  unfold threshold at h
  unfold gain
  constructor <;> linarith

theorem coarse_info : info coarse = 3/2 := by
  have c : ∀ x : Window, atom coarse x = charge merge x.2 := by
    intro x
    unfold atom coarse charge
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_prod]
    have size : Fintype.card Digit = 4 := by simp [Digit,Bit]
    rw [size,Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by split <;> norm_num
  unfold info
  rw [Fintype.sum_prod_type]
  simp only [c, Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_prod]
  have size : Fintype.card Digit = 4 := by simp [Digit,Bit]
  rw [size,Finset.mul_sum,←merge_cost]
  exact Finset.sum_congr rfl fun _ _ => by norm_num; ring

private theorem bits16 : CutOverlaps.bits (1/16) = 4 := by
  rw [CutOverlaps.bits,one_div,Real.log_inv,neg_neg,
    show (16:ℝ) = 2^4 by norm_num,Real.log_pow,mul_div_cancel_right₀ _ log_two_pos.ne']
  norm_num

private theorem bits8 : CutOverlaps.bits (1/8) = 3 := by
  rw [CutOverlaps.bits,one_div,Real.log_inv,neg_neg,
    show (8:ℝ) = 2^3 by norm_num,Real.log_pow,mul_div_cancel_right₀ _ log_two_pos.ne']
  norm_num

private theorem bits316 : CutOverlaps.bits (3/16) = 4 - exponent := by
  rw [CutOverlaps.bits,Real.log_div (by norm_num) (by norm_num),
    show (16:ℝ) = 2^4 by norm_num,Real.log_pow,neg_sub,sub_div,
    mul_div_cancel_right₀ _ log_two_pos.ne']
  norm_num [exponent]

theorem small_table (j : Bit) :
    info (combined j) - info coarse = gain := by
  have size : Fintype.card Digit = 4 := by simp [Digit,Bit]
  rw [coarse_info,info,Fintype.sum_prod_type,Fintype.card_prod,size]
  fin_cases j <;>
    simp only [four,atom,Fintype.sum_prod_type,Fintype.card_prod,size] <;>
    norm_num [combined,coarse,merge,Bit,bits16,bits8,bits316,gain] <;> ring

/-! ## Selecting two bit pairs at prescribed positions -/

section Columns

variable {n : ℕ}

def digitEquiv : Digit ≃ Bit × Bit where
  toFun w := (w 0,w 1)
  invFun v := ![v.1,v.2]
  left_inv := by intro w;funext i;fin_cases i <;> rfl
  right_inv := by intro v;rfl

abbrev Row (n : ℕ) := Fin n → Bit

def rows (n : ℕ) : Word Digit n ≃ Row n × Row n :=
  (Equiv.arrowCongr (Equiv.refl (Fin n)) digitEquiv).trans
    (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Bit) (fun _ => Bit))

def val3 (u : Row n) : ℤ := ∑ i, (3:ℤ)^i.val * (u i).val

def label (p q : ℤ) (w : Word Digit n) : ℤ :=
  p * val3 (rows n w).1 + q * val3 (rows n w).2

abbrev Rest (i j : Fin n) (h : j ≠ i) := {r : {r : Fin n // r ≠ i} // r ≠ ⟨j,h⟩} → Bit

def separate (i j : Fin n) (h : j ≠ i) : Row n ≃ Rest i j h × (Bit × Bit) :=
  let first := Equiv.piSplitAt i (fun _ => Bit)
  let second := Equiv.piSplitAt (⟨j,h⟩ : {r // r ≠ i}) (fun _ => Bit)
  (first.trans (Equiv.prodCongr (Equiv.refl _) second)).trans
    ((Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodComm _ _))

theorem remainder_eq {i j : Fin n} {h : j ≠ i} {x y : Row n}
    (e : (separate i j h x).1 = (separate i j h y).1)
    (r : Fin n) (ri : r ≠ i) (rj : r ≠ j) :
    x r = y r :=
  congrFun e ⟨⟨r,ri⟩,fun eq => rj (congrArg Subtype.val eq)⟩

def bitDiff (a b : Bit) : ℤ := (a.val:ℤ) - b.val

theorem read_two {i j : Fin n} {h : j ≠ i} {x y : Row n}
    (e : (separate i j h x).1 = (separate i j h y).1) :
    val3 x - val3 y = 3^i.val * bitDiff (x i) (y i) + 3^j.val * bitDiff (x j) (y j) := by
  unfold val3 bitDiff
  rw [← Finset.sum_sub_distrib]
  have point (r : Fin n) :
      (3:ℤ)^r.val * (x r).val - 3^r.val * (y r).val =
        (if r = i then 3^i.val * ((x i).val - ((y i).val:ℤ)) else 0) +
        (if r = j then 3^j.val * ((x j).val - ((y j).val:ℤ)) else 0) := by
    by_cases hi : r = i
    · subst r
      simp [h.symm,mul_sub]
    by_cases hj : r = j
    · subst r
      simp [h,mul_sub]
    simp [hi,hj,remainder_eq e r hi hj]
  simp only [point,Finset.sum_add_distrib]
  simp

def extract (i j u v : Fin n) (h : j ≠ i) (g : v ≠ u) :
    Word Digit n ≃ (Rest i j h × Rest u v g) × Window :=
  let l := Equiv.prodCongr (separate i j h) (separate u v g)
  let r := (Equiv.prodProdProdComm Bit Bit Bit Bit).trans
    (Equiv.prodCongr digitEquiv.symm digitEquiv.symm)
  (rows n).trans (l.trans ((Equiv.prodProdProdComm _ _ _ _).trans
    (Equiv.prodCongr (Equiv.refl _) r)))

def delta (p q : ℤ) (x y : Digit) : ℤ :=
  p * bitDiff (x 0) (y 0) + q * bitDiff (x 1) (y 1)

theorem change_label {i j u v : Fin n} {h : j ≠ i} {g : v ≠ u}
    {a b r d : ℕ} {p q : ℤ}
    (ia : a+i.val = r+d) (ja : a+j.val = r)
    (ub : b+u.val = r+d) (vb : b+v.val = r)
    {x y : Word Digit n}
    (e : (extract i j u v h g x).1 = (extract i j u v h g y).1) :
    let X := (extract i j u v h g x).2
    let Y := (extract i j u v h g y).2
    label (3^a*p) (3^b*q) x - label (3^a*p) (3^b*q) y =
      3^(r+d) * delta p q X.1 Y.1 + 3^r * delta p q X.2 Y.2 := by
  have left : (separate i j h (rows n x).1).1 = (separate i j h (rows n y).1).1 :=
    congrArg (fun z : Rest i j h × Rest u v g => z.1) e
  have right : (separate u v g (rows n x).2).1 = (separate u v g (rows n y).2).1 :=
    congrArg (fun z : Rest i j h × Rest u v g => z.2) e
  change _ = 3^(r+d) * (p * bitDiff ((rows n x).1 i) ((rows n y).1 i) +
      q * bitDiff ((rows n x).2 u) ((rows n y).2 u)) +
    3^r * (p * bitDiff ((rows n x).1 j) ((rows n y).1 j) +
      q * bitDiff ((rows n x).2 v) ((rows n y).2 v))
  have step (A s t : ℕ) (eq : A + s = t) (c z : ℤ) :
      3^A*c*(3^s*z) = 3^t*(c*z) := by rw [←eq,pow_add];ring
  unfold label
  rw [add_sub_add_comm,← mul_sub,← mul_sub,read_two left,read_two right,
    mul_add,mul_add (3^b*q),step _ _ _ ia,step _ _ _ ja,step _ _ _ ub,step _ _ _ vb]
  ring

end Columns

/-! ## The delayed bit in a residue -/

def residue (p q : ℤ) (k : ℕ) {n : ℕ} (w : Word Digit n) : ℤ :=
  label p q w % (3:ℤ)^k

def jump (p q t : ℤ) (x y : Window) : ℤ :=
  delta p q x.1 y.1 + t * bitDiff (x.2 0) (y.2 0)

theorem old_equal {x y : Window} (h : coarse x = coarse y) :
    bitDiff (x.2 1) (y.2 1) = -bitDiff (x.2 0) (y.2 0) := by
  unfold coarse merge at h
  unfold bitDiff
  omega

theorem delayed_change {p q t : ℤ} {d : ℕ} (h : p-q = 3^d*t)
    (r : ℕ) {x y : Window} (same : coarse x = coarse y) :
    3^(r+d) * delta p q x.1 y.1 + 3^r * delta p q x.2 y.2 =
      3^(r+d) * jump p q t x y := by
  have e : delta p q x.2 y.2 = (p-q)*bitDiff (x.2 0) (y.2 0) := by
    rw [delta,old_equal same]
    ring
  rw [e,h,jump,pow_add]
  ring

theorem units_mod_three {p t : ℤ} (hp : ¬3 ∣ p) (ht : ¬3 ∣ t) :
    t ≡ p [ZMOD 3] ∨ t ≡ -p [ZMOD 3] := by
  by_cases h : t % 3 = p % 3
  · exact Or.inl h
  right
  rw [Int.modEq_iff_dvd]
  exact ⟨-(p/3) - (t/3) - 1,by omega⟩

theorem read_jump {p q t : ℤ} (hp : ¬3 ∣ p) (hq : p ≡ q [ZMOD 3]) (ht : ¬3 ∣ t) :
    ∃ j : Bit, ∀ x y : Window, coarse x = coarse y → 3 ∣ jump p q t x y →
      combined j x = combined j y := by
  have use (j : Bit) (x y : Window) (same : coarse x = coarse y)
      (h : 3 ∣ jump p q t x y)
      (last : t * bitDiff (x.2 0) (y.2 0) ≡ p * bitDiff (x.2 j) (y.2 j) [ZMOD 3]) :
      combined j x = combined j y := by
    have e := (Int.ModEq.refl (n:=3) (p * bitDiff (x.1 0) (y.1 0))).add
      (hq.symm.mul (Int.ModEq.refl (bitDiff (x.1 1) (y.1 1))))
    have f : 3 ∣ p*(bitDiff (x.1 0) (y.1 0) + bitDiff (x.1 1) (y.1 1) +
          bitDiff (x.2 j) (y.2 j)) := by
      rw [mul_add,mul_add]
      exact (dvd_sub_left (show 3 ∣ jump p q t x y from h)).mp (e.add last).dvd
    have g := (Int.prime_three.dvd_mul.mp f).resolve_left hp
    apply Prod.ext same
    change (merge x.1 + (x.2 j).val) % 3 = (merge y.1 + (y.2 j).val) % 3
    unfold bitDiff at g
    unfold merge
    omega
  rcases units_mod_three hp ht with a|a
  · exact ⟨0,fun x y s h => use 0 x y s h (a.mul (Int.ModEq.refl _))⟩
  refine ⟨1,fun x y s h => use 1 x y s h ?_⟩
  rw [old_equal s,mul_neg,← neg_mul]
  exact a.mul (Int.ModEq.refl _)

theorem residue_step {p q : ℤ} {n k : ℕ} {x y : Word Digit n}
    (h : residue p q (k+1) x = residue p q (k+1) y) :
    residue p q k x = residue p q k y :=
  Int.ModEq.of_dvd (pow_dvd_pow 3 (Nat.le_succ k)) h

theorem residue_gain {p q t : ℤ} {a b d : ℕ}
    (hp : ¬3 ∣ p) (ht : ¬3 ∣ t) (gap : p-q = 3^d*t) (hd : 0 < d)
    {n r : ℕ} (ha : a ≤ r) (hb : b ≤ r) (hn : r+d < n) :
    gain ≤ info (residue (3^a*p) (3^b*q) (r+d+1) (n:=n)) -
      info (residue (3^a*p) (3^b*q) (r+d) (n:=n)) := by
  let i : Fin n := ⟨r+d-a,by omega⟩
  let j : Fin n := ⟨r-a,by omega⟩
  let u : Fin n := ⟨r+d-b,by omega⟩
  let v : Fin n := ⟨r-b,by omega⟩
  have h : j ≠ i := by simp [j,i];omega
  have g : v ≠ u := by simp [v,u];omega
  let e := extract i j u v h g
  let f := fun w : Word Digit n => label (3^a*p) (3^b*q) w
  have difference {x y : Word Digit n}
      (outside : (e x).1 = (e y).1) (same : coarse (e x).2 = coarse (e y).2) :
      f x - f y = 3^(r+d) * jump p q t (e x).2 (e y).2 := by
    exact (change_label (a:=a) (b:=b) (p:=p) (q:=q) (r:=r) (d:=d)
      (by simp [i]; omega) (by simp [j];omega) (by simp [u];omega)
      (by simp [v];omega) outside).trans (delayed_change gap r same)
  have qmod : p ≡ q [ZMOD 3] := by
    apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd,gap]
    exact dvd_mul_of_dvd_left (dvd_pow_self 3 hd.ne') _
  obtain ⟨side,congruent⟩ := read_jump hp qmod ht
  rw [← small_table side]
  refine local_gain e _ _ _ _ (fun _ _ => residue_step) ?_ ?_
  · intro x y outside same
    exact Int.ModEq.symm (Int.modEq_iff_dvd.mpr ⟨_,difference outside same⟩)
  intro x y outside same latest
  apply congruent (e x).2 (e y).2 same
  have mul : (3:ℤ)^(r+d+1) ∣ f x - f y := (Int.ModEq.symm latest).dvd
  rw [pow_succ,difference outside same] at mul
  exact (mul_dvd_mul_iff_left (by positivity : (3:ℤ)^(r+d) ≠ 0)).mp mul

/-! ## Telescoping the residue gains -/

def blockCost (p q : ℤ) (n : ℕ) := info (label p q (n:=n))
def bitsAt (p q : ℤ) (n k : ℕ) := info (residue p q k (n:=n))

theorem bitsAt_nonneg (p q : ℤ) (n k : ℕ) : 0 ≤ bitsAt p q n k := by
  rw [bitsAt,←reading_info,entropyOf]
  exact entropy_nonneg _ MeasurableSet.univ _ _

theorem bitsAt_le (p q : ℤ) (n k : ℕ) : bitsAt p q n k ≤ blockCost p q n := by
  exact recover fun _ _ e => congrArg (fun z : ℤ => z % 3^k) e

theorem block_lower {p q t : ℤ} (a b : ℕ) {d : ℕ}
    (hp : ¬3 ∣ p) (ht : ¬3 ∣ t) (gap : p-q = 3^d*t) (hd : 0 < d)
    {n : ℕ} (hn : max a b + d ≤ n) :
    gain * (n - (↑(max a b + d):ℝ)) ≤ blockCost (3^a*p) (3^b*q) n := by
  let off := max a b
  have seq (k : ℕ) (nk : off + d + k ≤ n) :
      gain * (k:ℝ) ≤ bitsAt (3^a*p) (3^b*q) n (off+d+k) := by
    induction k with
    | zero =>
      rw [Nat.cast_zero,mul_zero]
      exact bitsAt_nonneg _ _ _ _
    | succ k ih =>
      have t := residue_gain (a:=a) (b:=b) (n:=n) (r:=off+k) hp ht gap hd
        (by unfold off;omega) (by unfold off;omega) (by omega)
      rw [show off + k + d = off + d + k by omega] at t
      change gain ≤ bitsAt _ _ n (off+d+k+1) - bitsAt _ _ n (off+d+k) at t
      rw [Nat.cast_succ,mul_add,mul_one,←Nat.add_assoc]
      linarith only [t,ih (by omega)]
  have lo := seq (n - (off+d)) (by unfold off;omega)
  rw [Nat.cast_sub (show off+d ≤ n from hn)] at lo
  exact lo.trans (bitsAt_le _ _ _ _)

/-! ## Symmetries of signed coefficients -/

theorem exchange (p q : ℤ) (n : ℕ) :
    blockCost p q n = blockCost q p n := by
  let e := (rows n).trans ((Equiv.prodComm _ _).trans (rows n).symm)
  have h (w : Word Digit n) : label q p (e w) = label p q w := by
    simp [label,e,add_comm]
  exact transport e _ _ fun x y => by rw [h,h]

def complement (n : ℕ) : Equiv.Perm (Row n) where
  toFun w i := 1 - w i
  invFun w i := 1 - w i
  left_inv := by intro w;funext i;exact sub_sub_cancel 1 (w i)
  right_inv := by intro w;funext i;exact sub_sub_cancel 1 (w i)

theorem flip_val {n : ℕ} (w : Row n) :
    val3 (complement n w) = (∑ i : Fin n, (3:ℤ)^i.val) - val3 w := by
  unfold val3
  rw [←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : ((complement n w i).val : ℤ) = 1 - (w i).val := by
    change (((1:Bit) - w i).val:ℤ) = _
    generalize w i = v
    fin_cases v <;> norm_num [Bit]
  rw [h,mul_sub,mul_one]

theorem reverse_sign (p q : ℤ) (n : ℕ) :
    blockCost p (-q) n = blockCost p q n := by
  let e := (rows n).trans ((Equiv.prodCongr (Equiv.refl _) (complement n)).trans (rows n).symm)
  have h (w : Word Digit n) : label p q (e w) =
      label p (-q) w + q * (∑ i : Fin n, (3:ℤ)^i.val) := by
    simp [label,e,flip_val]
    ring
  exact transport e _ _ fun x y => by rw [h,h,add_left_inj]

theorem factor_cost {c : ℤ} (hc : c ≠ 0) (p q : ℤ) (n : ℕ) :
    blockCost (c*p) (c*q) n = blockCost p q n := by
  exact transport (Equiv.refl (Word Digit n)) (label (c*p) (c*q)) (label p q)
    fun x y => by simp only [label,Equiv.refl_apply,mul_assoc,←mul_add,mul_right_inj' hc]

theorem extract_three {z : ℤ} (nz : z ≠ 0) :
    ∃ a : ℕ, ∃ p : ℤ, ¬ 3 ∣ p ∧ z = 3^a*p := by
  obtain ⟨a,p,unit,factor⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_pos.mpr nz).ne' 3 (by decide)
  have u : ¬ (3:ℤ) ∣ (p:ℤ) := fun h => unit (Int.ofNat_dvd.mp h)
  have e : (z.natAbs:ℤ) = 3^a*p := by exact_mod_cast factor
  by_cases h : 0 ≤ z
  · exact ⟨a,p,u,(Int.natAbs_of_nonneg h).symm.trans e⟩
  refine ⟨a,-(p:ℤ),by simpa using u,?_⟩
  rw [mul_neg,←e]
  omega

theorem gap_exists {p q : ℤ} (h : p ≡ q [ZMOD 3]) (ne : p ≠ q) :
    ∃ d : ℕ, ∃ t : ℤ, ¬ 3 ∣ t ∧ p-q = 3^d*t ∧ 0 < d := by
  obtain ⟨d,t,ht,gap⟩ := extract_three (sub_ne_zero.mpr ne)
  refine ⟨d,t,ht,gap,Nat.pos_of_ne_zero ?_⟩
  intro bad
  rw [bad,pow_zero,one_mul] at gap
  exact ht (gap ▸ h.symm.dvd)

/-- Both coefficients are nonzero powers of three up to a common
integer factor, with either relative sign. -/
def matched (p q : ℤ) : Prop :=
  ∃ (a b : ℕ) (c : ℤ), c ≠ 0 ∧ p = 3^a*c ∧ (q = 3^b*c ∨ q = -(3^b*c))

theorem unmatched_lower {p q : ℤ} (hp : p ≠ 0) (hq : q ≠ 0) (away : ¬matched p q) :
    ∃ L : ℕ, ∀ n ≥ L, gain * ((n:ℝ) - L) ≤ blockCost p q n := by
  obtain ⟨a,u,hu,rfl⟩ := extract_three hp
  obtain ⟨b,v,hv,rfl⟩ := extract_three hq
  have nz : u ≠ 0 := fun h => hu (h.symm ▸ dvd_zero _)
  rcases units_mod_three hv hu with equal|opposite
  · have ne : u ≠ v := by
      rintro rfl
      exact away ⟨a,b,u,nz,rfl,Or.inl rfl⟩
    obtain ⟨d,t,ht,eq,hd⟩ := gap_exists equal ne
    exact ⟨max a b + d,fun _ hn => block_lower a b hu ht eq hd hn⟩
  have ne : u ≠ -v := by
    intro e
    exact away ⟨a,b,u,nz,rfl,Or.inr (by rw [e,mul_neg,neg_neg])⟩
  obtain ⟨d,t,ht,eq,hd⟩ := gap_exists opposite ne
  refine ⟨max a b+d,fun n hn => ?_⟩
  have lo := block_lower a b hu ht eq hd hn
  rwa [mul_neg,reverse_sign] at lo

/-! ## From signed integer labels to projected maps -/

def normal (p q : ℤ) : E →ₗ[ℝ] ℝ where
  toFun x := (p:ℝ)*x 0 + (q:ℝ)*x 1
  map_add' x y := by simp [mul_add]; ring
  map_smul' t x := by simp; ring

def kernel (p q : ℤ) := (normal p q).ker

def reversed (n : ℕ) : Equiv.Perm (Word Digit n) :=
  Equiv.arrowCongr Fin.revPerm (Equiv.refl Digit)

theorem reverse_value (a : ℕ → ℕ) (n : ℕ) :
    (encode a n:ℤ) = ∑ i : Fin n, (3:ℤ)^i.val * a i.rev.val := by
  induction n with
  | zero => simp [encode]
  | succ n ih =>
    rw [Fin.sum_univ_succ,encode,Nat.cast_add,Nat.cast_mul,ih,Finset.mul_sum]
    simp only [Fin.rev_succ,Fin.val_castSucc,Fin.val_succ,Fin.val_zero,
      Fin.rev_zero,Fin.val_last,pow_zero,one_mul,Nat.cast_ofNat]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_succ']
    ring

def raw (p q : ℤ) (n : ℕ) (x : Path Digit) : ℤ :=
  (p:ℤ) * encode (col x 0) n + q * encode (col x 1) n

theorem label_value (p q : ℤ) (n : ℕ) (x : Path Digit) :
    label p q (reversed n (block 0 n x)) = raw p q n x := by
  have h (i : Fin n) (j : Bit) :
      (reversed n (block 0 n x) i j).val = col x j i.rev.val := by
    change (block 0 n x i.rev j).val = _
    simp [MobiusOverlaps.Cuts.block,col]
  unfold raw
  rw [reverse_value,reverse_value]
  change p * (∑ i : Fin n, 3^i.val * ((reversed n (block 0 n x) i 0).val:ℤ)) +
    q * (∑ i : Fin n, 3^i.val * ((reversed n (block 0 n x) i 1).val:ℤ)) = _
  simp only [h]

theorem scaled_displacement (n : ℕ) (x y : Path Digit) (z : E) (j : Bit) :
    (3:ℝ)^n * diff third bias n x y z j =
      (encode (col x j) n:ℝ) - (encode (col y j) n:ℝ) := by
  change (3:ℝ)^n * (atWord third bias n x z j - atWord third bias n y z j) = _
  rw [mul_sub,expand,expand,add_sub_add_right_eq_sub]

theorem scale_normal (p q : ℤ) (n : ℕ) (x y : Path Digit) (z : E) :
    (3:ℝ)^n * normal p q (diff third bias n x y z) =
      (raw p q n x:ℝ) - (raw p q n y:ℝ) := by
  change (3:ℝ)^n * ((p:ℝ) * diff third bias n x y z 0 +
      (q:ℝ) * diff third bias n x y z 1) = _
  rw [mul_add,mul_left_comm _ (p:ℝ),mul_left_comm _ (q:ℝ),
    scaled_displacement,scaled_displacement]
  unfold raw
  push_cast
  ring

theorem cells_integer (p q : ℤ) (n : ℕ) (x y : Path Digit) :
    y ∈ (shadow third bias n (kernel p q)).atPoint x ↔
      raw p q n y = raw p q n x := by
  rw [shadow_eq]
  change (∀ z, diff third bias n y x z ∈ (normal p q).ker) ↔ _
  constructor
  · intro h
    have e := scale_normal p q n y x 0
    rw [LinearMap.mem_ker.mp (h 0),mul_zero,eq_comm,sub_eq_zero] at e
    exact_mod_cast e
  intro h z
  rw [LinearMap.mem_ker]
  have e := scale_normal p q n y x z
  rw [h,sub_self] at e
  exact (mul_eq_zero.mp e).resolve_left (by positivity)

theorem exact_cost (p q : ℤ) (n : ℕ) :
    bill source third bias n (kernel p q) = blockCost p q n := by
  let f := label p q ∘ reversed n
  have eq : shadow third bias n (kernel p q) = observation f := by
    apply Cells.ext
    intro x
    ext y
    rw [cells_integer]
    change _ ↔ label p q (reversed n (block 0 n y)) = label p q (reversed n (block 0 n x))
    rw [label_value,label_value]
  rw [bill,eq,reading_info]
  exact transport (reversed n) f (label p q) (by intros;rfl)

theorem kernel_scale {c : ℤ} (hc : c ≠ 0) (p q : ℤ) :
    kernel (c*p) (c*q) = kernel p q := by
  ext x
  change ((c*p:ℤ):ℝ)*x 0 + ((c*q:ℤ):ℝ)*x 1 = 0 ↔
    (p:ℝ)*x 0 + (q:ℝ)*x 1 = 0
  rw [Int.cast_mul,Int.cast_mul,mul_assoc,mul_assoc (c:ℝ) (q:ℝ),
    ←mul_add,mul_eq_zero]
  simp [hc]

theorem shift_line (N : ℕ) : kernel 1 (3^N) = baseLine N := by
  have e : normal 1 (3^N) = form (1,0) (3^N,0) := by
    apply LinearMap.ext
    intro x
    change ((1:ℤ):ℝ)*x 0 + ((3^N:ℤ):ℝ)*x 1 =
      coeff (1,0)*x 0 + coeff (3^N,0)*x 1
    simp [coeff]
  exact congrArg LinearMap.ker e

theorem kernel_rank {p q : ℤ} (nonzero : p ≠ 0 ∨ q ≠ 0) : finrank ℝ (kernel p q) = 1 := by
  have ne : normal p q ≠ 0 := by
    intro h
    have eval (a : Digit) : (p:ℝ)*((a 0).val:ℝ) + (q:ℝ)*((a 1).val:ℝ) = 0 := by
      change normal p q (corner a) = 0
      rw [h]
      rfl
    rcases nonzero with l|r
    · exact l (by simpa [Bit] using eval ![1,0])
    exact r (by simpa [Bit] using eval ![0,1])
  have e := Module.Dual.finrank_ker_add_one_of_ne_zero ne
  have num : finrank ℝ E = 2 := by simp [E,Space,Bit]
  unfold kernel
  omega

/-! ## Coordinates and the directions giving the smallest non-axis price -/

def coordinate (V : AxisLine) := V = kernel 1 0 ∨ V = kernel 0 1

def powerLine (V : AxisLine) :=
  ∃ a b : ℕ, V = kernel (3^a) (3^b) ∨ V = kernel (3^a) (-(3^b))

def integerLine (V : AxisLine) :=
  ∃ p q : ℤ, (p ≠ 0 ∨ q ≠ 0) ∧ V = kernel p q

def lag (a b : ℕ) := a-b+(b-a)

theorem powers_cost (a b n : ℕ) :
    blockCost (3^a) (3^b) n =
      3/2 * n + (min n (lag a b):ℕ) / 2 := by
  have direct (u v : ℕ) (h : u ≤ v) :
      blockCost (3^u) (3^v) n = 3/2*n + (min n (v-u):ℕ)/2 := by
    have e : (3:ℤ)^u * 3^(v-u) = 3^v := by rw [←pow_add,Nat.add_sub_of_le h]
    have r := factor_cost (by positivity : (3:ℤ)^u ≠ 0) 1 (3^(v-u)) n
    rwa [mul_one,e,←exact_cost 1,shift_line,all_prices] at r
  rcases le_total a b with h|h
  · simpa [lag,Nat.sub_eq_zero_of_le h] using direct a b h
  rw [exchange]
  simpa [lag,Nat.sub_eq_zero_of_le h] using direct b a h

theorem matched_line {p q : ℤ} (same : matched p q) : powerLine (kernel p q) := by
  obtain ⟨a,b,c,nz,rfl,rfl|rfl⟩ := same
  · exact ⟨a,b,Or.inl (by rw [mul_comm _ c,mul_comm (3^b) c,kernel_scale nz])⟩
  exact ⟨a,b,Or.inr (by rw [mul_comm _ c,mul_comm (3^b) c,←mul_neg,kernel_scale nz])⟩

theorem power_exact {V : AxisLine} (h : powerLine V) :
    ∃ N : ℕ, ∀ n, bill source third bias n V = 3/2 * n + (min n N:ℕ)/2 := by
  obtain ⟨a,b,rfl|rfl⟩ := h
  · exact ⟨lag a b,fun n => by rw [exact_cost,powers_cost]⟩
  exact ⟨lag a b,fun n => by rw [exact_cost,reverse_sign,powers_cost]⟩

theorem one_bit : expense (fun x => (x 0).val) = 1 := by
  have half (a : Digit) : charge (fun x => (x 0).val) a = 1/2 := by
    rw [charge,four]
    have e : (a 0).val = 0 ∨ (a 0).val = 1 := by have b := (a 0).isLt; unfold Bit at *;omega
    rcases e with e|e <;> norm_num [e,Bit]
  simp only [expense,half,bits_half]
  rw [four]
  norm_num

theorem axis_bill (n : ℕ) :
    bill source third bias n (kernel 1 0) = n := by
  have h (x y : Path Digit) :
      y ∈ (shadow third bias n (kernel 1 0)).atPoint x ↔
        ∀ i : Fin n, (block 0 n y i 0).val = (block 0 n x i 0).val := by
    rw [cells_integer]
    have ht (w : Path Digit) (i : ℕ) : col w 0 i < 3 := (bit_lt w 0 i).trans (by decide)
    simp only [raw,one_mul,zero_mul,add_zero,Nat.cast_inj,encode_eq (ht y) (ht x)]
    simp [MobiusOverlaps.Cuts.block,col]
  rw [bill,entropy_after (Equiv.refl _) (fun _ z => (z 0).val) _ h]
  simp [one_bit]

theorem coordinate_exact {V : AxisLine} (h : coordinate V) (n : ℕ) :
    bill source third bias n V = n := by
  rcases h with rfl|rfl
  · exact axis_bill n
  rw [exact_cost,exchange,←exact_cost,axis_bill]

theorem exact_projection {V : AxisLine} (rankV : finrank ℝ V = 1) :
    Ball.Hausdorff ((law third bias source).map (perpendicular V)) (projected third bias source V) ∧
    projected third bias source V = min (objective third bias source V V) 1 := by
  have h := spanning_formula (ρ := fun _ : Digit => (1:ℝ)/3)
    (U := fun _ => (1 : Module.End ℝ E)) (by intros;norm_num)
    (by intros;norm_num) (by intros;rfl) source Dyadic.positive bias spans
  refine ⟨h.1.quotient _ (stable _),(h.2.2 V (stable V)).unique ?_⟩
  have top : objective third bias source V ⊤ = 1 := by
    rw [objective,top_rate,zero_div,add_zero,rankV,finrank_top]
    norm_num [Space,Bit]
  constructor
  · rcases le_total (objective third bias source V V) 1 with a|a
    · exact ⟨V,le_rfl,stable _,(min_eq_left a).symm⟩
    exact ⟨⊤,le_top,inv_top,top.trans (min_eq_right a).symm⟩
  rintro _ ⟨W,le,_,rfl⟩
  rcases above_line rankV le with rfl|rfl
  · exact min_le_left _ _
  exact (min_le_right _ _).trans_eq top.symm

theorem power_dimension {V : AxisLine} (h : powerLine V) (r : finrank ℝ V = 1) :
    projected third bias source V = 3/2 / exponent := by
  obtain ⟨N,eq⟩ := power_exact h
  have price : objective third bias source V V = objective third bias source (baseLine N)
      (baseLine N) := by
    apply tendsto_nhds_unique (trial_limit source third bias V (stable V))
    refine (trial_limit source third bias (baseLine N) (stable (baseLine N))).congr ?_
    intro n
    rw [trial,trial,sub_self,sub_self,eq,all_prices]
  rw [(exact_projection r).2,price,limit_lower,min_eq_left strict_gap.le]

theorem coordinate_dimension {V : AxisLine} (h : coordinate V) (r : finrank ℝ V = 1) :
    projected third bias source V = 1 / exponent := by
  have price : objective third bias source V V = 1 / exponent := by
    apply tendsto_nhds_unique (trial_limit source third bias V (stable V))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [trial,sub_self,zero_add,coordinate_exact h,contraction,div_self (by positivity)]
  rw [(exact_projection r).2,price,min_eq_left]
  exact (div_le_iff₀ exponent_pos).mpr (by linarith only [strict_bounds.1])

/-! ## Reading a line from the first nontrivial overlap -/

def hit (n : ℕ) (V : AxisLine) : Prop :=
  ∃ x y : Path Digit, block 0 n x ≠ block 0 n y ∧
    x ∈ (shadow third bias n V).atPoint y

def samePrefix (N : ℕ) (V W : AxisLine) : Prop :=
  ∀ n ≤ N, shadow third bias n V = shadow third bias n W

def identifies (N : ℕ) (V : AxisLine) : Prop :=
  ∀ W : AxisLine, finrank ℝ W = 1 → samePrefix N V W → W = V

def determines (N : ℕ) (V : AxisLine) : Prop :=
  ∀ W : AxisLine, finrank ℝ W = 1 → samePrefix N V W →
    (∃! X, best source third bias W (projected third bias source W) X) →
    projected third bias source W = projected third bias source V

theorem line_equal {V W : AxisLine} (rv : finrank ℝ V = 1) (rw : finrank ℝ W = 1)
    {z : E} (ne : z ≠ 0) (hv : z ∈ V) (hw : z ∈ W) : V = W := by
  have strict : ⊥ < V ⊓ W := by
    apply bot_lt_iff_ne_bot.mpr
    intro eq
    have both : z ∈ V ⊓ W := ⟨hv,hw⟩
    rw [eq] at both
    exact ne both
  have d := Submodule.finrank_lt_finrank_of_lt strict
  rw [finrank_bot] at d
  have e : V ⊓ W = V := Submodule.eq_of_le_of_finrank_le inf_le_left (by rw [rv];omega)
  exact Submodule.eq_of_le_of_finrank_eq (e.symm.le.trans inf_le_right) (rv.trans rw.symm)

theorem distinct_grid {x y : Path Digit} {n : ℕ} (ne : block 0 n x ≠ block 0 n y) :
    diff third bias n x y 0 ≠ 0 := by
  intro zero
  apply ne
  have e (j : Bit) := scaled_displacement n x y 0 j
  rw [zero] at e
  apply matching
  constructor
  · exact_mod_cast (show (encode (col x 0) n:ℝ) = encode (col y 0) n by simpa [sub_eq_zero] using (e 0).symm)
  exact_mod_cast (show (encode (col x 1) n:ℝ) = encode (col y 1) n by simpa [sub_eq_zero] using (e 1).symm)

def width : ℕ → ℤ
  | 0 => 0
  | n+1 => 3*width n + 1

theorem width_formula (n : ℕ) : 2*width n + 1 = (3:ℤ)^n := by
  induction n with
  | zero => simp [width]
  | succ n ih => rw [pow_succ,width];omega

theorem width_nonneg (n : ℕ) : 0 ≤ width n := by
  have h := width_formula n
  have p : (0:ℤ) < 3^n := by positivity
  omega

def visible (n : ℕ) (V : AxisLine) :=
  ∃ p q : ℤ, (p ≠ 0 ∨ q ≠ 0) ∧ V = kernel p q ∧ |p| ≤ width n ∧ |q| ≤ width n

theorem ternary_extent (x : Path Digit) (j : Bit) (n : ℕ) :
    (encode (col x j) n : ℤ) ≤ width n := by
  induction n with
  | zero => simp [width,encode]
  | succ n ih =>
    rw [width,encode,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    have h := bit_lt x j n
    omega

theorem within_extent (x y : Path Digit) (j : Bit) (n : ℕ) :
    |(encode (col x j) n : ℤ) - encode (col y j) n| ≤ width n := by
  have hx := ternary_extent x j n
  have hy := ternary_extent y j n
  exact abs_le.mpr (by constructor <;> omega)

theorem visible_of_hit {V : AxisLine} (r : finrank ℝ V = 1) {n : ℕ} (h : hit n V) :
    visible n V := by
  obtain ⟨x,y,ne,mem⟩ := h
  let z := diff third bias n x y 0
  let p := (encode (col x 1) n:ℤ) - encode (col y 1) n
  let q := (encode (col y 0) n:ℤ) - encode (col x 0) n
  have u : (p:ℝ) = 3^n * z 1 := by
    rw [show (3:ℝ)^n * z 1 = _ from scaled_displacement n x y 0 1]
    simp [p]
  have v : (q:ℝ) = -(3^n * z 0) := by
    rw [show (3:ℝ)^n * z 0 = _ from scaled_displacement n x y 0 0,neg_sub]
    simp [q]
  have live : z ≠ 0 := distinct_grid ne
  have nz : p ≠ 0 ∨ q ≠ 0 := by
    by_contra! bad
    apply live
    rw [bad.1,Int.cast_zero,eq_comm] at u
    rw [bad.2,Int.cast_zero,eq_comm,neg_eq_zero] at v
    ext i
    fin_cases i
    · exact (mul_eq_zero.mp v).resolve_left (by positivity)
    exact (mul_eq_zero.mp u).resolve_left (by positivity)
  have together : z ∈ kernel p q := by
    change (p:ℝ)*z 0 + (q:ℝ)*z 1 = 0
    rw [u,v]
    ring
  exact ⟨p,q,nz,line_equal r (kernel_rank nz) live
    ((shadow_eq third bias n y x).mp mem 0) together, within_extent x y 1 n,within_extent y x 0 n⟩

theorem integer_of_hit {V : AxisLine} (r : finrank ℝ V = 1) {n : ℕ} (h : hit n V) :
    integerLine V := by
  obtain ⟨p,q,nz,h,_⟩ := visible_of_hit r h
  exact ⟨p,q,nz,h⟩

theorem full_at {n : ℕ} {V : AxisLine} (h : ¬hit n V) :
    shadow third bias n V = shadow third bias n reference := by
  rw [reference_table]
  apply Cells.ext
  intro x
  ext y
  rw [full_cell]
  constructor
  · intro mem
    exact by_contra (fun bad => h ⟨y,x,bad,mem⟩)
  intro e
  rw [shadow_eq]
  intro z
  rw [multiply_depends _ n e,sub_self]
  exact Submodule.zero_mem _

theorem first_hit {V : AxisLine} (r : finrank ℝ V = 1) (N : ℕ) :
    (determines N V ↔ identifies N V) ∧
    (identifies N V ↔ ∃ n ≤ N, hit n V) := by
  have id_to_dim : identifies N V → determines N V := by
    intro unique W rw same _
    rw [unique W rw same]
  have dim_to_hit : determines N V → ∃ n ≤ N, hit n V := by
    intro decide
    by_contra! miss
    have same : samePrefix N V reference := fun n hn => full_at (miss n hn)
    obtain ⟨rr,rt,tables,er,et,lt,high,low⟩ := indistinguishable N
    have right : samePrefix N V (baseLine N) :=
      fun n hn => (same n hn).trans (tables n hn).symm
    have un1 : ∃! X, best source third bias reference (projected third bias source reference) X := by
      rw [er]
      exact ⟨⊤,(high _).mpr rfl,fun W w => (high _).mp w⟩
    have un2 : ∃! X, best source third bias (baseLine N) (projected third bias source (baseLine N)) X := by
      rw [et]
      exact ⟨baseLine N,(low _).mpr rfl,fun W w => (low _).mp w⟩
    exact lt.ne (et.symm.trans ((decide _ rt right un2).trans
      ((decide _ rr same un1).symm.trans er)))
  have hit_to_id : (∃ n ≤ N, hit n V) → identifies N V := by
    rintro ⟨n,hn,x,y,ne,mem⟩ W rw same
    have other : x ∈ (shadow third bias n W).atPoint y := by rw [←same n hn];exact mem
    exact line_equal rw r (distinct_grid ne)
      ((shadow_eq third bias n y x).mp other 0) ((shadow_eq third bias n y x).mp mem 0)
  exact ⟨⟨hit_to_id ∘ dim_to_hit,id_to_dim⟩,⟨dim_to_hit ∘ id_to_dim,hit_to_id⟩⟩

theorem free_dimension {V : AxisLine} (r : finrank ℝ V = 1) (h : ∀ n, ¬hit n V) :
    projected third bias source V = 1 := by
  have price : objective third bias source V V = 2 / exponent := by
    apply tendsto_nhds_unique (trial_limit source third bias V (stable V))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [trial,sub_self,zero_add,bill,full_at (h n),reference_table,Dyadic.base_entropy,contraction,
      mul_div_cancel_right₀ _ (by positivity)]
  rw [(exact_projection r).2,price,min_eq_right high_reference.le]

/-! ## Exact height threshold via balanced ternary -/

theorem extend_row {n : ℕ} (d : Bit) (x : Row n) :
    val3 (Fin.cons d x : Row (n+1)) = d.val + 3 * val3 x := by
  rw [val3,Fin.sum_univ_succ,val3,Finset.mul_sum]
  simp only [Fin.cons_zero,Fin.cons_succ,Fin.val_zero,pow_zero,one_mul,Fin.val_succ]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [pow_succ',mul_assoc]

theorem balanced (n : ℕ) {z : ℤ} (h : |z| ≤ width n) :
    ∃ x y : Row n, val3 x - val3 y = z := by
  induction n generalizing z with
  | zero =>
    rw [width,abs_nonpos_iff] at h
    exact ⟨fun _ => 0,fun _ => 0,by rw [sub_self,h]⟩
  | succ n ih =>
    rw [width,abs_le] at h
    have split : ∃ a b : Bit, ∃ t : ℤ, |t| ≤ width n ∧ z = 3*t + a.val - b.val := by
      rcases (show z%3 = 0 ∨ z%3 = 1 ∨ z%3 = 2 by omega) with e|e|e
      · exact ⟨0,0,z/3,by rw [abs_le];omega,by norm_num [Bit];omega⟩
      · exact ⟨1,0,z/3,by rw [abs_le];omega,by norm_num [Bit];omega⟩
      exact ⟨0,1,z/3+1,by rw [abs_le];omega,by norm_num [Bit];omega⟩
    obtain ⟨a,b,t,small,eq⟩ := split
    obtain ⟨x,y,r⟩ := ih small
    exact ⟨Fin.cons a x,Fin.cons b y,by rw [extend_row,extend_row,eq,← r];ring⟩

theorem hit_of_visible {n : ℕ} {V : AxisLine} (v : visible n V) : hit n V := by
  obtain ⟨p,q,nz,rfl,hp,hq⟩ := v
  obtain ⟨x,y,u⟩ := balanced n hq
  obtain ⟨r,s,w⟩ := balanced n hp
  let e := (reversed n).trans (rows n)
  let X := e.symm (x,s)
  let Y := e.symm (y,r)
  have hX : e X = (x,s) := e.apply_symm_apply _
  have hY : e Y = (y,r) := e.apply_symm_apply _
  refine ⟨extend X,extend Y,?_,?_⟩
  · rw [read_extend,read_extend]
    intro eq
    have b := hX.symm.trans ((congrArg e eq).trans hY)
    obtain ⟨l,r'⟩ := Prod.mk.inj b
    rw [l,sub_self] at u
    rw [r',sub_self] at w
    exact nz.elim (fun ne => ne w.symm) (fun ne => ne u.symm)
  rw [cells_integer,←label_value,←label_value,read_extend,read_extend]
  change p * val3 (e X).1 + q * val3 (e X).2 = p * val3 (e Y).1 + q * val3 (e Y).2
  rw [hX,hY,←u,←w]
  ring

theorem width_mono {n m : ℕ} (h : n ≤ m) : width n ≤ width m := by
  have r : (3:ℤ)^n ≤ 3^m := pow_le_pow_right₀ (by norm_num) h
  have a := width_formula n
  have b := width_formula m
  omega

/-- A single level is enough. The direction is recovered precisely when
it has a nonzero integer normal in the indicated square. -/
theorem height_test (V : AxisLine) (r : finrank ℝ V = 1) (N : ℕ) :
    (determines N V ↔ hit N V) ∧ (hit N V ↔ visible N V) ∧
    (identifies N V ↔ visible N V) := by
  have test : hit N V ↔ visible N V := ⟨visible_of_hit r,hit_of_visible⟩
  have id : identifies N V ↔ visible N V := by
    rw [(first_hit r N).2]
    refine ⟨?_,fun a => ⟨N,le_rfl,hit_of_visible a⟩⟩
    rintro ⟨n,le,h⟩
    obtain ⟨p,q,nz,e,u,v⟩ := visible_of_hit r h
    exact ⟨p,q,nz,e,u.trans (width_mono le),v.trans (width_mono le)⟩
  exact ⟨(first_hit r N).1.trans (id.trans test.symm),test,id⟩

theorem finite_decision (V : AxisLine) (r : finrank ℝ V = 1) :
    (∃ N, determines N V) ↔ integerLine V := by
  constructor
  · rintro ⟨N,h⟩
    exact integer_of_hit r ((height_test V r N).1.mp h)
  rintro ⟨p,q,nz,eq⟩
  let N := (max |p| |q|).toNat
  have enough (k : ℕ) : (k:ℤ) ≤ width k := by
    induction k with
    | zero => simp [width]
    | succ k ih => rw [width,Nat.cast_succ];omega
  have bound := enough N
  unfold N at bound
  exact ⟨N,(height_test V r N).1.mpr (hit_of_visible
    ⟨p,q,nz,eq,by unfold N;omega,by unfold N;omega⟩)⟩

/-! ## The isolated minimum among non-coordinate projections -/

theorem integer_bound {p q : ℤ} (hp : p ≠ 0) (hq : q ≠ 0) (away : ¬matched p q) :
    gain / exponent ≤ objective third bias source (kernel p q) (kernel p q) := by
  obtain ⟨L,lower⟩ := unmatched_lower hp hq away
  have zero : Tendsto (fun n : ℕ => (L:ℝ)/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have step := (tendsto_const_nhds (x:=gain)).mul
    ((tendsto_const_nhds (x:=(1:ℝ))).sub zero)
  rw [sub_zero,mul_one] at step
  apply le_of_tendsto_of_tendsto (step.div_const exponent)
    (trial_limit source third bias (kernel p q) (stable (kernel p q)))
  filter_upwards [eventually_ge_atTop L,eventually_gt_atTop (0:ℕ)] with n hn pos
  rw [trial,sub_self,zero_add,contraction,exact_cost]
  refine div_le_div_of_nonneg_right ?_ exponent_pos.le
  have hi : 0 < (n:ℝ) := by positivity
  rw [show gain * (1 - (L:ℝ)/n) = gain * ((n:ℝ)-L) / n by field_simp]
  exact div_le_div_of_nonneg_right (lower n hn) hi.le

theorem away_lower {V : AxisLine} (r : finrank ℝ V = 1) (axes : ¬ coordinate V)
    (away : ¬ powerLine V) :
    gain / exponent ≤ projected third bias source V := by
  have cap : gain / exponent ≤ 1 := by
    rw [div_le_iff₀ exponent_pos,one_mul]
    exact gain_bounds.2.le
  by_cases found : ∃ n, hit n V
  · obtain ⟨n,h⟩ := found
    obtain ⟨p,q,nz,rfl⟩ := integer_of_hit r h
    have hp : p ≠ 0 := by
      rintro rfl
      have hq := nz.resolve_left (not_not.mpr rfl)
      exact axes (Or.inr (by simpa using kernel_scale hq 0 1))
    have hq : q ≠ 0 := by
      rintro rfl
      exact axes (Or.inl (by simpa using kernel_scale hp 1 0))
    rw [(exact_projection r).2]
    exact le_min (integer_bound hp hq (fun e => away (matched_line e))) cap
  push Not at found
  rw [free_dimension r found]
  exact cap

theorem separation :
    1/exponent < 3/2/exponent ∧ 3/2/exponent < gain/exponent ∧ gain/exponent < 1 := by
  refine ⟨div_lt_div_of_pos_right (by norm_num) exponent_pos,
    div_lt_div_of_pos_right gain_bounds.1 exponent_pos,?_⟩
  rw [div_lt_iff₀ exponent_pos,one_mul]
  exact gain_bounds.2

/-- For the product of two uniform ternary Cantor measures, the minimum
over non-coordinate projections is isolated. It is attained precisely by
the directions whose two normal coefficients differ in absolute value
by a power of three. The estimate for the remaining directions is a
lower bound, with no assertion of sharpness. -/
theorem isolated_minimum (V : AxisLine) (r : finrank ℝ V = 1) :
    let D := projected third bias source V
    Ball.Hausdorff ((law third bias source).map (perpendicular V)) D ∧
    (D = 1 / exponent ↔ coordinate V) ∧
    (D = 3/2 / exponent ↔ powerLine V) ∧
    (¬ coordinate V → 3/2 / exponent ≤ D) ∧
    (¬ coordinate V → ¬ powerLine V → (17 - 3*exponent) / 8 / exponent ≤ D) ∧
    (¬ integerLine V → D = 1) := by
  obtain ⟨ab,bc,_⟩ := separation
  have low (a : ¬ coordinate V) : 3/2 / exponent ≤ projected third bias source V := by
    by_cases h : powerLine V
    · exact (power_dimension h r).ge
    exact bc.le.trans (away_lower r a h)
  refine ⟨(exact_projection r).1,⟨?_,fun a => coordinate_dimension a r⟩,
    ⟨?_,fun h => power_dimension h r⟩,low,away_lower r,?_⟩
  · intro e
    by_contra a
    exact ab.not_ge ((low a).trans_eq e)
  · intro e
    have a : ¬ coordinate V := fun h => ab.ne ((coordinate_dimension h r).symm.trans e)
    by_contra h
    exact bc.not_ge ((away_lower r a h).trans_eq e)
  exact fun h => free_dimension r (fun _ e => h (integer_of_hit r e))

end Isolation
end CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed
end
