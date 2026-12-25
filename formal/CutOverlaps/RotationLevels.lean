import CutOverlaps.QuotientOrbit
import CutOverlaps.RotationMoving
import CutOverlaps.TestScale
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Strictly separated positive gaps. Each gap exceeds every sum
of the chosen later gaps. Hence all finite subset sums are distinct. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Components
namespace Levels

open Finset

variable {S : Finset ℕ} {f : ℕ → ℝ}

structure lacunary (S : Finset ℕ) (f : ℕ → ℝ) : Prop where
  pos : ∀ i ∈ S, 0 < f i
  step : ∀ i ∈ S, ∀ j ∈ S, i < j → 2 * f j ≤ f i

theorem lacunary.tail (h : lacunary S f) {T : Finset ℕ} (sub : T ⊆ S)
    {i : ℕ} (hi : i ∈ S) (first : ∀ j ∈ T, i < j) :
    (∑ j ∈ T, f j) < f i := by
  induction T using Finset.strongInductionOn generalizing i with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with z|live
    · rw [z,sum_empty]
      exact h.pos i hi
    obtain ⟨j,hj,early⟩ := T.exists_min_image id live
    have lt : ∀ k ∈ T.erase j, j < k := by
      intro k hk
      exact lt_of_le_of_ne (early k (mem_erase.mp hk).2) (mem_erase.mp hk).1.symm
    have rest := ih _ (erase_ssubset hj) ((erase_subset _ _).trans sub) (sub hj) lt
    rw [←sum_erase_add T f hj]
    linarith only [rest,h.step i hi j (sub hj) (first j hj)]

theorem lacunary.compare (h : lacunary S f) {T R : Finset ℕ} (sub : T ⊆ S)
    (inc : R ⊆ S) {i : ℕ} (hi : i ∈ T \ R) (first : ∀ j ∈ R \ T, i < j) :
    (∑ j ∈ R, f j) < ∑ j ∈ T, f j := by
  have lt := h.tail (sdiff_subset.trans inc) (sub (mem_sdiff.mp hi).1) first
  have own : f i ≤ ∑ j ∈ T \ R, f j :=
    single_le_sum (fun j hj => (h.pos j (sub (mem_sdiff.mp hj).1)).le) hi
  have eqT := sum_sdiff (inter_subset_left (s₁ := T) (s₂ := R)) (f := f)
  have eqR := sum_sdiff (inter_subset_left (s₁ := R) (s₂ := T)) (f := f)
  have remove (a b : Finset ℕ) : a \ (a ∩ b) = a \ b := by
    ext x
    simp only [Finset.mem_sdiff,Finset.mem_inter]
    tauto
  rw [remove] at eqT eqR
  rw [Finset.inter_comm R T] at eqR
  linarith only [lt,own,eqT,eqR]

theorem lacunary.independent (h : lacunary S f) {T R : Finset ℕ} (sub : T ⊆ S)
    (inc : R ⊆ S) (eq : (∑ j ∈ T, f j) = ∑ j ∈ R, f j) : T = R := by
  let X := (T \ R) ∪ (R \ T)
  rcases X.eq_empty_or_nonempty with z|live
  · ext x
    have e : x ∉ X := by rw [z]; simp
    change ¬ x ∈ X at e
    simp only [X,Finset.mem_union,Finset.mem_sdiff] at e
    tauto
  obtain ⟨i,hi,first⟩ := X.exists_min_image id live
  rcases mem_union.mp hi with a|a
  · exfalso
    apply ne_of_lt (h.compare sub inc a ?_) eq.symm
    intro j hj
    refine lt_of_le_of_ne (first j (mem_union_right _ hj)) ?_
    intro e
    subst j
    exact (mem_sdiff.mp hj).2 (mem_sdiff.mp a).1
  exfalso
  apply ne_of_lt (h.compare inc sub a ?_) eq
  intro j hj
  refine lt_of_le_of_ne (first j (mem_union_left _ hj)) ?_
  intro e
  subst j
  exact (mem_sdiff.mp hj).2 (mem_sdiff.mp a).1

end Levels
end CutOverlaps.Dictionary.MetricCode
end

/-! Count real linear combinations with bounded natural multiplicities.
The values of the generators may have arbitrary arithmetic relations. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Components
namespace Levels

open Finset
variable {G I : Type*} [Fintype G] {v : G → ℝ} {B : ℕ}

def represented (v : G → ℝ) (B : ℕ) (x : ℝ) :=
  ∃ c : G → ℕ, (∀ g, c g ≤ B) ∧ x = ∑ g, (c g:ℝ) * v g

theorem represented.count {s : Finset I} {f : I → ℝ}
    (fit : ∀ i ∈ s, represented v B (f i)) (inj : Set.InjOn f s) :
    s.card ≤ (B+1) ^ Fintype.card G := by
  let read := fun c : G → Fin (B+1) => ∑ g, ((c g).val:ℝ) * v g
  have sub : s.image f ⊆ Finset.univ.image read := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨c,cap,eq⟩ := fit i hi
    exact Finset.mem_image.mpr ⟨fun g => ⟨c g,Nat.lt_succ_of_le (cap g)⟩,mem_univ _,eq.symm⟩
  have le := (card_le_card sub).trans card_image_le
  rw [card_image_of_injOn inj,card_univ,Fintype.card_fun,Fintype.card_fin] at le
  exact le

theorem represented.sum {s : Finset I} {f : I → ℝ}
    (fit : ∀ i ∈ s, represented v B (f i)) {T : Finset I} (incl : T ⊆ s) :
    represented v (s.card * B) (∑ i ∈ T, f i) := by
  unfold represented at fit
  choose! c cap eq using fit
  refine ⟨fun g => ∑ i ∈ T, c i g,?_,?_⟩
  · intro g
    have le := Finset.sum_le_sum (s := T) (fun i hi => cap i (incl hi) g)
    rw [Finset.sum_const,smul_eq_mul] at le
    exact le.trans (Nat.mul_le_mul_right _ (card_le_card incl))
  simp only [Nat.cast_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i hi => eq i (incl hi)

theorem represented.difference {x y : ℝ} (a : represented v B x) (b : represented v B y) :
    represented (Sum.elim v (fun i => -v i)) B (x-y) := by
  obtain ⟨c,hc,rfl⟩ := a
  obtain ⟨d,hd,rfl⟩ := b
  refine ⟨Sum.elim c d,?_,?_⟩
  · rintro (i|i)
    · exact hc i
    exact hd i
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,mul_neg,Finset.sum_neg_distrib,sub_eq_add_neg]

end Levels
end CutOverlaps.Dictionary.MetricCode
end

/-! Counting the possible gaps first, and then their subset sums,
removes any need for a separate bound on the number of word pairs. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Components
namespace Levels

open Finset

theorem counts_bound {m B k d : ℕ} (bits : B < 2^d) (few : m ≤ (B+1)^k)
    (distinct : 2^m ≤ (m*B+1)^k) :
    m ≤ d * (k+1) * k := by
  have positive : 1 ≤ (B+1)^k := Nat.succ_le_of_lt (pow_pos (Nat.succ_pos _) _)
  have costs : m * B + 1 ≤ (B+1)^(k+1) := by
    rw [pow_succ,mul_add,mul_one]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ few) positive
  have larger := Nat.pow_le_pow_left (Nat.succ_le_of_lt bits) (k+1)
  have result := distinct.trans (Nat.pow_le_pow_left (costs.trans larger) k)
  rw [←pow_mul,←pow_mul] at result
  rw [Nat.mul_assoc]
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp result

theorem lacunary.bound {G : Type*} [Fintype G] {v : G → ℝ} {B d : ℕ}
    {S : Finset ℕ} {f : ℕ → ℝ} (h : lacunary S f)
    (bits : B < 2^d) (fit : ∀ i ∈ S, represented v B (f i)) :
    S.card ≤ d * (Fintype.card G + 1) * Fintype.card G := by
  have inj : Set.InjOn f S := by
    intro i hi j hj e
    have same : ({i} : Finset ℕ) = {j} := h.independent
      (singleton_subset_iff.mpr hi) (singleton_subset_iff.mpr hj) (by simpa only [sum_singleton] using e)
    simpa only [singleton_inj] using same
  apply counts_bound bits (represented.count fit inj)
  have all : ∀ T ∈ S.powerset, represented v (S.card * B) (∑ i ∈ T, f i) :=
    fun T hT => represented.sum fit (mem_powerset.mp hT)
  have apart : Set.InjOn (fun T : Finset ℕ => ∑ i ∈ T, f i) S.powerset :=
    fun _ u _ w eq => h.independent (mem_powerset.mp u) (mem_powerset.mp w) eq
  simpa only [card_powerset] using represented.count all apart

end Levels
end CutOverlaps.Dictionary.MetricCode
end

/-! Products are grouped by their multiplicity vectors. This works
for a fixed finite set of arbitrary real numbers, including zero. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Components
namespace Levels

open Finset
variable {G J : Type*} [Fintype G] [Fintype J] {N : ℕ}

abbrev Exponents (G : Type*) (N : ℕ) := G → Fin (N+1)

def powers (v : G → ℝ) (e : Exponents G N) := ∏ g, v g ^ (e g).val

def counts (f : Fin N → G) : Exponents G N := fun g =>
  ⟨(univ.filter fun i => f i = g).card,Nat.lt_succ_of_le
    ((card_filter_le _ _).trans_eq (by rw [card_univ,Fintype.card_fin]))⟩

theorem collect (v : G → ℝ) (f : Fin N → G) :
    (∏ i, v (f i)) = powers v (counts f) := by
  rw [←Finset.prod_fiberwise' univ f v,powers]
  exact prod_congr rfl fun g _ => by rw [prod_const]; rfl

theorem group (v : G → ℝ) (f : J → G) :
    represented v (Fintype.card J) (∑ j, v (f j)) := by
  refine ⟨fun g => (univ.filter fun j => f j = g).card,?_,?_⟩
  · exact fun _ => (card_filter_le _ _).trans_eq card_univ
  rw [←Finset.sum_fiberwise' univ f v]
  exact sum_congr rfl fun g _ => by rw [sum_const,nsmul_eq_mul]

theorem expansion [DecidableEq G] (v : G → ℝ) (f : J → Fin N → G) :
    represented (powers (N := N) v) (Fintype.card J) (∑ j, ∏ i, v (f j i)) := by
  simp_rw [collect]
  exact group (powers v) (fun j => counts (f j))

end Levels
end CutOverlaps.Dictionary.MetricCode
end

/-! A split at level i supplies a positive coordinate gap at scale
4^{-i}. Its allowed logarithmic loss, in bits, is the number h. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Components
namespace Levels

open Finset

def Visible (h i : ℕ) (x : ℝ) : Prop :=
  1 ≤ (2:ℝ)^h * (4^i * x) ∧ 4^i * x ≤ 1

theorem Visible.pos {h i : ℕ} {x : ℝ} (a : Visible h i x) : 0 < x := by
  by_contra! neg
  have low := mul_nonpos_of_nonneg_of_nonpos (by positivity : (0:ℝ) ≤ 2^h)
    (mul_nonpos_of_nonneg_of_nonpos (by positivity : (0:ℝ) ≤ 4^i) neg)
  linarith only [a.1,low]

theorem Visible.drops {h i j : ℕ} {x y : ℝ} (a : Visible h i x) (b : Visible h j y)
    (gap : i + (h+1) ≤ j) : 2 * y ≤ x := by
  have le : (2:ℝ)^(h+1) * 4^i ≤ 4^j := by
    rw [mul_comm]
    refine le_trans ?_ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) gap)
    rw [pow_add (4:ℝ) i (h+1)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (2:ℝ) ≤ 4) (h+1))
      (by positivity : (0:ℝ) ≤ 4^i)
  rw [pow_succ] at le
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 4^i)
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^h)
  refine le_trans ?_ (b.2.trans a.1)
  exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right le b.pos.le)

theorem same_bin {i j m : ℕ} (lt : i < j) (same : i % m = j % m) :
    i + m ≤ j := by
  have a := Nat.mod_add_div i m
  have b := Nat.mod_add_div j m
  have less : i / m < j / m := by
    by_contra! big
    have rev := Nat.mul_le_mul_left m big
    omega
  have high := Nat.mul_le_mul_left m (Nat.succ_le_of_lt less)
  rw [Nat.mul_succ] at high
  omega

theorem level_bound {G : Type*} [Fintype G] {v : G → ℝ} {B d h : ℕ}
    {S : Finset ℕ} {f : ℕ → ℝ} (bits : B < 2^d)
    (fit : ∀ i ∈ S, represented v B (f i)) (vis : ∀ i ∈ S, Visible h i (f i)) :
    S.card ≤ (h+1) * (d * (Fintype.card G + 1) * Fintype.card G) := by
  have maps : ∀ i ∈ S, i % (h+1) ∈ range (h+1) :=
    fun i _ => mem_range.mpr (Nat.mod_lt _ (Nat.succ_pos h))
  rw [card_eq_sum_card_fiberwise (f := fun i => i % (h+1)) maps]
  have each (r : ℕ) : (S.filter (fun i => i % (h+1) = r)).card ≤
      d * (Fintype.card G + 1) * Fintype.card G := by
    have a : lacunary (S.filter (fun i => i % (h+1) = r)) f := by
      refine ⟨fun i hi => (vis i (mem_filter.mp hi).1).pos,?_⟩
      intro i hi j hj lt
      exact (vis i (mem_filter.mp hi).1).drops (vis j (mem_filter.mp hj).1)
        (same_bin lt ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm))
    exact a.bound bits fun i hi => fit i (mem_filter.mp hi).1
  refine (Finset.sum_le_sum (fun r _ => each r)).trans_eq ?_
  rw [Finset.sum_const,smul_eq_mul,card_range]

end Levels
end CutOverlaps.Dictionary.MetricCode
end

/-! Each coefficient of a matrix word with an arbitrary rectangular
readout is a sum of |J|^n products of n+1 fixed real numbers. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Components
namespace Levels

open Finset
variable {A J R : Type*} [Fintype J] [DecidableEq J]
    (F : A → Matrix J J ℝ) (B : Matrix R J ℝ)


abbrev Symbols (A J R : Type*) := (R × J) ⊕ (A × J × J)

def number : Symbols A J R → ℝ
  | .inl (i,j) => B i j
  | .inr (a,i,j) => F a i j

theorem paths (n : ℕ) (w : Path A) (i : R) (j : J) :
    ∃ t : (Fin n → J) → Fin (n+1) → Symbols A J R,
      (B * multiply F n w) i j = ∑ p, ∏ q, number F B (t p q) := by
  induction n generalizing j with
  | zero =>
    refine ⟨fun _ _ => .inl (i,j),?_⟩
    change (B * (1 : Matrix J J ℝ)) i j = _
    simp [number]
  | succ n ih =>
    choose t eq using ih
    let f : (Fin (n+1) → J) → Fin (n+2) → Symbols A J R := fun p =>
      Fin.cons (Sum.inr (w n,p 0,j)) (t (p 0) (Fin.tail p))
    refine ⟨f,?_⟩
    change (B * (multiply F n w * F (w n))) i j = _
    rw [←Matrix.mul_assoc,Matrix.mul_apply]
    let e : J × (Fin n → J) ≃ (Fin (n+1) → J) := Fin.consEquiv (fun _ => J)
    rw [←Equiv.sum_comp e (fun p => ∏ q, number F B (f p q)),Fintype.sum_prod_type]
    refine sum_congr rfl fun k _ => ?_
    rw [eq,Finset.sum_mul]
    refine sum_congr rfl fun p _ => ?_
    change _ = ∏ q, number F B (f (Fin.cons k p) q)
    simp only [f,Fin.cons_zero,Fin.tail_cons,Fin.prod_univ_succ,Fin.cons_succ]
    rw [mul_comm]
    rfl

variable [Fintype A] [Fintype R]

theorem matrix_coeff (n : ℕ) (w : Path A) (i : R) (j : J) :
    represented (powers (N := n+1) (number F B)) ((Fintype.card J)^n)
      ((B * multiply F n w) i j) := by
  obtain ⟨t,eq⟩ := paths F B n w i j
  rw [eq]
  simpa only [Fintype.card_fun,Fintype.card_fin] using expansion (number F B) t

end Levels
end CutOverlaps.Dictionary.MetricCode
end

/-! Explicit polynomial level count for arbitrary real matrix
products. A fixed left factor permits reading restricted coordinates
or a lower-dimensional subspace. No arithmetic separation is assumed. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Components
namespace Levels

open Finset
variable {A J R : Type*} [Fintype J] [DecidableEq J]
    (F : A → Matrix J J ℝ) (B : Matrix R J ℝ)

variable [Fintype A] [Fintype R]

def symbols (g n : ℕ) := 2 * (n+2)^g

def limit (j g n h : ℕ) :=
  (h+1) * ((j*n+1) * (symbols g n+1) * symbols g n)

def Split (n h i : ℕ) := ∃ (x y : Path A) (p : R) (q : J),
  Visible h i |(B * multiply F n x) p q - (B * multiply F n y) p q|

def signed (n : ℕ) := Sum.elim (powers (N := n+1) (number F B))
  (fun e : Exponents (Symbols A J R) (n+1) => -powers (number F B) e)

theorem gap (n : ℕ) (x y : Path A) (p : R) (q : J) :
    represented (signed F B n) ((Fintype.card J)^n)
      |(B * multiply F n x) p q - (B * multiply F n y) p q| := by
  have a := matrix_coeff F B n x p q
  have c := matrix_coeff F B n y p q
  rcases le_total ((B * multiply F n y) p q) ((B * multiply F n x) p q) with xy|yx
  · rw [abs_of_nonneg (sub_nonneg.mpr xy)]
    exact a.difference c
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr yx)]
  exact c.difference a

theorem matrix_bound {n h : ℕ} (S : Finset ℕ) (split : ∀ i ∈ S, Split F B n h i) :
    S.card ≤ limit (Fintype.card J) (Fintype.card (Symbols A J R)) n h := by
  have bits : (Fintype.card J)^n < 2^(Fintype.card J*n+1) := by
    have le := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := Fintype.card J)).le n
    rw [←pow_mul] at le
    exact le.trans_lt (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _))
  have ex (i : ℕ) (hi : i ∈ S) :
      ∃ z, represented (signed F B n) ((Fintype.card J)^n) z ∧ Visible h i z := by
    obtain ⟨x,y,p,q,vis⟩ := split i hi
    exact ⟨_,gap F B n x y p q,vis⟩
  choose! f fit vis using ex
  have result := level_bound (S := S) (f := f) bits fit vis
  simpa only [Fintype.card_sum,Exponents,Fintype.card_fun,Fintype.card_fin,limit,symbols,
    two_mul,show n + 1 + 1 = n + 2 from rfl] using result

end Levels
end CutOverlaps.Dictionary.MetricCode
end

/-! Homogeneous coordinates for the normalized affine maps.
Products use the same outside-first convention as the word process. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Components
namespace Levels

open Transfer
open scoped Matrix
variable {A K R : Type*} [Fintype K]


def spatial : (Option K → ℝ) →ₗ[ℝ] Space K where
  toFun u := WithLp.toLp 2 (fun k => u (.some k))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def row (x : Space K) (c : ℝ) : Option K → ℝ
  | .none => c
  | .some k => x k

theorem spatial_row (x : Space K) (c : ℝ) : spatial (row x c) = x := rfl

theorem row_spatial (u : Option K → ℝ) : row (spatial u) (u .none) = u := by
  funext i
  cases i <;> rfl

theorem row_add (x y : Space K) (a b : ℝ) : row (x+y) (a+b) = row x a + row y b := by
  funext i
  cases i <;> rfl

omit [Fintype K] in
theorem row_smul (x : Space K) (a b : ℝ) : row (a • x) (a*b) = a • row x b := by
  funext i
  cases i <;> rfl

theorem acts (q : RatioMark K) (x : Space K) (a : ℝ) :
    q.act (a • x) = a • q.act x := by
  rw [q.act_unitary,q.act_unitary,map_smul,smul_comm]

def homogeneous (q : RatioMark K) (v : Space K) :
    (Option K → ℝ) →ₗ[ℝ] (Option K → ℝ) where
  toFun u := row (q.ratio⁻¹ • (u .none • v + q.act (spatial u))) (q.ratio⁻¹ * u .none)
  map_add' x y := by
    rw [Pi.add_apply,map_add,map_add,add_smul,add_add_add_comm,smul_add,mul_add,row_add]
  map_smul' a x := by
    simp only [Pi.smul_apply,smul_eq_mul,map_smul,acts,mul_smul,←smul_add,RingHom.id_apply]
    rw [smul_comm q.ratio⁻¹ a,mul_left_comm q.ratio⁻¹ a,row_smul]

theorem identity (u : Option K → ℝ) : homogeneous 1 0 u = u := by
  change row ((1:ℝ)⁻¹ • (u .none • 0 + spatial u)) ((1:ℝ)⁻¹ * u .none) = _
  rw [inv_one,one_mul,smul_zero,zero_add,one_smul,row_spatial]

theorem composition (q r : RatioMark K) (v w : Space K) (u : Option K → ℝ) :
    homogeneous q v (homogeneous r w u) = homogeneous (q*r) (v + q.act w) u := by
  change row (q.ratio⁻¹ • ((r.ratio⁻¹ * u .none) • v +
    q.act (r.ratio⁻¹ • (u .none • w + r.act (spatial u)))))
      (q.ratio⁻¹ * (r.ratio⁻¹ * u .none)) =
    row ((q.ratio*r.ratio)⁻¹ • (u .none • (v + q.act w) + q.act (r.act (spatial u))))
      ((q.ratio*r.ratio)⁻¹ * u .none)
  rw [mul_inv,←mul_assoc,mul_smul,acts,←smul_add,smul_smul,map_add,acts,
    smul_add (u .none) v (q.act w),add_assoc]

end Levels
end CutOverlaps.Dictionary.MetricCode
end

/-! The split count is polynomial when the allowed logarithmic
loss is linear. This gives a concrete logarithmic surprise cutoff. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Components
namespace Levels

open Grid

def degree (C j g : ℕ) := C + 2 + (j + 2 + (1 + g) + (1 + g))

theorem linear_factor (C n : ℕ) :
    C*(n+1)+1 ≤ (n+3)^(C+2) := by
  have one : C+1 ≤ (n+3)^(C+1) :=
    (Nat.lt_two_pow_self (n := C+1)).le.trans (Nat.pow_le_pow_left (by omega) _)
  rw [show C + 2 = C + 1 + 1 from rfl,pow_succ]
  exact (show C*(n+1)+1 ≤ (C+1)*(n+3) by nlinarith).trans
    (Nat.mul_le_mul_right _ one)

theorem polynomial {C j g n h : ℕ} (linear : h ≤ C*(n+1)) :
    limit j g n h ≤ (n+3)^degree C j g := by
  have first := (Nat.add_le_add_right linear 1).trans (linear_factor C n)
  have second : j*n+1 ≤ (n+3)^(j+2) :=
    (Nat.add_le_add_right (Nat.mul_le_mul_left j (Nat.le_succ n)) 1).trans (linear_factor j n)
  have last : symbols g n + 1 ≤ (n+3)^(1+g) := by
    rw [pow_add,pow_one,symbols]
    have bound := Nat.pow_le_pow_left (show n+2 ≤ n+3 by omega) g
    have pos : 0 < (n+2)^g := by positivity
    exact (show 2*(n+2)^g+1 ≤ 3*(n+2)^g by omega).trans
      (Nat.mul_le_mul (by omega) bound)
  rw [limit,degree,pow_add,pow_add (n+3) (j+2+(1+g)),pow_add (n+3) (j+2)]
  exact Nat.mul_le_mul first (Nat.mul_le_mul (Nat.mul_le_mul second last)
    ((Nat.le_succ _).trans last))

def cutoff (D n : ℕ) : ℝ := 2 * ((D:ℝ) * symbolBits (n+3))

theorem cutoff_tail {N D n : ℕ} (poly : N ≤ (n+3)^D) :
    (N:ℝ) * tolerance (cutoff D n / 2) ≤ 1 := by
  rw [cutoff,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),tolerance_count (by omega)]
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast poly : (N:ℝ) ≤ ((n+3:ℕ):ℝ)^D)
    (by positivity)).trans_eq (mul_inv_cancel₀ (by positivity))

theorem cutoff_size (D n : ℕ) :
    (⌈cutoff D n⌉₊:ℝ) ≤ (2 * D + 1) * (1 + symbolBits (n+3)) := by
  have nn : 0 ≤ symbolBits (n+3) :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast show 1 ≤ n+3 by omega)) log_two_pos.le
  have low : 0 ≤ cutoff D n := by unfold cutoff; positivity
  have le := Nat.ceil_lt_add_one low
  unfold cutoff at *
  linarith only [le,nn,Nat.cast_nonneg D (α := ℝ)]

end Levels
end CutOverlaps.Dictionary.MetricCode
end

/-! The last homogeneous column is the actual normalized
translation, while the other columns are the orthogonal action. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Components
namespace Levels

open Transfer
open scoped Matrix
variable {A K R : Type*} [Fintype K]

variable [DecidableEq K] (s : A → RatioMark K) (c : A → Space K)
    (E : Space K →ₗ[ℝ] (R → ℝ))


def letter (a : A) : Matrix (Option K) (Option K) ℝ :=
  LinearMap.toMatrix' (homogeneous (s a) (c a))

def observe : Matrix R (Option K) ℝ := LinearMap.toMatrix' (E.comp spatial)

omit [DecidableEq K] in
theorem displacement (n : ℕ) (w : Path A) :
    Natural.B s c (n+1) w =
      Natural.B s c n w + (multiply s n w).act (c (w n)) := by
  change multiply (Affine.letter (RatioMark.linear s) c) n w
    (c (w n) + (s (w n)).act 0) = _
  rw [map_zero,add_zero,Affine.action,←RatioMark.act_word]
  rfl

theorem transform (n : ℕ) (w : Path A) (u : Option K → ℝ) :
    multiply (letter s c) n w *ᵥ u = homogeneous (multiply s n w) (Natural.B s c n w) u := by
  induction n generalizing u with
  | zero =>
    change (1 : Matrix (Option K) (Option K) ℝ) *ᵥ u = homogeneous 1 0 u
    rw [Matrix.one_mulVec,identity]
  | succ n ih =>
    change (multiply (letter s c) n w * letter s c (w n)) *ᵥ u =
      homogeneous (multiply s n w * s (w n)) (Natural.B s c (n+1) w) u
    rw [←Matrix.mulVec_mulVec,ih,show letter s c (w n) =
      LinearMap.toMatrix' (homogeneous (s (w n)) (c (w n))) from rfl,LinearMap.toMatrix'_mulVec,
      composition,displacement]

def component (q : RatioMark K) (v : Space K) : Option K → Space K
  | .none => q.ratio⁻¹ • v
  | .some j => q.unitaryPart (EuclideanSpace.single j 1)

theorem selected (q : RatioMark K) (v : Space K) (j : Option K) :
    spatial (homogeneous q v (Pi.single j 1)) = component q v j := by
  change q.ratio⁻¹ • ((Pi.single j 1 : Option K → ℝ) .none • v + q.act (spatial (Pi.single j 1))) = _
  cases j with
  | none =>
    have eq : spatial (Pi.single (.none : Option K) (1:ℝ)) = (0 : Space K) := by
      apply PiLp.ext
      intro i
      change (Pi.single .none 1 : Option K → ℝ) (.some i) = 0
      simp
    rw [eq,map_zero,add_zero,Pi.single_eq_same,one_smul,component]
  | some j =>
    have eq : spatial (Pi.single (.some j) 1) = EuclideanSpace.single j (1:ℝ) := by
      apply PiLp.ext
      intro i
      change (Pi.single (.some j) 1 : Option K → ℝ) (.some i) = _
      simp [Pi.single_apply]
    rw [eq,Pi.single_eq_of_ne (by simp),zero_smul,zero_add,q.act_unitary,
      inv_smul_smul₀ q.pos.ne',component]

theorem coordinate (n : ℕ) (w : Path A) (i : R) (j : Option K) :
    (observe E * multiply (letter s c) n w) i j =
      E (component (multiply s n w) (Natural.B s c n w) j) i := by
  have eq := Matrix.mulVec_single_one (observe E * multiply (letter s c) n w) j
  rw [←Matrix.mulVec_mulVec,transform,observe,LinearMap.toMatrix'_mulVec,
    LinearMap.comp_apply,selected] at eq
  exact congrFun eq.symm i

end Levels
end CutOverlaps.Dictionary.MetricCode
end

/-! A polynomial bound for the actual affine readout. In particular
E may be any fixed orthogonal projection followed by a basis readout,
with no rationality or separation condition. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Components
namespace Levels

open Transfer
open scoped Matrix
variable {A K R : Type*} [Fintype K]

variable (s : A → RatioMark K) (c : A → Space K)
    (E : Space K →ₗ[ℝ] (R → ℝ))


def entry (n : ℕ) (x : Path A) (i : R) (j : Option K) :=
  E (component (multiply s n x) (Natural.B s c n x) j) i

def separation (n ℓ : ℕ) (x y : Path A) (i : R) (j : Option K) :=
  4^ℓ * |entry s c E n x i j - entry s c E n y i j|

def appears (n h ℓ : ℕ) := ∃ (x y : Path A) (i : R) (j : Option K),
  1 ≤ (2:ℝ)^h * separation s c E n ℓ x y i j ∧ separation s c E n ℓ x y i j ≤ 1

variable [Fintype A] [Fintype R]

def exponent (A K R : Type*) [Fintype A] [Fintype K] [Fintype R] (C : ℕ) :=
  degree C (Fintype.card (Option K)) (Fintype.card (Symbols A (Option K) R))

theorem affine_levels {C n h : ℕ} (linear : h ≤ C*(n+1)) (S : Finset ℕ)
    (split : ∀ ℓ ∈ S, appears s c E n h ℓ) :
    S.card ≤ (n+3)^exponent A K R C := by
  have witness (ℓ) (hℓ : ℓ ∈ S) : Split (letter s c) (observe E) n h ℓ := by
    obtain ⟨x,y,i,j,seen⟩ := split ℓ hℓ
    refine ⟨x,y,i,j,?_⟩
    rw [coordinate,coordinate]
    exact seen
  exact (matrix_bound (letter s c) (observe E) S witness).trans (polynomial linear)

theorem split_times {C n h : ℕ} (linear : h ≤ C*(n+1)) (I : Finset ℕ)
    (ℓ : ℕ → ℕ) (unique : Set.InjOn ℓ I) (split : ∀ i ∈ I, appears s c E n h (ℓ i)) :
    I.card ≤ (n+3)^exponent A K R C := by
  rw [←Finset.card_image_of_injOn unique]
  apply affine_levels s c E linear
  intro j hj
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
  exact split i hi

end Levels
end CutOverlaps.Dictionary.MetricCode
end

/-! At each genuine split, two target atoms of nonnegligible mass
contain a pair of paths with a bounded price. No additional choice
of a representative of every atom is needed. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Components
namespace Levels

open Set Rare

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {D V W : Set Ω} {m : ℕ} {K : Ω × Ω → ℝ}

theorem cheap_pair (mV : MeasurableSet V) (mW : MeasurableSet W)
    (v : V ⊆ D) (w : W ⊆ D) (vd : 1 ≤ (2:ℝ)^m * μ.real V)
    (wd : 1 ≤ (2:ℝ)^m * μ.real W) (small : μ.real D ≤ 1)
    (nn : ∀ p, 0 ≤ K p) (ok : Integrable K (μ.prod μ)) (budget : pairPrice μ K D ≤ 2^m) :
    ∃ x ∈ V, ∃ y ∈ W, K (x,y) ≤ (2:ℝ)^(3*m+1) := by
  by_contra! high
  have pos : 0 < μ.real V := pos_of_mul_pos_right
    (lt_of_lt_of_le zero_lt_one vd) (by positivity)
  have dp := pos.trans_le (measureReal_mono v)
  have total : (∫ p in D ×ˢ D, K p ∂μ.prod μ) ≤ (2:ℝ)^m :=
    ((div_le_iff₀ dp).mp budget).trans (mul_le_of_le_one_right (by positivity) small)
  have low : (∫ _ in V ×ˢ W, (2:ℝ)^(3*m+1) ∂μ.prod μ) ≤
      ∫ p in V ×ˢ W, K p ∂μ.prod μ := by
    refine integral_mono_ae (integrable_const _) ok.integrableOn ?_
    filter_upwards [ae_restrict_mem (mV.prod mW)] with p hp
    exact (high p.1 hp.1 p.2 hp.2).le
  rw [setIntegral_const,smul_eq_mul,measureReal_prod_prod] at low
  have large : (∫ p in V ×ˢ W, K p ∂μ.prod μ) ≤ ∫ p in D ×ˢ D, K p ∂μ.prod μ :=
    setIntegral_mono_set ok.integrableOn (Filter.Eventually.of_forall nn)
      (Filter.Eventually.of_forall fun _ h => ⟨v h.1,w h.2⟩)
  have mv := one_le_mul_of_one_le_of_one_le vd wd
  have a := mul_le_mul_of_nonneg_left mv (by positivity : (0:ℝ) ≤ 2^m)
  rw [pow_succ,Nat.mul_comm 3,pow_mul] at low
  linarith only [low.trans (large.trans total),a,pow_pos (by norm_num : (0:ℝ) < 2) m]

end Levels
end CutOverlaps.Dictionary.MetricCode
end

/-! One inverse square-root price supplies all the disagreement
and geometric costs, at every packet horizon. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Components
namespace Levels

open Transfer
open scoped Matrix
variable {A K R : Type*} [Fintype K]

open Rare Rare.Tree
variable {s : A → RatioMark K} {c : A → Space K} {E : Space K →ₗ[ℝ] (R → ℝ)}
    [MeasurableSpace A] {n ℓ m : ℕ} {Q : Cells (Path A)} {D : Set (Path A)}
    {price : Path A × Path A → ℝ}

def splits (s : A → RatioMark K) (c : A → Space K) (E : Space K →ₗ[ℝ] (R → ℝ))
    (n ℓ : ℕ) (Q : Cells (Path A)) (D : Set (Path A))
    (price : Path A × Path A → ℝ) :=
  ∀ x ∈ D, ∀ y ∈ D, Q.atPoint x ≠ Q.atPoint y →
    ∃ (i : R) (j : Option K), separation s c E n ℓ x y i j ≤ 1 ∧
      1 ≤ separation s c E n ℓ x y i j * price (x,y)^2

def far (s : A → RatioMark K) (c : A → Space K) (E : Space K →ₗ[ℝ] (R → ℝ))
    (n ℓ : ℕ) (a : ℝ) (x y : Path A) :=
  ∃ (i : R) (j : Option K), tolerance ((a+a)+(a+a)) < separation s c E n ℓ x y i j

theorem splits.pays (h : splits s c E n ℓ Q D price) (nn : ∀ p, 0 ≤ price p) (a : ℝ) :
    Rare.pays Q D a (far s c E n ℓ a) price := by
  intro x hx y hy diff close
  obtain ⟨i,j,_,low⟩ := h x hx y hy diff
  have bound : separation s c E n ℓ x y i j ≤ tolerance ((a+a)+(a+a)) :=
    le_of_not_gt fun lt => close ⟨i,j,lt⟩
  rw [Grid.tolerance_add (a+a)] at bound
  have one := low.trans (mul_le_mul_of_nonneg_right bound (sq_nonneg _))
  have pos := mul_nonneg (tolerance_pos (a+a)).le (nn (x,y))
  nlinarith only [one,pos]

theorem splits.detects (h : splits s c E n ℓ Q D price) (nn : ∀ p, 0 ≤ price p) :
    Tree.detects Q D price := by
  intro x hx y hy diff
  obtain ⟨i,j,high,low⟩ := h x hx y hy diff
  have one := low.trans (mul_le_of_le_one_left (sq_nonneg _) high)
  nlinarith only [one,nn (x,y)]

theorem splits.appears (h : splits s c E n ℓ Q D price) (nn : ∀ p, 0 ≤ price p)
    {x y : Path A} (hx : x ∈ D) (hy : y ∈ D) (diff : Q.atPoint x ≠ Q.atPoint y)
    (bound : price (x,y) ≤ (2:ℝ)^m) :
    Levels.appears s c E n (2*m) ℓ := by
  obtain ⟨i,j,high,low⟩ := h x hx y hy diff
  refine ⟨x,y,i,j,?_,high⟩
  have nonneg : 0 ≤ separation s c E n ℓ x y i j := by unfold separation; positivity
  rw [Nat.mul_comm 2,pow_mul,mul_comm (((2:ℝ)^m) ^ 2)]
  exact low.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (nn _) bound _) nonneg)

end Levels
end CutOverlaps.Dictionary.MetricCode
end

/-! A split is active only when two positive word atoms lie in
different children. This is enough for the exact entropy accounting. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Components
namespace Levels

open Transfer
open scoped Matrix
variable {A K R : Type*} [Fintype K]

open Rare
variable {s : A → RatioMark K} {c : A → Space K} {E : Space K →ₗ[ℝ] (R → ℝ)}
    [MeasurableSpace A] {n ℓ m : ℕ} {Q : Cells (Path A)} {D : Set (Path A)}
    {price : Path A × Path A → ℝ}

variable (μ : Measure (Path A)) [IsFiniteMeasure μ] {P W : Cells (Path A)}


def active (W Q : Cells (Path A)) (D : Set (Path A)) :=
  ∃ x ∈ D, ∃ y ∈ D, Q.atPoint x ≠ Q.atPoint y ∧
    0 < μ.real (W.atPoint x) ∧ 0 < μ.real (W.atPoint y)

def floorMass (W : Cells (Path A)) (m : ℕ) :=
  ∀ x, 0 < μ.real (W.atPoint x) → 1 ≤ (2:ℝ)^m * μ.real (W.atPoint x)

theorem active.visible (act : active μ W Q D) (hd : D ∈ P.parts)
    (child : Q.refines P) (word : W.refines Q) (low : floorMass μ W m)
    (split : splits s c E n ℓ Q D price) (small : μ.real D ≤ 1)
    (nn : ∀ p, 0 ≤ price p) (ok : Integrable price (μ.prod μ))
    (budget : pairPrice μ price D ≤ 2^m) :
    appears s c E n (2*(3*m+1)) ℓ := by
  obtain ⟨x,hx,y,hy,diff,px,py⟩ := act
  have sub (z : Path A) (hz : z ∈ D) : W.atPoint z ⊆ D := by
    rw [←P.eq_of_mem hd hz]
    exact word.trans child z
  obtain ⟨u,hu,v,hv,bound⟩ := cheap_pair μ (W.meas x) (W.meas y) (sub x hx) (sub y hy)
    (low x px) (low y py) small nn ok budget
  apply split.appears nn (sub _ hx hu) (sub _ hy hv) _ bound
  rw [Q.stable (word x hu),Q.stable (word y hv)]
  exact diff

variable [Fintype A] [Fintype R]

theorem polynomial_active {C : ℕ} (linear : m ≤ C*(n+1)) (small : μ.real Set.univ ≤ 1)
    (low : floorMass μ W m) {b : ℕ} (t : Rare.Tree (Path A) b)
    (I : Finset ℕ) (j : ℕ → ℕ) (unique : Set.InjOn j I)
    (charge : ℕ → Path A × Path A → ℝ) (word : ∀ i ∈ I, W.refines (t.R (i+1)))
    (nn : ∀ i ∈ I, ∀ p, 0 ≤ charge i p)
    (ok : ∀ i ∈ I, Integrable (charge i) (μ.prod μ))
    (budget : ∀ i ∈ I, ∀ D ∈ (t.R i).parts, pairPrice μ (charge i) D ≤ 2^m)
    (act : ∀ i ∈ I, ∃ D ∈ (t.R i).parts, active μ W (t.R (i+1)) D ∧
      splits s c E n (j i) (t.R (i+1)) D (charge i)) :
    I.card ≤ (n+3)^exponent A K R (6*C+2) := by
  have len : 2*(3*m+1) ≤ (6*C+2)*(n+1) := by nlinarith only [linear,Nat.zero_le n]
  apply split_times s c E len I j unique
  intro i hi
  obtain ⟨D,hd,a,h⟩ := act i hi
  exact active.visible μ a hd (t.nest i) (word i hi) low h
    ((measureReal_mono (Set.subset_univ _)).trans small) (nn i hi) (ok i hi) (budget i hi D hd)

end Levels
end CutOverlaps.Dictionary.MetricCode
end

/-! A split with at most one positive child in each parent has
zero entropy. Multiple null children do not force a selected level. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Components
namespace Levels

open Cells Set
variable {A : Type*} [MeasurableSpace A] (μ : Measure (Path A)) [IsFiniteMeasure μ]
    {P Q W : Cells (Path A)}

theorem inactive (h : Q.refines P)
    (quiet : ∀ D ∈ P.parts, ¬active μ W Q D) :
    entropy μ univ Q P = 0 := by
  rw [entropy,setIntegral_univ,←integral_zero (μ := μ) (G := ℝ)]
  refine integral_congr_ae ?_
  filter_upwards [Angles.live_ae μ W] with x hx
  have sub : P.atPoint x =ᵐ[μ] Q.atPoint x := by
    filter_upwards [Angles.live_ae μ W] with y hy
    apply propext
    refine ⟨fun mem => ?_,fun mem => h x mem⟩
    have same : Q.atPoint x = Q.atPoint y := by
      by_contra neq
      exact quiet _ (P.finite.mem_toFinset.mpr (mem_range_self _))
        ⟨x,P.mem x,y,mem,neq,hx,hy⟩
    rw [same]
    exact Q.mem y
  have e : μ.real (P.atPoint x) = μ.real (Q.atPoint x) := congrArg ENNReal.toReal (measure_congr sub)
  rw [score,Cells.pair_comm P,absorbed h,pointCost,pointCost,univ_inter,univ_inter,e,sub_self]

end Levels
end CutOverlaps.Dictionary.MetricCode
end

/-! Exponential lower bounds on positive word masses are available
after a measurable word restriction. This uses only the finite size
of the alphabet and is uniform in the source law. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Components
namespace Levels

open Cells
variable {A : Type*} [MeasurableSpace A] (μ : Measure (Path A)) [IsFiniteMeasure μ]

def retained (W : Cells (Path A)) (m : ℕ) :=
  {x | 1 ≤ (2:ℝ)^m * μ.real (W.atPoint x)}

omit [IsFiniteMeasure μ] in
theorem retained_meas (W : Cells (Path A)) (m : ℕ) :
    MeasurableSet (retained μ W m) := by
  apply Angles.cells_measurable W
  intro x hx y hy
  rw [retained,Set.mem_setOf_eq,W.stable hy]
  exact hx

omit [IsFiniteMeasure μ] in
theorem retained_read (W : Cells (Path A)) (m : ℕ) :
    W.refines (flag (retained μ W m) (retained_meas μ W m)) := by
  apply (Decision.flag_iff _).mpr
  intro x y hy
  simp only [retained,Set.mem_setOf_eq,W.stable hy]

omit [IsFiniteMeasure μ] in
theorem retained_floor (W : Cells (Path A)) (m : ℕ) :
    floorMass (μ.restrict (retained μ W m)) W m := by
  intro x live
  have eq : (μ.restrict (retained μ W m)).real (W.atPoint x) =
      μ.real (W.atPoint x ∩ retained μ W m) := by
    rw [Measure.real,Measure.restrict_apply (W.meas x)]; rfl
  rw [eq] at live ⊢
  obtain ⟨z,hz⟩ : (W.atPoint x ∩ retained μ W m).Nonempty := by
    by_contra! e
    rw [e,measureReal_empty] at live
    exact lt_irrefl _ live
  have good : x ∈ retained μ W m := by
    rw [retained,Set.mem_setOf_eq,←W.stable hz.1]
    exact hz.2
  have sub : W.atPoint x ⊆ retained μ W m := by
    intro y hy
    rw [retained,Set.mem_setOf_eq,W.stable hy]
    exact good
  rw [Set.inter_eq_left.mpr sub]
  exact good

theorem leakage (W : Cells (Path A)) (m : ℕ) :
    (2:ℝ)^m * μ.real (retained μ W m)ᶜ ≤ W.parts.card := by
  rw [←W.mass_sum μ (retained_meas μ W m).compl,Finset.mul_sum]
  have each (U : Set (Path A)) (hu : U ∈ W.parts) :
      (2:ℝ)^m * μ.real ((retained μ W m)ᶜ ∩ U) ≤ 1 := by
    rcases ((retained μ W m)ᶜ ∩ U).eq_empty_or_nonempty with z|⟨x,hx⟩
    · rw [z,measureReal_empty,mul_zero]; exact zero_le_one
    have cheap : (2:ℝ)^m * μ.real (W.atPoint x) < 1 := lt_of_not_ge hx.1
    rw [W.eq_of_mem hu hx.2] at cheap
    exact (mul_le_mul_of_nonneg_left (measureReal_mono Set.inter_subset_right)
      (by positivity)).trans cheap.le
  simpa only [Finset.sum_const,nsmul_eq_mul,mul_one] using Finset.sum_le_sum each

variable [MeasurableSingletonClass A] [Fintype A]

theorem word_count (n : ℕ) : (words A n).parts.card ≤ (Fintype.card A)^n := by
  have sub : (words A n).parts ⊆ Finset.univ.image (wordEvent (A := A) (b := n)) := by
    intro U hu
    obtain ⟨x,hx⟩ := (words A n).represented hu
    exact Finset.mem_image.mpr ⟨block 0 n x,Finset.mem_univ _,hx⟩
  have h := (Finset.card_le_card sub).trans Finset.card_image_le
  simpa only [Finset.card_univ,Word,Fintype.card_fun,Fintype.card_fin] using h

theorem word_leakage (n : ℕ) :
    (2:ℝ)^n * μ.real (retained μ (words A n) ((Fintype.card A+1)*n))ᶜ ≤ 1 := by
  have cap : ((words A n).parts.card:ℝ) ≤ 2^(Fintype.card A*n) := by
    rw [pow_mul]
    exact_mod_cast (word_count (A := A) n).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le n)
  have h := (leakage μ (words A n) ((Fintype.card A+1)*n)).trans cap
  rw [Nat.add_mul,one_mul,pow_add,mul_assoc] at h
  rw [Nat.add_mul,one_mul]
  exact le_of_mul_le_mul_left (h.trans_eq (mul_one _).symm)
    (by positivity : (0:ℝ) < 2^(Fintype.card A*n))

end Levels
end CutOverlaps.Dictionary.MetricCode
end

/-! The geometric assumptions needed for the moving entropy bound.
A fixed matrix readout, an inverse square-root charge and packets
at logarithmic horizons suffice. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Components
namespace Levels

open Transfer Rare

variable {A K R : Type*} [Fintype K] [Fintype A] [Fintype R] [MeasurableSpace A]
    {s : A → RatioMark K} {c : A → Space K} {E : Space K →ₗ[ℝ] (R → ℝ)}
    (μ : Measure (Path A)) [IsFiniteMeasure μ] {W O : Cells (Path A)} {n b C M d : ℕ}
    (t : Tree (Path A) b) {I : Finset ℕ} {j : ℕ → ℕ} {price : ℕ → Path A × Path A → ℝ}
    {κ r : ℝ}


def order (A K R : Type*) [Fintype A] [Fintype K] [Fintype R] (C : ℕ) :=
  exponent A K R (6*C+2)

def window (D M n : ℕ) :=
  (M:ℝ) * ((2*D + 1) * (1 + Grid.symbolBits (n+3)))

structure Setup (s : A → RatioMark K) (c : A → Space K) (E : Space K →ₗ[ℝ] (R → ℝ))
    (W : Cells (Path A)) (n C d : ℕ) (I : Finset ℕ) (j : ℕ → ℕ)
    (price : ℕ → Path A × Path A → ℝ) : Prop where
  small : μ.real Set.univ ≤ 1
  mass : floorMass μ W (C*(n+1))
  selected : I ⊆ Finset.range d
  unique : Set.InjOn j I
  word : ∀ i, W.refines (t.R i)
  honest : t.honest μ
  padded : ∀ k, d ≤ k → t.R (k+1) = t.R k
  nonnegative : ∀ i ∈ I, ∀ p, 0 ≤ price i p
  integrable : ∀ i ∈ I, Integrable (price i) (μ.prod μ)
  total : t.price μ I price ≤ 2^(C*(n+1))
  active : ∀ i ∈ I, ∃ D ∈ (t.R i).parts, Levels.active μ W (t.R (i+1)) D
  separation : ∀ i ∈ I, ∀ D ∈ (t.R i).parts, splits s c E n (j i) (t.R (i+1)) D (price i)

omit [Fintype A] [Fintype R] [IsFiniteMeasure μ] in
theorem Setup.parent_bound (u : Setup μ t s c E W n C d I j price) {i : ℕ} (hi : i ∈ I)
    {D : Set (Path A)} (hd : D ∈ (t.R i).parts) :
    pairPrice μ (price i) D ≤ 2^(C*(n+1)) := by
  have nonneg (k) (hk : k ∈ I) (B : Set (Path A)) : 0 ≤ pairPrice μ (price k) B :=
    pairPrice_nn μ (u.nonnegative k hk) B
  refine (Finset.single_le_sum (f := pairPrice μ (price i))
    (fun B _ => nonneg i hi B) hd).trans ?_
  exact (Finset.single_le_sum (f := fun k => ∑ B ∈ (t.R k).parts, pairPrice μ (price k) B)
    (fun k hk => Finset.sum_nonneg fun B _ => nonneg k hk B) hi).trans u.total

theorem Setup.polynomial (u : Setup μ t s c E W n C d I j price) :
    I.card ≤ (n+3)^order A K R C := by
  apply polynomial_active (s := s) (c := c) (E := E) (n := n) μ le_rfl u.small u.mass
    t I j u.unique price (fun i _ => u.word (i+1)) u.nonnegative u.integrable
    (fun _ hi _ hd => u.parent_bound μ t hi hd)
  intro i hi
  obtain ⟨D,hd,a⟩ := u.active i hi
  exact ⟨D,hd,a,u.separation i hi D hd⟩

end Levels
end CutOverlaps.Dictionary.MetricCode
end

/-! Moving entropy from the geometric setup. The logarithmic cutoff
is explicit and follows from the active split count. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Components
namespace Levels

open Transfer Rare Cells

variable {A K R : Type*} [Fintype K] [Fintype A] [Fintype R] [MeasurableSpace A]
    {s : A → RatioMark K} {c : A → Space K} {E : Space K →ₗ[ℝ] (R → ℝ)}
    (μ : Measure (Path A)) [IsFiniteMeasure μ] {W O : Cells (Path A)} {n b C M d : ℕ}
    (t : Tree (Path A) b) {I : Finset ℕ} {j : ℕ → ℕ} {price : ℕ → Path A × Path A → ℝ}
    {κ r : ℝ}


/- Geometric tests are only required at the logarithmic lengths
where both permitted future refinement and tail screening are used. -/
def tests (s : A → RatioMark K) (c : A → Space K) (E : Space K →ₗ[ℝ] (R → ℝ))
    (W O : Cells (Path A)) (n C M : ℕ) (κ r : ℝ) (I : Finset ℕ) (j : ℕ → ℕ) :=
  ∀ i ∈ I, ∀ L : ℕ, Even L → M * r < L → L ≤ window (order A K R C) M n →
    ∀ D ∈ (t.R i).parts, 0 < μ.real D → ∃ near : Path A → Path A → Prop,
      (∀ x ∈ D, ∀ y ∈ (t.R (i+L)).atPoint x, near x y) ∧
      packets μ W O D (κ * L) near (far s c E n (j i) (κ * L))

omit [IsFiniteMeasure μ] in
theorem Setup.plan (u : Setup μ t s c E W n C d I j price)
    (pos : 0 < κ) (hm : 0 < M) (even : Even M) (many : 16 ≤ κ * M) (hr : 32 ≤ r)
    (test : tests μ t s c E W O n C M κ r I j) :
    t.Schedule μ W O I d M κ r (cutoff (order A K R C) n) price := by
  refine ⟨pos,hm,many,hr,u.selected,u.honest,u.padded,u.nonnegative,u.integrable,
    fun i hi D hd => (u.separation i hi D hd).detects (u.nonnegative i hi),?_⟩
  intro i hi v high cap D hd live
  have length : (M:ℝ) * r < (M*v : ℕ) := by
    rw [Nat.cast_mul]
    exact mul_lt_mul_of_pos_left high (Nat.cast_pos.mpr hm)
  have small : ((M*v : ℕ):ℝ) ≤ window (order A K R C) M n := by
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr cap).trans (cutoff_size _ _))
      (Nat.cast_nonneg _)
  obtain ⟨near,mesh,hit⟩ := test i hi (M*v) (even.mul_right _) length small D hd live
  exact ⟨u.word _,near,_,mesh,hit,(u.separation i hi D hd).pays (u.nonnegative i hi) _⟩


theorem Setup.expense (u : Setup μ t s c E W n C d I j price)
    (M : ℕ) (κ r : ℝ) :
    t.expense μ I d M κ r (cutoff (order A K R C) n) price ≤
      Tree.weight b M κ r * (t.costAt μ (Finset.range d \ I) + 2 * t.price μ I price) +
      b * (2 / Real.log 2) + (Real.log 2)⁻¹ * b * t.price μ I price := by
  have nn : 0 ≤ (b:ℝ) * (2 / Real.log 2) :=
    mul_nonneg (Nat.cast_nonneg _) (div_nonneg (by norm_num) log_two_pos.le)
  rw [Tree.expense]
  refine add_le_add (add_le_add le_rfl ?_) le_rfl
  rw [mul_assoc]
  apply mul_le_of_le_one_right nn
  exact (mul_le_mul_of_nonneg_right (cutoff_tail (u.polynomial μ t))
    measureReal_nonneg).trans (by rw [one_mul]; exact u.small)

end Levels
end CutOverlaps.Dictionary.MetricCode
end

/-! Direct trial in the finite-alphabet similarity setting. The
geometric setup uses a fixed coordinate readout. The tests need
only even logarithmic lengths. The three outstanding sublinear
costs are the initial record, the fixed steps and the price sum. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells


variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    (r : ClockRange s) (norm : Layout.normalized s c)

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A)


open Levels Rare

theorem geometric_trial {V : Plane K} {g : ℕ → ℕ} {D : ℝ} {n : ℕ}
    {keep μ : Measure (Path A)} [IsFiniteMeasure keep] [IsFiniteMeasure μ]
    (sub : keep ≤ p.law) (cover : covers (words A n) keep μ)
    (density : Dominates p.law μ D)
    {O : Cells (Path A)} (capture : ∃ R, (((sourcePoint r (normalized norm V)).read R).pair
      (gap A n (g n))).refines O)
    {b C : ℕ} {t : Rare.Tree (Path A) b} {I : Finset ℕ} {d M : ℕ} {κ low : ℝ}
    {price : ℕ → Path A × Path A → ℝ} {j : ℕ → ℕ}
    {J R : Type*} [Fintype J] [Fintype R]
    {a : A → RatioMark J} {v : A → Space J} {E : Space J →ₗ[ℝ] (R → ℝ)}
    (setup : Setup μ t a v E (words A n) n C d I j price)
    (pos : 0 < κ) (hm : 0 < M) (even : Even M) (many : 16 ≤ κ * M) (hr : 32 ≤ low)
    (test : tests μ t a v E (words A n) O n C M κ low I j)
    (fine : (t.R 0).refines (Natural.word s (offsets c V) n))
    (solved : (t.R d).refines (productLabel (induced s c V) n)) :
    ∃ q : Trial r norm p V g D (1/32) n,
      q.initialCost = entropy μ univ (t.R 0) (Natural.word s (offsets c V) n) ∧
      q.rejected ≤ 1/32 * ((1 + Tree.weight b M κ low) * t.costAt μ (Finset.range d \ I) +
        (2 * Tree.weight b M κ low + (Real.log 2)⁻¹ * b) * t.price μ I price +
        b * (2 / Real.log 2)) ∧
      q.lost = (p.law - keep).real univ * (Real.log (Fintype.card A) / Real.log 2) := by
  have plan := setup.plan μ t pos hm even many hr test
  obtain ⟨q,initial,fee,lost⟩ := moving_trial r norm p sub cover density capture plan
    (setup.word 0) fine (setup.word d) solved
  refine ⟨q,initial,?_,lost⟩
  linarith only [fee,setup.expense μ t M κ low]

end CutOverlaps.Dictionary.MetricCode
end
