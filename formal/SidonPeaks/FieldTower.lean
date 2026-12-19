import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Data.Nat.GCD.Basic

/-! Fields in one characteristic-p algebraic closure, with the intersection
and containment laws used in the two-stage Sidon construction. -/

noncomputable section
open Polynomial

namespace SidonPeaks.FieldTower

variable (p : ℕ) [Fact p.Prime]
variable (E : Type*) [Field E] [CharP E p]

/-- The fixed field of the n-th Frobenius, with no choice of embeddings. -/
def fixed (n : ℕ) : Subfield E where
  carrier := {x | x ^ p ^ n = x}
  mul_mem' := by simp only [Set.mem_setOf_eq, mul_pow]; intro x y hx hy; rw [hx, hy]
  one_mem' := one_pow _
  zero_mem' := by
    have h : p ^ n ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
    exact zero_pow h
  add_mem' := by
    intro x y hx hy
    change (x+y) ^ p ^ n = x+y
    rw [add_pow_char_pow, hx, hy]
  neg_mem' := by
    intro x hx
    change (-x) ^ p ^ n = -x
    rw [neg_pow, hx, neg_one_pow_char_pow, neg_one_mul]
  inv_mem' := by
    intro x hx
    change x⁻¹ ^ p ^ n = x⁻¹
    rw [inv_pow, hx]

@[simp] theorem mem_fixed {n : ℕ} {x : E} : x ∈ fixed p E n ↔ x ^ p ^ n = x := Iff.rfl

theorem fixed_mono {m n : ℕ} (h : m ∣ n) : fixed p E m ≤ fixed p E n := by
  obtain ⟨a,rfl⟩ := h
  intro x hx
  simp only [mem_fixed] at hx ⊢
  induction a with
  | zero => simp
  | succ a ha => rw [Nat.mul_succ,pow_add,pow_mul,ha,hx]

theorem inf_fixed (m n : ℕ) : fixed p E m ⊓ fixed p E n = fixed p E (m.gcd n) := by
  apply le_antisymm
  · intro x hx
    simp only [Subfield.mem_inf,mem_fixed] at hx
    by_cases hz : x=0
    · rw [hz]
      exact (fixed p E _).zero_mem
    let a : Eˣ := Units.mk0 x hz
    have hp : 0 < p := (Fact.out : p.Prime).pos
    have link (i : ℕ) : x ^ p ^ i = x ↔ orderOf a ∣ p ^ i - 1 := by
      rw [orderOf_dvd_iff_pow_eq_one]
      have pow_pos' : 0 < p^i := pow_pos hp _
      have he : p^i = (p^i-1) + 1 := by omega
      rw [he, pow_succ]
      change x^(p^i-1)*x = x ↔ a^(p^i-1) = 1
      constructor
      · intro e
        apply Units.ext
        simp only [Units.val_pow_eq_pow_val,Units.val_one]
        apply mul_right_cancel₀ hz
        simpa [a] using e
      · intro e
        have h' := congrArg Units.val e
        simp only [Units.val_pow_eq_pow_val,Units.val_one] at h'
        change x^(p^i-1) = 1 at h'
        rw [h',one_mul]
    apply (mem_fixed (p:=p) (E:=E)).2
    apply (link _).2
    rw [←Nat.pow_sub_one_gcd_pow_sub_one]
    exact Nat.dvd_gcd ((link _).1 hx.1) ((link _).1 hx.2)
  · exact le_inf (fixed_mono _ _ (Nat.gcd_dvd_left _ _)) (fixed_mono _ _ (Nat.gcd_dvd_right _ _))

theorem card_fixed [IsAlgClosed E] {n : ℕ} (hn : n ≠ 0) :
    Nat.card (fixed p E n) = p^n := by
  let pol : E[X] := X^(p^n)-X
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hne : pol ≠ 0 := FiniteField.X_pow_card_pow_sub_X_ne_zero _ hn hp
  have hh : ∀ x : E, x ∈ fixed p E n ↔ x ∈ pol.rootSet E := by
    intro x
    simp only [mem_fixed, mem_rootSet_of_ne hne, pol, map_sub, aeval_X_pow, aeval_X, sub_eq_zero]
  let equiv : fixed p E n ≃ pol.rootSet E := Equiv.subtypeEquivRight hh
  rw [Nat.card_congr equiv, Nat.card_eq_fintype_card]
  have hsep : pol.Separable := galois_poly_separable p _ (dvd_pow (dvd_refl p) hn)
  rw [card_rootSet_eq_natDegree (K := E) hsep (IsAlgClosed.splits_domain pol)]
  exact FiniteField.X_pow_card_pow_sub_X_natDegree_eq _ hn hp

/-- Nonzero elements of a subfield, as a subgroup of the ambient units. -/
def unitGroup (S : Subfield E) : Subgroup Eˣ where
  carrier := {x | x.val ∈ S}
  one_mem' := S.one_mem
  mul_mem' := fun hx hy => S.mul_mem hx hy
  inv_mem' := by
    intro x hx
    change (x⁻¹ : Eˣ).val ∈ S
    simpa using S.inv_mem (show x.val ∈ S from hx)

theorem unit_mono {S T : Subfield E} (h : S ≤ T) : unitGroup E S ≤ unitGroup E T :=
  fun _ hx => h hx

theorem unit_inf (S T : Subfield E) :
    unitGroup E S ⊓ unitGroup E T = unitGroup E (S ⊓ T) := by
  ext x; rfl

private def unitEquiv (S : Subfield E) : unitGroup E S ≃ Sˣ where
  toFun a := Units.mk0 ⟨a.val.val,a.property⟩ (fun h => a.val.ne_zero (congrArg Subtype.val h))
  invFun a := ⟨Units.map S.subtype.toMonoidHom a, a.val.property⟩
  left_inv _ := Subtype.ext (Units.ext rfl)
  right_inv _ := Units.ext (Subtype.ext rfl)

theorem card_units_fixed [IsAlgClosed E] {n : ℕ} (hn : n ≠ 0) :
    Nat.card (unitGroup E (fixed p E n)) = p^n-1 := by
  rw [Nat.card_congr (unitEquiv E _), Nat.card_units, card_fixed _ _ hn]

theorem finite_units_fixed [IsAlgClosed E] {n : ℕ} (hn : n ≠ 0) :
    Finite (unitGroup E (fixed p E n)) := by
  have h : 1 < p^n := Nat.one_lt_pow hn (Fact.out : p.Prime).one_lt
  exact (Nat.card_pos_iff.mp (card_units_fixed p E hn ▸ Nat.sub_pos_of_lt h)).2

private theorem card_sup_eq_lcm {U V : Subgroup Eˣ} [Finite (U ⊔ V : Subgroup Eˣ)]
    [Finite U] [Finite V] :
    Nat.card (U ⊔ V : Subgroup Eˣ) = (Nat.card U).lcm (Nat.card V) := by
  apply Nat.dvd_antisymm
  · rw [←IsCyclic.exponent_eq_card]
    apply Monoid.exponent_dvd_of_forall_pow_eq_one
    intro g
    obtain ⟨u,hu,v,hv,e⟩ := Subgroup.mem_sup.mp g.property
    apply Subtype.ext
    simp only [Subgroup.coe_pow,OneMemClass.coe_one,←e,mul_pow]
    have up : u ^ Nat.card U = 1 := congrArg Subtype.val (pow_card_eq_one' (x := (⟨u,hu⟩ : U)))
    have vp : v ^ Nat.card V = 1 := congrArg Subtype.val (pow_card_eq_one' (x := (⟨v,hv⟩ : V)))
    have tu := (orderOf_dvd_of_pow_eq_one up).trans (Nat.dvd_lcm_left (Nat.card U) (Nat.card V))
    have tv := (orderOf_dvd_of_pow_eq_one vp).trans (Nat.dvd_lcm_right (Nat.card U) (Nat.card V))
    rw [orderOf_dvd_iff_pow_eq_one.mp tu,orderOf_dvd_iff_pow_eq_one.mp tv,one_mul]
  · exact Nat.lcm_dvd (Subgroup.card_dvd_of_le le_sup_left) (Subgroup.card_dvd_of_le le_sup_right)

/-- The concrete tower stage. Here p^n is the paper's Q. -/
theorem stage [IsAlgClosed E] {n : ℕ} (hn : n ≠ 0) :
    fixed p E (6*n) ⊓ fixed p E (4*n) = fixed p E (2*n) ∧
    fixed p E (3*n) ⊓ fixed p E (2*n) = fixed p E n ∧
    unitGroup E (fixed p E (6*n)) ⊔ unitGroup E (fixed p E (4*n))
       ≤ unitGroup E (fixed p E (12*n)) ∧
    Nat.card (unitGroup E (fixed p E (6*n))) = (p^n)^6-1 ∧
    Nat.card (unitGroup E (fixed p E (6*n)) ⊔ unitGroup E (fixed p E (4*n)) : Subgroup Eˣ) =
      ((p^n)^6-1)*((p^n)^2+1) := by
  let E₆ := unitGroup E (fixed p E (6*n))
  let E₄ := unitGroup E (fixed p E (4*n))
  let E₁₂ := unitGroup E (fixed p E (12*n))
  have h₆ : E₆ ≤ E₁₂ := unit_mono E (fixed_mono p E ⟨2,by ring⟩)
  have h₄ : E₄ ≤ E₁₂ := unit_mono E (fixed_mono p E ⟨3,by ring⟩)
  have h : E₆ ⊔ E₄ ≤ E₁₂ := sup_le h₆ h₄
  haveI : Finite E₆ := finite_units_fixed p E (by positivity)
  haveI : Finite E₄ := finite_units_fixed p E (by positivity)
  haveI : Finite E₁₂ := finite_units_fixed p E (by positivity)
  haveI : Finite (E₆ ⊔ E₄ : Subgroup Eˣ) :=
    Finite.of_injective (Subgroup.inclusion h) (Subgroup.inclusion_injective h)
  refine ⟨?_,?_,h,?_,?_⟩
  · rw [inf_fixed,Nat.gcd_mul_right]; norm_num
  · rw [inf_fixed,Nat.gcd_mul_right]; norm_num
  · rw [card_units_fixed p E (by positivity),mul_comm 6,pow_mul]
  · change Nat.card (E₆ ⊔ E₄ : Subgroup Eˣ) = _
    rw [card_sup_eq_lcm]
    have ch6 : Nat.card E₆ = p^(6*n)-1 := card_units_fixed p E (by positivity)
    have ch4 : Nat.card E₄ = p^(4*n)-1 := card_units_fixed p E (by positivity)
    rw [ch6,ch4,mul_comm 6 n,mul_comm 4 n,pow_mul,pow_mul]
    let Q := p^n
    change (Q^6-1).lcm (Q^4-1) = (Q^6-1)*(Q^2+1)
    have hp : 1<Q := Nat.one_lt_pow hn (Fact.out : p.Prime).one_lt
    have g : (Q^6-1).gcd (Q^4-1) = Q^2-1 := by
      rw [Nat.pow_sub_one_gcd_pow_sub_one]
      norm_num
    have factor : Q^4-1 = (Q^2-1)*(Q^2+1) := by
      rw [Nat.sub_mul,one_mul,Nat.mul_add,mul_one,←pow_add,show 2+2=4 by decide]
      omega
    apply Nat.mul_left_cancel (Nat.sub_pos_of_lt (Nat.one_lt_pow (by decide : 2 ≠ 0) hp))
    calc
      _ = (Q^6-1)*(Q^4-1) := by
        have eq := Nat.gcd_mul_lcm (Q^6-1) (Q^4-1)
        rw [g] at eq
        exact eq
      _ = _ := by rw [factor]; exact mul_left_comm _ _ _

end SidonPeaks.FieldTower

namespace SidonPeaks.FieldTower

variable (p : ℕ) [Fact p.Prime]
variable (E : Type*) [Field E] [CharP E p]

/-- Stage i uses Q = (p^e)^(2^i). -/
def stageDegree (e i : ℕ) : ℕ := e * 2^i

def oddGroup (e i : ℕ) : Subgroup Eˣ :=
  unitGroup E (fixed p E (6*stageDegree e i))

def evenGroup (e i : ℕ) : Subgroup Eˣ :=
  oddGroup p E e i ⊔ unitGroup E (fixed p E (4*stageDegree e i))

/-- The finite cyclic chain whose orders are d_(2i+1) and d_(2i+2).
The result supplies the ambient groups, not the Sidon layers. -/
theorem alternating_chain [IsAlgClosed E] {e : ℕ} (he : e ≠ 0) (i : ℕ) :
    oddGroup p E e i ≤ evenGroup p E e i ∧
    evenGroup p E e i ≤ oddGroup p E e (i+1) ∧
    IsCyclic (oddGroup p E e i) ∧ IsCyclic (evenGroup p E e i) ∧
    Nat.card (oddGroup p E e i) = ((p^e)^(2^i))^6-1 ∧
    Nat.card (evenGroup p E e i) = (((p^e)^(2^i))^6-1)*(((p^e)^(2^i))^2+1) := by
  have hd : stageDegree e i ≠ 0 := mul_ne_zero he (by positivity)
  have hn : 6 * stageDegree e (i+1) = 12 * stageDegree e i := by
    simp only [stageDegree,pow_succ]
    ring
  obtain ⟨_,_,hs,h₁,h₂⟩ := stage p E hd
  have odd_le_even : oddGroup p E e i ≤ evenGroup p E e i := le_sup_left
  have even_le_odd' : evenGroup p E e i ≤ oddGroup p E e (i+1) := by
    unfold oddGroup
    rw [hn]
    exact hs
  haveI : Finite (oddGroup p E e i) := finite_units_fixed p E (mul_ne_zero (by decide) hd)
  haveI : Finite (oddGroup p E e (i+1)) := by
    unfold oddGroup
    rw [hn]
    exact finite_units_fixed p E (mul_ne_zero (by decide) hd)
  haveI : Finite (evenGroup p E e i) :=
    Finite.of_injective (Subgroup.inclusion even_le_odd') (Subgroup.inclusion_injective even_le_odd')
  refine ⟨odd_le_even,even_le_odd',inferInstance,inferInstance,?_,?_⟩
  · simpa only [oddGroup,stageDegree,pow_mul] using h₁
  · simpa only [oddGroup,evenGroup,stageDegree,pow_mul] using h₂

end SidonPeaks.FieldTower

namespace SidonPeaks.FieldTower

variable (p : ℕ) [Fact p.Prime]
variable (E : Type*) [Field E] [CharP E p]

abbrev fixedAlgebra (m r : ℕ) : Algebra (fixed p E m) (fixed p E (m*r)) :=
  (Subfield.inclusion (fixed_mono p E (dvd_mul_right m r))).toAlgebra

lemma finite_fixed [IsAlgClosed E] {n : ℕ} (hn : n ≠ 0) : Finite (fixed p E n) :=
  (Nat.card_pos_iff.mp (card_fixed p E hn ▸ pow_pos (Fact.out : p.Prime).pos n)).2

theorem fixed_finrank [IsAlgClosed E] {m r : ℕ} (hm : m ≠ 0) (hr : r ≠ 0) :
    letI := fixedAlgebra p E m r
    Module.finrank (fixed p E m) (fixed p E (m*r)) = r := by
  letI := fixedAlgebra p E m r
  letI : Finite (fixed p E (m*r)) := finite_fixed p E (mul_ne_zero hm hr)
  have h := Module.natCard_eq_pow_finrank (K := fixed p E m) (V := fixed p E (m*r))
  rw [card_fixed p E hm,card_fixed p E (mul_ne_zero hm hr),pow_mul] at h
  exact (Nat.pow_right_injective (Nat.one_lt_pow hm (Fact.out : p.Prime).one_lt) h).symm

/-- In the prime extensions used for the line and two evaluations, every
element outside the base has the prescribed minimal polynomial degree. -/
theorem degree_in_prime_stage [IsAlgClosed E] {m r : ℕ} (hm : m ≠ 0) (hr : r.Prime)
    (x : fixed p E (m*r)) (hx : x.val ∉ fixed p E m) :
    letI := fixedAlgebra p E m r
    (minpoly (fixed p E m) x).natDegree = r := by
  letI := fixedAlgebra p E m r
  letI : Finite (fixed p E (m*r)) := finite_fixed p E (mul_ne_zero hm hr.ne_zero)
  have hi := IsIntegral.of_finite (fixed p E m) x
  have h := minpoly.degree_dvd hi
  change (minpoly (fixed p E m) x).natDegree ∣ Module.finrank (fixed p E m) (fixed p E (m*r)) at h
  rw [fixed_finrank p E hm hr.ne_zero] at h
  rcases (Nat.dvd_prime hr).mp h with hd|hd
  · exfalso
    obtain ⟨y,hy⟩ := minpoly.natDegree_eq_one_iff.mp hd
    have e := congrArg Subtype.val hy
    change y.val = x.val at e
    exact hx (e ▸ y.property)
  · exact hd

/-- Existence of a generator of full degree at every such stage. -/
theorem exists_degree_in_prime_stage [IsAlgClosed E] {m r : ℕ} (hm : m ≠ 0) (hr : r.Prime) :
    letI := fixedAlgebra p E m r
    ∃ x : fixed p E (m*r), x.val ∉ fixed p E m ∧ (minpoly (fixed p E m) x).natDegree = r := by
  letI := fixedAlgebra p E m r
  have hlt : Nat.card (fixed p E m) < Nat.card (fixed p E (m*r)) := by
    rw [card_fixed p E hm,card_fixed p E (mul_ne_zero hm hr.ne_zero)]
    exact Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt (by
      have h := Nat.mul_lt_mul_of_pos_left hr.one_lt (Nat.pos_of_ne_zero hm)
      simpa only [mul_one] using h)
  by_contra! h
  have hs : fixed p E (m*r) ≤ fixed p E m := by
    intro a ha
    by_contra hn
    exact h ⟨a,ha⟩ hn (degree_in_prime_stage p E hm hr ⟨a,ha⟩ hn)
  have he := hs.antisymm (fixed_mono p E (dvd_mul_right m r))
  rw [he] at hlt
  exact (Nat.lt_irrefl _) hlt

end SidonPeaks.FieldTower
