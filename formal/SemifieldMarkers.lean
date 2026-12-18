import SemifieldMarkers.Sharp
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.FieldTheory.ChevalleyWarning
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
Algebraic steps for common differences of filtered semifield graphs:
irreducibility on the direction space (including the finite-field input)
cancellation in the leading coefficients of the two inverses, masked
diagonal slice rank, and the matched midpoint calculation.
-/

namespace SemifieldMarkers

open MvPolynomial

variable {σ k : Type*} [Field k]

/-- A nonconstant divisor of a nonzero homogeneous polynomial
vanishes at the origin. Use a minimal monomial of the other factor. -/
theorem vanishes_at_origin {A B : MvPolynomial σ k} {n : ℕ}
    (hh : IsHomogeneous (A*B) n) (hn : A*B ≠ 0) (ha : ¬IsUnit A) :
    eval 0 A = 0 := by
  classical
  rw [eval_zero, constantCoeff_eq]
  by_contra h0
  obtain ⟨an,bn⟩ := mul_ne_zero_iff.mp hn
  have da : A.totalDegree ≠ 0 := by
    intro e
    apply ha
    rw [totalDegree_eq_zero_iff_eq_C.mp e]
    exact (isUnit_iff_ne_zero.mpr h0).map C
  obtain ⟨d,hd,hle⟩ := Finset.exists_minimal (support_nonempty.mpr bn)
  have de : coeff d (A*B) = coeff 0 A * coeff d B := by
    rw [coeff_mul,Finset.sum_eq_single (0,d)]
    · rintro ⟨i,j⟩ hij hne
      change coeff i A * coeff j B = 0
      suffices coeff j B = 0 by simp [this]
      by_contra hj
      have h : i + j = d := Finset.mem_antidiagonal.mp hij
      have hle' : j ≤ d := by rw [← h]; exact le_add_self
      have jd : j = d := le_antisymm hle' (hle (mem_support_iff.mpr hj) hle')
      subst j
      have iz : i = 0 := add_right_cancel (h.trans (zero_add d).symm)
      exact hne (by simp [iz])
    · simp
  have hnz : coeff d (A*B) ≠ 0 := de.symm ▸ mul_ne_zero h0 (mem_support_iff.mp hd)
  have en : d.degree = n := by rw [Finsupp.degree_eq_weight_one]; exact hh hnz
  have ed : d.degree ≤ B.totalDegree := le_totalDegree hd
  have eqn := hh.totalDegree hn
  rw [totalDegree_mul_of_isDomain an bn] at eqn
  omega

variable [Fintype k] [Fintype σ]

/-- A homogeneous form whose only rational zero is the origin is
prime over the ground field if its degree is less than twice the
number of variables. No absolute irreducibility is asserted. -/
theorem anisotropic_prime {D : MvPolynomial σ k} {n : ℕ}
    (hh : IsHomogeneous D n) (hn : D ≠ 0)
    (he : ∀ x : σ → k, eval x D = 0 ↔ x = 0)
    (hr : n < 2 * Fintype.card σ) : Prime D := by
  classical
  have bound (A B : MvPolynomial σ k) (eq : D = A * B) (ha : ¬IsUnit A) :
      Fintype.card σ ≤ A.totalDegree := by
    by_contra! hdeg
    have h0 : eval 0 A = 0 := vanishes_at_origin (eq ▸ hh) (eq ▸ hn) ha
    have hcard : Fintype.card {x : σ → k // eval x A = 0} = 1 := by
      refine Fintype.card_eq_one_iff.mpr ⟨⟨0,h0⟩, ?_⟩
      rintro ⟨x,hx⟩
      apply Subtype.ext
      change x = 0
      exact (he x).mp (by rw [eq,map_mul,hx,zero_mul])
    have hp := char_dvd_card_solutions (ringChar k) hdeg
    rw [hcard] at hp
    exact (CharP.char_is_prime k (ringChar k)).not_dvd_one hp
  apply Irreducible.prime
  refine irreducible_iff.mpr ⟨?_, ?_⟩
  · intro hu
    have h := (he 0).mpr rfl
    exact isUnit_iff_ne_zero.mp (hu.map (eval 0)) h
  · intro A B eq
    by_contra! h
    have da := bound A B eq h.1
    have db := bound B A (eq.trans (mul_comm _ _)) h.2
    have t := hh.totalDegree hn
    rw [eq] at hn t
    obtain ⟨an,bn⟩ := mul_ne_zero_iff.mp hn
    rw [totalDegree_mul_of_isDomain an bn] at t
    omega

omit [Fintype k] [Fintype σ] in
theorem totalDegree_power {D : MvPolynomial σ k} (nz : D ≠ 0) (j : ℕ) :
    (D^j).totalDegree = j * D.totalDegree := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,totalDegree_mul_of_isDomain (pow_ne_zero _ nz) nz, ih, Nat.succ_mul]

/-- The common coefficient in two degree-minus-j expressions is zero:
both the determinant from the smaller product and any nonzero maximal
minor in the rectangular argument have degree less than n. -/
theorem cancel_numerator {D E R S : MvPolynomial σ k} {n j : ℕ}
    (hh : IsHomogeneous D n) (hn : D ≠ 0)
    (he : ∀ x : σ → k, eval x D = 0 ↔ x = 0)
    (hr : n < 2 * Fintype.card σ)
    (en : E ≠ 0) (de : E.totalDegree < n)
    (dr : R.totalDegree < j * n) (eq : E^j * R = D^j * S) :
    R = 0 := by
  have hp := anisotropic_prime hh hn he hr
  have hnd : ¬ D ∣ E^j := by
    intro h
    have hle := totalDegree_le_of_dvd_of_isDomain (hp.dvd_of_dvd_pow h) en
    rw [hh.totalDegree hn] at hle
    exact de.not_ge hle
  by_contra rn
  have dv : D ^ j ∣ R := hp.pow_dvd_of_dvd_mul_left j hnd ⟨S, eq⟩
  have hle := totalDegree_le_of_dvd_of_isDomain dv rn
  rw [totalDegree_power hn, hh.totalDegree hn] at hle
  exact dr.not_ge hle


/-- A specified three-way slice decomposition of the diagonal. -/
def Diagonal (K : Type*) [Field K] (S A B C : Type)
    [Fintype A] [Fintype B] [Fintype C] [DecidableEq S] : Prop :=
  ∃ (f : A → S → K) (F : A → S → S → K)
    (g : B → S → K) (G : B → S → S → K)
    (h : C → S → K) (H : C → S → S → K),
    ∀ x y z : S, (if x = y ∧ x = z then 1 else 0 : K) =
      (∑ i, f i x * F i y z) + (∑ j, g j y * G j z x) + (∑ l, h l z * H l x y)

namespace Diagonal

variable {K : Type*} [Field K] {S A B C : Type}
    [Fintype A] [Fintype B] [Fintype C] [DecidableEq S]

theorem rotate (hD : Diagonal K S A B C) : Diagonal K S B C A := by
  obtain ⟨f,F,g,G,h,H,e⟩ := hD
  refine ⟨g,G,h,H,f,F,?_⟩
  intro x y z
  have he : (x = y ∧ x = z) ↔ (z = x ∧ z = y) := by grind
  simp only [he, e]
  abel

/-- Pivot on one slice. A zero slice permits an arbitrary pivot. -/
theorem eliminate [Nonempty S] [DecidableEq A] (hD : Diagonal K S A B C) (i : A) :
    ∃ u : S, Diagonal K {x : S // x ≠ u} {j : A // j ≠ i} B C := by
  classical
  obtain ⟨f,F,g,G,h,H,e⟩ := hD
  obtain ⟨u,t,pivot⟩ : ∃ (u : S) (t : S → K), ∀ x, f i x = t x * f i u := by
    by_cases nz : ∃ u, f i u ≠ 0
    · obtain ⟨u,hu⟩ := nz
      exact ⟨u,fun x => f i x / f i u, fun x => (div_mul_cancel₀ _ hu).symm⟩
    push Not at nz
    exact ⟨Classical.arbitrary S,fun _ => 0,fun x => by simp [nz]⟩
  refine ⟨u,(fun j x => f j x - t x * f j u), (fun j y z => F j y z),
    (fun j y => g j y),(fun j z x => G j z x - t x * G j z u),
    (fun l z => h l z),(fun l x y => H l x y - t x * H l u y),?_⟩
  intro x y z
  have hx : (∑ j : {j : A // j ≠ i}, (f j x - t x * f j u) * F j y z) =
      (∑ j, f j x * F j y z) - t x * (∑ j, f j u * F j y z) := by
    let W (j : A) := (f j x - t x * f j u) * F j y z
    have wh : W i = 0 := by simp [W,pivot x]
    have ee := Finset.sum_subtype (p := fun j => j ≠ i) (F := inferInstance) (Finset.univ.erase i)
      (fun j => by simp) W
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i),wh,sub_zero] at ee
    change (∑ j : {j : A // j ≠ i}, W j) = _
    rw [← ee]
    simp only [W,sub_mul,Finset.sum_sub_distrib,mul_assoc,Finset.mul_sum]
  have he := e u y z
  rw [if_neg (fun h => y.property h.1.symm)] at he
  have he' := e x y z
  simp only [Subtype.val_inj] at he'
  rw [he',hx]
  nth_rw 1 [← sub_zero ((∑ j, f j x * F j y z) + _ + _)]
  rw [← mul_zero (t x),he]
  simp only [mul_sub, Finset.sum_sub_distrib, mul_add, Finset.mul_sum,
    mul_left_comm (t x) _ _]
  abel

end Diagonal

open Fintype in
/-- The diagonal tensor has slice rank equal to the number of points
(the lower bound), by repeated elimination of a single slice. -/
theorem diagonal_lower {K : Type*} [Field K] {S A B C : Type}
    [Fintype S] [Fintype A] [Fintype B] [Fintype C] [DecidableEq S]
    (hD : Diagonal K S A B C) : card S ≤ card A + card B + card C := by
  classical
  suffices main : ∀ n : ℕ, ∀ (S A B C : Type) [Fintype S] [Fintype A] [Fintype B]
      [Fintype C] [DecidableEq S], Diagonal K S A B C →
      card A + card B + card C = n → card S ≤ n by
    exact main _ S A B C hD rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S A B C _ _ _ _ _ e hn
    rcases isEmpty_or_nonempty S with is | ns
    · simp
    have step (P Q R : Type) [Fintype P] [Fintype Q] [Fintype R]
        (hd : Diagonal K S P Q R) (hp : card P + card Q + card R = n) (i : P) :
        card S ≤ n := by
      obtain ⟨u,e'⟩ := hd.eliminate i
      have cP : card {j : P // j ≠ i} = card P - 1 := by
        rw [card_subtype_compl (fun j => j = i),card_subtype_eq]
      have cS : card {x : S // x ≠ u} = card S - 1 := by
        rw [card_subtype_compl (fun x => x = u),card_subtype_eq]
      have pos : 0 < card P := card_pos_iff.mpr ⟨i⟩
      have hh := ih (n-1) (by omega) _ _ _ _ e' (by omega)
      omega
    rcases isEmpty_or_nonempty A with emA | i
    · rcases isEmpty_or_nonempty B with emB | j
      · rcases isEmpty_or_nonempty C with emC | l
        · obtain ⟨f,F,g,G,h,H,id⟩ := e
          obtain ⟨x⟩ := ns
          simpa using id x x x
        · exact step C A B e.rotate.rotate (by omega) (Classical.choice l)
      · exact step B C A e.rotate (by omega) (Classical.choice j)
    · exact step A B C e hn (Classical.choice i)

open Fintype in
/-- A mask depending on the first two variables through r separated terms
multiplies the three-way slice bound by at most r. In the application
the first variables are the centres, with arbitrary coefficients. -/
theorem masked_diagonal {K : Type*} [Field K] {S A B C D : Type}
    [Fintype S] [Fintype A] [Fintype B] [Fintype C] [Fintype D] [DecidableEq S]
    (f : A → S → K) (F : A → S → S → K)
    (g : B → S → K) (G : B → S → S → K)
    (h : C → S → K) (H : C → S → S → K)
    (u v : D → S → K)
    (e : ∀ x y z : S, (if x = y ∧ x = z then 1 else 0 : K) =
      ((∑ i, f i x * F i y z) + (∑ j, g j y * G j z x) + (∑ l, h l z * H l x y)) *
        ∑ r, u r x * v r y) :
    card S ≤ (card A + card B + card C) * card D := by
  have hd : Diagonal K S (D × A) (D × B) (D × C) := by
    refine ⟨(fun i x => f i.2 x * u i.1 x), (fun i y z => F i.2 y z * v i.1 y),
      (fun j y => g j.2 y * v j.1 y), (fun j z x => G j.2 z x * u j.1 x),
      (fun l z => h l.2 z), (fun l x y => H l.2 x y * (u l.1 x * v l.1 y)), ?_⟩
    intro x y z
    rw [e,add_mul,add_mul]
    simp only [Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum]
    congr 1
    · congr 1 <;> apply Finset.sum_congr rfl <;> intro i hi <;>
        apply Finset.sum_congr rfl <;> intro j hj <;> ring
    · apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      ring
  simpa only [Fintype.card_prod, Nat.add_mul, Nat.mul_add, Nat.mul_comm] using diagonal_lower hd

section Midpoints

variable {U V Z W : Type*} [AddCommGroup U] [AddCommGroup V]
    [AddCommGroup W] [AddCommGroup Z] [Module k U] [Module k V] [Module k Z]
    [Module k W]

omit [Fintype k] in
theorem polar (B : V →ₗ[k] V →ₗ[k] W) (symm : ∀ x y, B x y = B y x)
    (x h : V) (b : k) :
    B (x + b • h) (x + b • h) - B (x - b • h) (x - b • h) =
      (4*b) • B h x := by
  simp only [map_add,map_sub,map_smul,LinearMap.add_apply,LinearMap.sub_apply,
    LinearMap.smul_apply, symm x h]
  module

omit [Fintype k] in
/-- The midpoint constraint implies equality of the second-coordinate
differences for every scale, allowing a linear shear on the low side. -/
theorem matched_step (B : V →ₗ[k] V →ₗ[k] W) (F : U →ₗ[k] U →ₗ[k] Z)
    (L : Z →ₗ[k] W) (C : U →ₗ[k] W)
    (symmB : ∀ x y, B x y = B y x) (symmF : ∀ x y, F x y = F y x)
    (x v : V) (y h : U) (b : k)
    (mid : B v x = L (F h y) + C h) :
    B (x + b • v) (x + b • v) - B (x - b • v) (x - b • v) =
      (L (F (y + b • h) (y + b • h)) + (2:k) • C (y + b • h)) -
      (L (F (y - b • h) (y - b • h)) + (2:k) • C (y - b • h)) := by
  rw [polar B symmB, mid, add_sub_add_comm, ← map_sub, polar F symmF]
  simp only [map_smul, map_add, map_sub]
  module

omit [Fintype k] in
/-- The upper centre in §2 exists and is unique in the actual matching
equation, because multiplication by a nonzero input direction is a
linear bijection when the input and output dimensions agree. -/
theorem midpoint_exists_unique [FiniteDimensional k V] [FiniteDimensional k W]
    (B : V →ₗ[k] V →ₗ[k] W) (F : U →ₗ[k] U →ₗ[k] Z)
    (J : U →ₗ[k] V) (L : Z →ₗ[k] W) (C : U →ₗ[k] W)
    (hJ : Function.Injective J) (hd : Module.finrank k V = Module.finrank k W)
    (hB : ∀ v x, v ≠ 0 → x ≠ 0 → B v x ≠ 0) (y h : U) (hh : h ≠ 0) :
    ∃! x : V, B (J h) x = L (F h y) + C h := by
  have hv : J h ≠ 0 := fun e => hh (hJ (by simpa using e))
  have hI : Function.Injective (B (J h)) := by
    rw [← LinearMap.ker_eq_bot]
    ext x
    simp only [LinearMap.mem_ker,Submodule.mem_bot]
    exact ⟨fun hx => by_contra fun hn => hB (J h) x hv hn hx,fun hx => by rw [hx,map_zero]⟩
  have hS := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hI
  obtain ⟨x,hx⟩ := hS (L (F h y) + C h)
  exact ⟨x,hx,fun v hv' => hI (hv'.trans hx.symm)⟩

omit [Fintype k] in
/-- The matching midpoint constraint is unchanged by any nonzero
rescaling of the direction, before applying either quadratic graph. -/
theorem midpoint_scale (B : V →ₗ[k] V →ₗ[k] W) (F : U →ₗ[k] U →ₗ[k] Z)
    (J : U →ₗ[k] V) (L : Z →ₗ[k] W) (C : U →ₗ[k] W)
    (x : V) (y h : U) (a : k) (ha : a ≠ 0) :
    B (J (a • h)) x = L (F (a • h) y) + C (a • h) ↔
      B (J h) x = L (F h y) + C h := by
  simp only [map_smul,LinearMap.smul_apply,← smul_add]
  constructor
  · intro e
    simpa only [smul_smul,inv_mul_cancel₀ ha,one_smul] using congrArg (fun v : W => a⁻¹ • v) e
  · exact congrArg (fun v : W => a • v)

omit [Fintype k] in
/-- Matching step differences and matching midpoints are equivalent
for every scale with 4b nonzero. This supplies the converse in §2. -/
theorem matched_step_iff (B : V →ₗ[k] V →ₗ[k] W) (F : U →ₗ[k] U →ₗ[k] Z)
    (L : Z →ₗ[k] W) (C : U →ₗ[k] W)
    (symmB : ∀ x y, B x y = B y x) (symmF : ∀ x y, F x y = F y x)
    (x v : V) (y h : U) (b : k) (hb : 4*b ≠ 0) :
    (B (x + b • v) (x + b • v) - B (x - b • v) (x - b • v) =
      (L (F (y + b • h) (y + b • h)) + (2:k) • C (y + b • h)) -
      (L (F (y - b • h) (y - b • h)) + (2:k) • C (y - b • h))) ↔
       B v x = L (F h y) + C h := by
  refine ⟨?_,matched_step B F L C symmB symmF x v y h b⟩
  intro e
  have hR : (L (F (y + b • h) (y + b • h)) + (2:k) • C (y + b • h)) -
      (L (F (y - b • h) (y - b • h)) + (2:k) • C (y - b • h)) =
        (4*b) • (L (F h y) + C h) := by
    rw [add_sub_add_comm,← map_sub,polar F symmF]
    simp only [map_add,map_sub,map_smul]
    module
  rw [hR,polar B symmB] at e
  simpa only [smul_smul,inv_mul_cancel₀ hb,one_smul] using
    congrArg (fun z : W => (4*b)⁻¹ • z) e

omit [Fintype k] in
/-- The actual embedded and sheared lower parabola of §1. -/
def lowGraph (F : U →ₗ[k] U →ₗ[k] Z) (J : U →ₗ[k] V)
    (L : Z →ₗ[k] W) (C : U →ₗ[k] W) (y : U) : V × W :=
  (J y,L (F y y)+(2:k) • C y)

omit [Fintype k] in
private theorem low_second (F : U →ₗ[k] U →ₗ[k] Z) (J : U →ₗ[k] V)
    (L : Z →ₗ[k] W) (C : U →ₗ[k] W) (hF : ∀ x y, F x y=F y x)
    (y h : U) (b : k) :
    (lowGraph F J L C (y+b • h)-lowGraph F J L C (y-b • h)).2 =
      (4*b) • (L (F h y)+C h) := by
  change (L (F (y+b • h) (y+b • h))+(2:k) • C (y+b • h)) -
      (L (F (y-b • h) (y-b • h))+(2:k) • C (y-b • h)) = _
  rw [add_sub_add_comm,← map_sub,polar F hF]
  simp only [map_add,map_sub,map_smul]
  module

omit [Fintype k] in
/-- Distinct triples of direction representative, centre and nonzero
scale yield distinct ordered lower differences, exactly as required
to sum the counts in the finite bound. -/
theorem low_difference_unique {ι : Type*}
    (F : U →ₗ[k] U →ₗ[k] Z) (J : U →ₗ[k] V) (L : Z →ₗ[k] W) (C : U →ₗ[k] W)
    (hF : ∀ x y, F x y=F y x) (hNZ : ∀ h y, h ≠ 0 → y ≠ 0 → F h y ≠ 0)
    (hJ : Function.Injective J) (hL : Function.Injective L) (h2 : (2:k) ≠ 0)
    (v : ι → U) (hv : ∀ i, v i ≠ 0)
    (hrepr : ∀ i j (b d : k), b ≠ 0 → d ≠ 0 → b • v i=d • v j → i=j)
    (i j : ι) (y z : U) (b d : k) (hb : b ≠ 0) (hd : d ≠ 0)
    (he : lowGraph F J L C (y+b • v i)-lowGraph F J L C (y-b • v i) =
      lowGraph F J L C (z+d • v j)-lowGraph F J L C (z-d • v j)) :
    i=j ∧ y=z ∧ b=d := by
  have h₁ := congrArg Prod.fst he
  change J (y+b • v i)-J (y-b • v i) =
      J (z+d • v j)-J (z-d • v j) at h₁
  rw [← map_sub,← map_sub] at h₁
  have hs := hJ h₁
  have hpre : (2:k) • (b • v i) = (2:k) • (d • v j) := by
    calc
      _ = (y+b • v i)-(y-b • v i) := by module
      _ = _ := hs
      _ = _ := by module
  have hscale : b • v i=d • v j := by
    simpa only [smul_smul,← mul_assoc,inv_mul_cancel₀ h2,one_mul] using
      congrArg (fun u : U => ((2:k)⁻¹) • u) hpre
  obtain rfl := hrepr i j b d hb hd hscale
  have hbd : b = d := by
    have hz : (b-d) • v i = 0 := by rw [sub_smul,hscale,sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right (hv i))
  subst d
  have h₂ := congrArg Prod.snd he
  rw [low_second F J L C hF,low_second F J L C hF] at h₂
  have h4 : (4:k)*b ≠ 0 := by
    change (4:k) * b ≠ 0
    rw [show (4:k) = 2*2 by norm_num]
    exact mul_ne_zero (mul_ne_zero h2 h2) hb
  have hf : L (F (v i) y)+C (v i)=L (F (v i) z)+C (v i) := by
    simpa only [smul_smul,inv_mul_cancel₀ h4,one_smul] using
      congrArg (fun u : W => (4*b)⁻¹ • u) h₂
  have hDiff : F (v i) (y-z) = 0 := by rw [map_sub,hL (add_right_cancel hf),sub_self]
  have hEq : y=z := sub_eq_zero.mp (by_contra fun hn => hNZ (v i) (y-z) (hv i) hn hDiff)
  exact ⟨rfl,hEq,rfl⟩

end Midpoints

end SemifieldMarkers
