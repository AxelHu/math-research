import CutOverlaps.ConformalDensity
import CutOverlaps.ConformalMarkers

/-! The positive pair chosen at each level is Zariski dense in
the actual intrinsic Lorentz representation. -/

noncomputable section
open Set Matrix CutOverlaps.PlaceSelect.Flags
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz.Transmit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {A : Type*} {K Ω : Set E} {f : A → Lift E}

variable [FiniteDimensional ℝ E] (d : Coordinates K) (h : ∀ i, (f i).forward K)

theorem duo_generates (q : Core Ω f) (inside : K ⊆ q.I)
    (compact : IsCompact K) (rich : Rich K) {u v : List A}
    (pu : 0 < u.length) (pv : 0 < v.length)
    (ou : SO (read (d.letters f h) u)) (ov : SO (read (d.letters f h) v))
    (full : Code.Full (read (d.letters f h) u) (read (d.letters f h) v)) :
    Code.Generates (read (d.letters f h) u) (read (d.letters f h) v) := by
  obtain ⟨x,hx,fix,grow⟩ := first_axis q (duo u v) h (duo_pos pu pv)
    inside compact rich false
  have density := d.criterion (blocks f (duo u v)) (blocks_forward (duo u v) h)
    rich false hx fix grow (duo_moves d h q inside compact rich pu pv full)
      (duo_span d h full hx)
  rw [duo_letters d h] at density
  exact Code.positive ou ov density

namespace Prepared
variable {d : Coordinates K} {h : ∀ i, (f i).forward K} (s : Prepared d h)

omit [FiniteDimensional ℝ E] in
theorem positive (i : Token f K) : 0 < (s.word i).length := by
  rw [s.length]
  exact Nat.add_pos_left i.positive _

theorem generates (q : Core Ω f) (inside : K ⊆ q.I)
    (compact : IsCompact K) (rich : Rich K) (n : ℕ) (hn : 0 < n)
    (many : Nontrivial (Maps f K n)) :
    ∃ i j : Token f K, i.level = n ∧ j.level = n ∧ i ≠ j ∧
      Apart f K (s.word i) (s.word j) ∧
      Code.Generates (read (d.letters f h) (s.word i)) (read (d.letters f h) (s.word j)) := by
  obtain ⟨i,j,hi,hj,ne,sep,hit⟩ := s.pair n hn many
  exact ⟨i,j,hi,hj,ne,sep,duo_generates d h q inside compact rich
    (s.positive i) (s.positive j) (s.oriented i) (s.oriented j) hit⟩

end Prepared

end CutOverlaps.Lorentz.Transmit
end

/-! Theorem 6.4.1, on the intrinsic generalized sphere and at
all positive lengths. A Token carries the original level and an
actual member of Maps f K n. The fields of Prepared state the
left and right padding, the common logarithmic bound and freeness
on every finite list, including across different levels. -/

noncomputable section
open Set Matrix CutOverlaps.PlaceSelect.Flags
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz.Transmit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {A : Type*} {K Ω : Set E} {f : A → Lift E}

variable [FiniteDimensional ℝ E] [Finite A] [Nonempty A]

def DensePairs {d : Coordinates K} {h : ∀ i, (f i).forward K} (s : Prepared d h) : Prop :=
  ∀ n, 0 < n → Nontrivial (Maps f K n) →
    ∃ i j : Token f K, i.level = n ∧ j.level = n ∧ i ≠ j ∧
      Apart f K (s.word i) (s.word j) ∧
      Code.Generates (read (d.letters f h) (s.word i)) (read (d.letters f h) (s.word j))

theorem free_code (q : Core Ω f) {o : E} (ho : o ∈ Ω)
    (eq : K = range (Core.point f o)) (d : Coordinates K)
    (h : ∀ i, (f i).forward K) (rich : Rich K)
    (moves : ¬ ∃ p : Option E, ∀ i, (f i).act p = p) :
    ∃ s : Prepared d h, DensePairs s := by
  have z := q.dense_words ho eq d h rich moves
  have inside : K ⊆ q.I := by rw [eq]; exact q.range_inside ho
  have compact : IsCompact K := by rw [eq]; exact q.compact_range ho
  obtain ⟨s⟩ := prepare d h q inside rich.1 compact rich (d.letters_dense f h rich z)
  exact ⟨s,s.generates q inside compact rich⟩

end CutOverlaps.Lorentz.Transmit

namespace CutOverlaps.Lorentz
open Transmit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Nontrivial E] [FiniteDimensional ℝ E]
variable {A : Type*} [Finite A] [Nonempty A]
variable {Ω : Set E} {g : A → Option E → Option E} {o : E}

/-- A single simultaneous free code from the original hypotheses.
It uses words on A only. At each nonsingleton level two images of
the attractor are disjoint and the two positive products generate
a Zariski dense semigroup on its Lorentz span. -/
theorem OpenFamily.free_code (family : OpenFamily Ω g) (ho : o ∈ Ω)
    (moves : ¬ ∃ p : Option E, ∀ i, g i p = p) :
    ∃ (f : A → Lift E) (h : ∀ i, (f i).forward (attractor g o))
      (d : Coordinates (attractor g o)) (s : Prepared d h),
      (∀ i, ⇑(f i).act = g i) ∧ DensePairs s := by
  have rich := rich_infinite (family.infinite ho
    (by rintro ⟨x,_,hx⟩; exact moves ⟨some x,hx⟩))
  obtain ⟨f,fg,⟨q⟩⟩ := family.realize
  have eq : attractor g o = range (Core.point f o) := by rw [attractor,code_eq fg]
  have h : ∀ i, (f i).forward (attractor g o) := by rw [eq]; exact q.range_forward ho
  obtain ⟨d⟩ := hull_frame rich
  have fm : ¬ ∃ p : Option E, ∀ i, (f i).act p = p := by simpa only [fg] using moves
  obtain ⟨s,pair⟩ := Transmit.free_code q ho eq d h rich fm
  exact ⟨f,h,d,s,fg,pair⟩

end CutOverlaps.Lorentz
end

/-! The original map occupies the middle of each sandwich, as a
map on the intrinsic sphere. This is independent of any choice of
spelling. Convert the integer bit bound into a natural-log bound. -/

noncomputable section
open Matrix Set
open scoped Classical
namespace CutOverlaps.PlaceSelect.Flags.Code

variable {ι A : Type*} [Fintype ι] {f : A → Op ι} {k : ℕ}

theorem LogCost.real {e : ℕ → ℕ} (h : LogCost e) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, (e n : ℝ) ≤ C * Real.log (n+2) := by
  obtain ⟨k,hk⟩ := h
  have l : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨2*k/Real.log 2,by positivity,?_⟩
  intro n
  let j := Nat.log 2 (n+2)
  have a : (2:ℝ)^j ≤ n+2 := by
    exact_mod_cast Nat.pow_log_le_self 2 (show n+2 ≠ 0 by omega)
  have b := Real.log_le_log (by positivity) a
  rw [Real.log_pow] at b
  have c : Real.log 2 ≤ Real.log (n+2) :=
    Real.log_le_log (by norm_num) (by simp)
  have low : (e n : ℝ) ≤ ((j : ℝ) + 1) * k := by exact_mod_cast hk n
  rw [div_mul_eq_mul_div,le_div_iff₀ l]
  refine (mul_le_mul_of_nonneg_right low l.le).trans ?_
  calc
    _ = ((j : ℝ) * Real.log 2 + Real.log 2) * k := by ring
    _ ≤ (Real.log (n+2) + Real.log (n+2)) * k :=
      mul_le_mul_of_nonneg_right (add_le_add b c) (Nat.cast_nonneg _)
    _ = 2 * k * Real.log (n+2) := by ring

end CutOverlaps.PlaceSelect.Flags.Code

namespace CutOverlaps.Lorentz.Transmit
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E}
variable {A : Type*} {f : A → Lift E} {d : Coordinates K}
    {h : ∀ i, (f i).forward K}

def onSphere (h : ∀ i, (f i).forward K) (w : List A) (x : sphere (hull K)) :
    sphere (hull K) :=
  ⟨(product f w).act x, by
    have a := ((product f w).mem_sphere (hull K) x.val).mpr x.property
    rwa [(product f w).span_onto (product_forward f h w)] at a⟩

theorem Prepared.formula (s : Prepared d h) (i : Token f K) (x : sphere (hull K)) :
    (product f (s.word i)).act x =
      (product f (s.left i)).act (i.value.val (onSphere h (s.right i) x)) := by
  rw [s.padded,product_append,product_append,Lift.act_mul,Lift.act_mul]
  exact congrArg (product f (s.left i)).act
    (congrFun (s.spelling i) (onSphere h (s.right i) x))

end CutOverlaps.Lorentz.Transmit
end

/-! Theorem 6.4.1 in expanded form. Each level of the alphabet
is literally Maps f K n, the set used in intrinsic pressure.
No density, degree, cone or quotient estimates are hypotheses. -/

noncomputable section
open Set Matrix CutOverlaps.PlaceSelect.Flags
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz
open Transmit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Nontrivial E] [FiniteDimensional ℝ E]
variable {A : Type*} [Finite A] [Nonempty A]
variable {Ω : Set E} {g : A → Option E → Option E} {o : E}

theorem OpenFamily.all_lengths (family : OpenFamily Ω g) (ho : o ∈ Ω)
    (moves : ¬ ∃ p : Option E, ∀ i, g i p = p) :
    let K := attractor g o
    ∃ (f : A → Lift E) (h : ∀ i, (f i).forward K) (d : Coordinates K)
      (L R Y : Token f K → List A) (e : ℕ → ℕ) (C : ℝ),
      (∀ i, ⇑(f i).act = g i) ∧
      (∀ i : Token f K, ∃ w : List A, w.length = i.level ∧ restrict K f w = i.value.val ∧
        Y i = L i ++ w ++ R i) ∧
      (∀ i : Token f K, ∀ x : sphere (hull K), (product f (Y i)).act x =
        (product f (L i)).act (i.value.val (onSphere h (R i) x))) ∧
      (∀ i, SO (read (d.letters f h) (Y i))) ∧
      Function.Injective (fun w : List (Token f K) => restrict K f (w.flatMap Y)) ∧
      (∀ i, (Y i).length = i.level + e i.level) ∧
      0 ≤ C ∧ (∀ n : ℕ, (e n : ℝ) ≤ C * Real.log (n+2)) ∧
      ∀ n, 0 < n → Nontrivial (Maps f K n) →
        ∃ i j : Token f K, i.level = n ∧ j.level = n ∧ i ≠ j ∧
          Disjoint (evaluate (product f (Y i)).act '' K) (evaluate (product f (Y j)).act '' K) ∧
          Code.Generates (read (d.letters f h) (Y i)) (read (d.letters f h) (Y j)) := by
  obtain ⟨f,h,d,s,eq,dense⟩ := family.free_code ho moves
  obtain ⟨C,pos,bound⟩ := s.cost.real
  exact ⟨f,h,d,s.left,s.right,s.word,s.extra,C,eq,
    fun i => ⟨_,i.spell_size d h,s.spelling i,s.padded i⟩,
    s.formula,s.oriented,s.free,s.length,pos,bound,dense⟩

end CutOverlaps.Lorentz
end
