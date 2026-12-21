import ConicDetection.Frequency
import PhaseDetection.Rank
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-!
# The quadratic evaluation code on a projective line

A quadratic is stored as its three coefficients, in order S², ST, T².
The point at infinity is none. Permutations use the convention of
PhaseDetection, sending an output index to its input index.
-/

namespace ConicDetection

open Finset PhaseDetection PhaseDetection.Refinement

abbrev Quad (K : Type*) := K × K × K

variable {K : Type*} [Field K]

/-- Evaluation using (1,t) or (0,1). -/
def eval (t : Option K) : Quad K →ₗ[K] K where
  toFun x := match t with
    | none => x.2.2
    | some a => x.1 + x.2.1 * a + x.2.2 * a ^ 2
  map_add' x y := by cases t <;> simp; ring
  map_smul' c x := by cases t <;> simp; ring

@[simp] theorem eval_inf (x : Quad K) : eval none x = x.2.2 := rfl

@[simp] theorem eval_finite (t : K) (x : Quad K) :
    eval (some t) x = x.1 + x.2.1 * t + x.2.2 * t ^ 2 := rfl

def middle (K : Type*) [Field K] : Quad K →ₗ[K] K :=
  (LinearMap.fst K K K).comp (LinearMap.snd K K (K × K))

def phase (K : Type*) [Field K] : QuadraticForm K (Quad K) :=
  QuadraticMap.linMulLin (middle K) (middle K)

@[simp] theorem phase_apply (x : Quad K) : phase K x = x.2.1 * x.2.1 := rfl

/-- Monic quadratic with two prescribed finite roots. -/
def chord (a b : K) : Quad K := (a * b, -(a + b), 1)

@[simp] theorem eval_chord (a b t : K) :
    eval (some t) (chord a b) = (t-a)*(t-b) := by
  rw [eval_finite]
  simp only [chord]
  ring

theorem two_roots {a b : K} (hab : a ≠ b) {x : Quad K}
    (ha : eval (some a) x = 0) (hb : eval (some b) x = 0) :
    x = x.2.2 • chord a b := by
  rw [eval_finite] at ha hb
  have hm : x.2.1 = -(a+b) * x.2.2 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hab)
    linear_combination ha - hb
  have hc : x.1 = a*b*x.2.2 := by linear_combination ha - a * hm
  apply Prod.ext
  · simpa [chord, mul_comm] using hc
  · exact Prod.ext (by simpa [chord, mul_comm] using hm) (by simp [chord])

private theorem infinity_two_roots {a b : K} (hab : a ≠ b) {x : Quad K}
    (h : eval none x = 0) (ha : eval (some a) x = 0) (hb : eval (some b) x = 0) :
    x = 0 := by
  simpa only [eval_inf, show x.2.2 = 0 from h, zero_smul] using two_roots hab ha hb

theorem three_roots {a b c : Option K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {x : Quad K} (ha : eval a x = 0) (hb : eval b x = 0) (hc : eval c x = 0) :
    x = 0 := by
  cases a <;> cases b <;> cases c <;> simp only [ne_eq, Option.some.injEq] at *
  all_goals try contradiction
  · exact infinity_two_roots hbc ha hb hc
  · exact infinity_two_roots hac hb ha hc
  · exact infinity_two_roots hab hc ha hb
  rw [two_roots hab ha hb, map_smul, smul_eq_mul, eval_chord] at hc
  have hz := (mul_eq_zero.mp hc).resolve_right
    (mul_ne_zero (sub_ne_zero.mpr (Ne.symm hac)) (sub_ne_zero.mpr (Ne.symm hbc)))
  rw [two_roots hab ha hb, hz, zero_smul]

variable {J I : Type*} {sites : J → Option K}

/-- The paired readouts on a list of projective points. -/
def read (sites : J → Option K) (j : J) : Quad K →ₗ[K] K := eval (sites j)

variable [Fintype J] [DecidableEq K]

theorem conic_agreement (hs : Function.Injective sites) : Agreement (read sites) 2 := by
  intro x y hne
  by_contra! h
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := two_lt_card_iff.mp h
  have hz (t : J) (ht : t ∈ hits (read sites) x y) : eval (sites t) (x-y) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr ((mem_hits (L := read sites) (t := t)).mp ht)
  exact hne (sub_eq_zero.mp (three_roots (hs.ne hab) (hs.ne hac) (hs.ne hbc)
    (hz a ha) (hz b hb) (hz c hc)))

section Moments

variable [Fintype I] [Fintype K] {ψ : AddChar K ℂ} {π τ : J → Equiv.Perm I}

def Effective (sites : J → Option K) (π τ : J → Equiv.Perm I) (ψ : AddChar K ℂ) : Prop :=
  moment (read sites) (phase K) π τ ψ 1 ≠ moment (read sites) (phase K) π τ ψ 0

omit [DecidableEq K] [Fintype J] in
theorem effective_iff (hK : ringChar K ≠ 2) (hψ : ψ.IsPrimitive) :
    Effective sites π τ ψ ↔
      ∃ X Y, Match (read sites) π τ X Y ∧ defect (phase K) X Y ≠ 0 := by
  refine ⟨fun h => witness_of_moment_ne h, ?_⟩
  rintro ⟨X, Y, hm, hd⟩ he
  exact hd ((moment_eq_unphased_iff _ _ π τ hK hψ).mp he X Y hm)

/-- The lower bound on copies, allowing arbitrary permutations on the two parties. -/
theorem conic_lower (hs : Function.Injective sites) (h : Effective sites π τ ψ) :
    Fintype.card J ≤ Fintype.card I * 2 := by
  obtain ⟨_, _, hm, hd⟩ := witness_of_moment_ne h
  exact site_bound (conic_agreement hs) hm hd

/-- Structural conditions on all saturated conic tests, in paper-independent notation. -/
theorem conic_layout [DecidableEq I] (hs : Function.Injective sites) (h2 : (2 : K) ≠ 0)
    (hm : 3 ≤ Fintype.card I) (tight : Fintype.card J = Fintype.card I * 2)
    (h : Effective sites π τ ψ) :
    τ = π ∧ Function.Injective π ∧ ∀ i j : I, #{t | π t i = j} = 2 := by
  obtain ⟨X, Y, he, hd⟩ := witness_of_moment_ne h
  have hL := conic_agreement hs
  obtain ⟨sizes, unique⟩ := saturated_cells hL (by decide) tight he hd
  refine ⟨twins_equal hL (by decide) tight he hd,
    distinct_permutations hL (by omega) h2 he hd, ?_⟩
  intro i j
  rw [← sizes j i]
  congr 1
  ext t
  simp only [mem_filter, mem_univ, true_and, mem_hits, read]
  exact ⟨fun hji => by rw [← hji]; exact (he t i).1.symm, fun heq => (unique t j i heq).symm⟩

end Moments

end ConicDetection
