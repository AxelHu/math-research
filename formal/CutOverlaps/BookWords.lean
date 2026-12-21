import CutOverlaps.BookUniform

/-! Choosing the covering profile separately for every
possible dictionary gives one deterministic profile on
words. The actual law, once the word is fixed, may still
depend on the whole experiment. -/

noncomputable section
open Finset MobiusOverlaps.Cuts
namespace CutOverlaps.Dictionary
open Lags

variable {A E I : Type*} [AddCommMonoid E] [Fintype I] {g : Gauge E}
    {B ε : ℝ} {n : ℕ}

def Controls (g : Gauge E) (v : Word A n → I → E) (b : Profile A n)
    (ε C : ℝ) :=
  ∀ w p, g.valid p → Fits (v w) p → ∀ T : Finset ℤ,
    p.information ≤ ε*n + C*(g.tail p T + ∑ h ∈ T, b.weight w h)

theorem Scale.words (s : Scale g B ε) (v : Word A n → I → E)
    (size : (Fintype.card I:ℝ) ≤ B*n) (enough : g.C s.m ≤ ε*s.m*n/4) :
    ∃ b : Profile A n, Controls g v b ε s.factor := by
  choose b h using fun w => s.uniform (v w) size enough
  exact ⟨⟨fun w => (b w).weight,fun w => (b w).nn,fun w => (b w).one,
    fun w => (b w).total⟩,h⟩

def translated (T : Finset ℤ) (a : ℤ) := T.image (fun t => t-a)

variable {v : Word A n → I → E} {b : Profile A n} {C : ℝ}

omit [Fintype I] in
theorem Controls.shift (h : Controls g v b ε C) (x : Path A) (τ : A → ℝ)
    (i : ℕ) (T : Finset ℤ) (p : Law E) (ok : g.valid p)
    (fits : Fits (v (block i n x)) p) :
    p.information ≤ ε*n +
      C*(g.tail p (translated T (tick τ x i)) + ∑ t ∈ T, b.row τ x i t) := by
  have inj : Set.InjOn (fun t => t-tick τ x i) (T : Set ℤ) :=
    fun _ _ _ _ eq => sub_left_inj.mp eq
  have le := h _ _ ok fits (translated T (tick τ x i))
  rw [translated,sum_image inj] at le
  exact le

omit [Fintype I] in
theorem Controls.pathwise (h : Controls g v b ε C) (x : Path A) (τ : A → ℝ)
    (S : Finset ℕ) (T : Finset ℤ) (d : ℕ → Law E)
    (test : ∀ i ∈ S, g.valid (d i) ∧ Fits (v (block i n x)) (d i)) :
    ∑ i ∈ S, (d i).information ≤ (S.card:ℝ)*(ε*n) +
      C*((∑ i ∈ S, g.tail (d i) (translated T (tick τ x i))) + score (b.row τ x) S T) := by
  refine (sum_le_sum fun i hi => h.shift x τ i T _ (test i hi).1 (test i hi).2).trans_eq ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum,sum_add_distrib,sum_comm]
  rfl

end CutOverlaps.Dictionary
