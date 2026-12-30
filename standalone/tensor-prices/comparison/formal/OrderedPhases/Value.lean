module

public import OrderedPhases.Repair
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Finite correlations

Tests are arbitrary complex functions bounded by one. An input may
have any number of readouts, and questions need not be distinct.
Joint injectivity is used only for the one-atom lower bound.
-/

noncomputable section

namespace OrderedPhases.Power

variable {X J D : Type*}

structure Law (X : Type*) [Fintype X] where
  mass : X → ℝ
  nonneg : ∀ x, 0 ≤ mass x
  total : ∑ x, mass x = 1

abbrev Ball := {z : ℂ // ‖z‖ ≤ 1}

variable [Fintype X] [Fintype J] (L : J → X → D) (μ : Law X) (q : X → Circle)

theorem mass_le (x : X) : μ.mass x ≤ 1 := by
  have he := Finset.single_le_sum (f := μ.mass) (fun y _ => μ.nonneg y) (Finset.mem_univ x)
  rwa [μ.total] at he

def payoff (f : J → D → Ball) : ℂ :=
  ∑ x, (μ.mass x : ℂ) * q x * ∏ j, (f j (L j x)).val

def value := ⨆ f : J → D → Ball, ‖payoff L μ q f‖

theorem payoff_le (f : J → D → Ball) : ‖payoff L μ q f‖ ≤ 1 := by
  unfold payoff
  apply (norm_sum_le _ _).trans
  refine le_trans ?_ μ.total.le
  apply Finset.sum_le_sum
  intro x _
  rw [norm_mul,norm_mul,norm_prod,Circle.norm_coe,mul_one,
    Complex.norm_real,Real.norm_of_nonneg (μ.nonneg _)]
  exact mul_le_of_le_one_right (μ.nonneg _)
    (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => (f j _).property))

theorem test_le (f : J → D → Ball) : ‖payoff L μ q f‖ ≤ value L μ q :=
  le_ciSup (show BddAbove (Set.range (fun g => ‖payoff L μ q g‖)) from
    ⟨1,by rintro _ ⟨g,rfl⟩; exact payoff_le L μ q g⟩) f

def neutral : Ball := ⟨1,by simp⟩

theorem value_le : value L μ q ≤ 1 := by
  have : Nonempty (J → D → Ball) := ⟨fun _ _ => neutral⟩
  exact ciSup_le (payoff_le L μ q)

theorem value_nonneg : 0 ≤ value L μ q :=
  (norm_nonneg _).trans (test_le L μ q (fun _ _ => neutral))

def Separates : Prop := ∀ x y, (∀ j, L j x = L j y) → x = y

theorem atom_le (h : Separates L) (x : X) : μ.mass x ≤ value L μ q := by
  classical
  let f (j : J) (d : D) : Ball := if d = L j x then neutral else ⟨0,by simp⟩
  have he : payoff L μ q f = (μ.mass x : ℂ) * q x := by
    rw [payoff,Finset.sum_eq_single x]
    · simp [f,neutral]
    · intro y _ hn
      obtain ⟨j,hj⟩ := not_forall.mp (mt (h y x) hn)
      have hz : (∏ j, (f j (L j y)).val) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (by simp [f,hj])
      rw [hz,mul_zero]
    simp
  have ht := test_le L μ q f
  rwa [he,norm_mul,Circle.norm_coe,mul_one,Complex.norm_real,
    Real.norm_of_nonneg (μ.nonneg _)] at ht

theorem comparison {q₀ : X → Circle} (h : Factors L q₀) :
    ‖∑ x, (μ.mass x : ℂ) * ((q x * (q₀ x)⁻¹ : Circle) : ℂ)‖ ≤ value L μ q := by
  obtain ⟨v,hv⟩ := h
  let f (j : J) (d : D) : Ball := ⟨((v j d)⁻¹ : Circle),by simp⟩
  have he (x : X) : ∏ j, (f j (L j x)).val = ((q₀ x)⁻¹ : Circle) := by
    rw [hv,← Finset.prod_inv_distrib]
    exact (map_prod Circle.coeHom (fun j => (v j (L j x))⁻¹) Finset.univ).symm
  simpa only [payoff,he,mul_assoc,Circle.coe_mul] using test_le L μ q f

theorem local_value (h : Factors L q) : value L μ q = 1 := by
  apply le_antisymm (value_le L μ q)
  have hh := comparison L μ q h
  simpa only [mul_inv_cancel,Circle.coe_one,mul_one,← Complex.ofReal_sum,μ.total,
    Complex.ofReal_one,norm_one] using hh

end OrderedPhases.Power
