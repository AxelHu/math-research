import ReflectedPins.IntegerBarrier

/-! A cumulative trace has a vanishing normalized charge error at each fixed admissible pair. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins


open Shear

def Charged (p : ℕ) (q C : ℝ) (X M : ℝ → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (E : ℝ) (R : Rows n p q E),
    0 < (n:ℝ) ∧ (∀ u ∈ R.S, C*R.M u ≤ R.z u+ε*n) ∧
    ∀ x ∈ clock, |R.M (index n x)-n*M x| ≤ ε*n ∧ n*X x ≤ R.X (index n x)+ε*n

variable {p r h : ℕ} {q C ρ : ℝ} {X M : ℝ → ℝ}

theorem Trace.paid (H : Trace p q X M) (hh : (h:ℝ)-1 < q)
    (hρ : 0 ≤ ρ) (hb : ρ ≤ h-q) (hu : ρ ≤ 1) (C : ℝ) (ε : ℝ) (he : 0 < ε) :
    ∃ (n : ℕ) (E : ℝ) (R : Rows n p q E), E ≤ ε*n ∧ R.Integral ∧ R.Slope C (C-2*ρ) ∧
      ∀ x ∈ clock, |R.M (index n x)-n*M x| ≤ ε*n ∧ n*X x ≤ R.X (index n x)+ε*n := by
  obtain ⟨A,hA⟩ := Plan.exists_plan hh hb hu (show 0 < ε/2 by positivity) p
  have hc : 0 < A.constant+3 := by linarith only [A.constant_pos]
  let δ := min ε (ε/2/(A.constant+3))
  obtain ⟨n,E,R,hE,hi,h⟩ := H δ (lt_min he (by positivity))
  have hm := A.cover n R.pos.le
  refine ⟨n,_,R.enlarge hm,?_,hi,Rows.enlarged_slope hi A hρ C,?_⟩
  · have h₁ := hE.trans (mul_le_mul_of_nonneg_right (min_le_right _ _)
      (Nat.cast_nonneg (α:=ℝ) n))
    rw [div_mul_eq_mul_div] at h₁
    unfold Plan.cost
    linarith only [(le_div_iff₀ hc).mp h₁,
      mul_le_mul_of_nonneg_right hA.le (Nat.cast_nonneg (α:=ℝ) n)]
  · intro x hx
    have he' : δ*n ≤ ε*n :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)
    exact ⟨(h x hx).1.trans he',(h x hx).2.trans (add_le_add le_rfl he')⟩

theorem Trace.charged (H : Trace p q X M) (hh : (h:ℝ)-1 < q)
    (hρ : 0 ≤ ρ) (hb : ρ ≤ h-q) (hu : ρ ≤ 1)
    (hr : C ≤ r) (g : Gain p q (C-2*ρ) r) :
    Charged p q C X M := by
  intro ε he
  let R₀ := Rows.reprice p q C (C-2*ρ) r
  let B := |testFactor p q C R₀|+1
  have hb' : 0 < B := by unfold B; positivity
  let δ := min 1 (min ε (ε/B))
  have hd : 0 < δ := lt_min zero_lt_one (lt_min he (by positivity))
  have hd' : δ ≤ 1 := min_le_left _ _
  have he₀ : δ ≤ ε := (min_le_right _ _).trans (min_le_left _ _)
  have he₁ : δ ≤ ε/B := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨n,E,R,hE,hi,hs,h⟩ := H.paid hh hρ hb hu C _ (pow_pos hd 2)
  have hn : 0 < (n:ℝ) := pos_of_mul_pos_right (R.pos.trans_le hE) (sq_nonneg _)
  refine ⟨n,E,R,hn,?_,?_⟩
  · intro u hu'
    have hc : C-2*ρ ≤ C := by linarith only [hρ]
    apply (R.lift_charge g hc hs (hi.gap hr) hu').trans
    apply add_le_add le_rfl
    have G := R.new_gain g hc
    have hw := R.threshold_decay G hd hd' hE
    have hf : testFactor p q C R₀ ≤ B :=
      (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
    have ht : testFactor p q C R₀*δ ≤ ε := by
      linarith only [(le_div_iff₀ hb').mp he₁,mul_le_mul_of_nonneg_right hf hd.le]
    have h₀ := R.block_nn G
    have h₁ := R.base_cost G
    unfold thresholdCost at hw
    unfold R₀ at ht
    linarith only [hw,h₀,h₁,G.charge,R.pos,mul_nonneg G.charge R.pos.le,
      mul_le_mul_of_nonneg_right ht hn.le]
  · intro x hx
    have hd'': δ^2*n ≤ ε*n := mul_le_mul_of_nonneg_right
      (by linarith only [he₀,mul_le_mul_of_nonneg_left hd' hd.le]) hn.le
    exact ⟨(h x hx).1.trans hd'',(h x hx).2.trans (add_le_add le_rfl hd'')⟩

end ReflectedPins
