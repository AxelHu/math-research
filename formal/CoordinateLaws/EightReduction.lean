import CoordinateLaws.ExteriorShift

/-! Each bound is on the actual integer counts. A competitor matching
or beating the binary offsets is either binary or admits an integer
translation to a binary offset with at least the same score. -/

noncomputable section

namespace CoordinateLaws.Optimal.Rounding
open Finset

def CountEq (x p q r : ℝ) (a b c : ℤ) (i j k : ℕ) (N : ℤ) : Prop :=
  (N : ℝ)-x = 4 + (2*p + q + r) - (2*(a : ℝ)+b+c+i+j+k)

def UpperPenalties (p q r : ℝ) (a b c : ℤ) (i j k : ℕ) : Prop :=
  i ≤ penalty (first (a-p) (b-q) + 1/1000) ∧
  j ≤ penalty (second (a-p) (b-q) (c-r) + 1/1000) ∧
  k ≤ penalty (third (a-p) (b-q) (c-r) + 1/1000)

def LowerPenalties (p q r : ℝ) (a b c : ℤ) (i j k : ℕ) : Prop :=
  penalty (first (a-p) (b-q) - 1/1000) ≤ i ∧
  penalty (second (a-p) (b-q) (c-r) - 1/1000) ≤ j ∧
  penalty (third (a-p) (b-q) (c-r) - 1/1000) ≤ k

def BinaryModel (x p q r : ℝ) (N : ℤ → ℤ → ℤ → ℤ) : Prop :=
  ∀ a b c, Binary a b c →
    ∃ i j k, CountEq x p q r a b c i j k (N a b c) ∧ UpperPenalties p q r a b c i j k

theorem penalty_le_iff {u : ℝ} {i : ℕ} :
    penalty u ≤ i ↔ u ≤ 1 + 2 * (i : ℝ)/3 := by
  rw [penalty,Nat.ceil_le]
  constructor <;> intro h <;> linarith only [h]

variable {x p q r B : ℝ} {a b c : ℤ} {i j k : ℕ} {N : ℤ → ℤ → ℤ → ℤ}

theorem Ticket.score (h : Ticket p q r B) (hm : BinaryModel x p q r N) :
    ∃ a b c, Binary a b c ∧ 4 + (2*p+q+r) - B ≤ (N a b c : ℝ)-x := by
  obtain ⟨a,b,c,u,v,w,hbin,hcost,h₁,h₂,h₃⟩ := h
  obtain ⟨i,j,k,he,hi,hj,hk⟩ := hm a b c hbin
  have hi' : i ≤ u := hi.trans (penalty_le_iff.mpr (by linarith only [h₁]))
  have hj' : j ≤ v := hj.trans (penalty_le_iff.mpr (by linarith only [h₂]))
  have hk' : k ≤ w := hk.trans (penalty_le_iff.mpr (by linarith only [h₃]))
  refine ⟨a,b,c,hbin,?_⟩
  unfold CountEq at he
  linarith only [he,hcost,(show (i : ℝ) ≤ u by exact_mod_cast hi'),
    (show (j : ℝ) ≤ v by exact_mod_cast hj'),(show (k : ℝ) ≤ w by exact_mod_cast hk')]

theorem BinaryModel.lower (hm : BinaryModel x p q r N)
    (hp : p ∈ Set.Ico (0 : ℝ) 1) (hq : q ∈ Set.Ico (0 : ℝ) 1)
    (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    ∃ a b c, Binary a b c ∧ 2151/1000 ≤ (N a b c : ℝ)-x := by
  have ht := binary_lower (Set.Ico_subset_Icc_self hp) (Set.Ico_subset_Icc_self hq)
    (Set.Ico_subset_Icc_self hr)
  obtain ⟨a,b,c,hb,hs⟩ := ht.score hm
  exact ⟨a,b,c,hb,by linarith only [hs]⟩

theorem LowerPenalties.competitive (h : LowerPenalties p q r a b c i j k)
    {V : ℤ} (he : CountEq x p q r a b c i j k V)
    (hstrict : 3151/1000 ≤ (V : ℝ)-x) :
    Competitive (a-p) (b-q) (c-r) i j k := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  unfold CountEq at he
  refine ⟨Nat.cast_nonneg _,Nat.cast_nonneg _,Nat.cast_nonneg _,?_,?_,?_,?_⟩
  · linarith only [he,hstrict]
  · linarith only [penalty_le_iff.mp h₁]
  · linarith only [penalty_le_iff.mp h₂]
  linarith only [penalty_le_iff.mp h₃]

theorem eight_reduction (hp : p ∈ Set.Ico (0 : ℝ) 1) (hq : q ∈ Set.Ico (0 : ℝ) 1)
    (hr : r ∈ Set.Ico (0 : ℝ) 1) (hm : BinaryModel x p q r N)
    (he : CountEq x p q r a b c i j k (N a b c))
    (hpen : LowerPenalties p q r a b c i j k)
    (hmax : ∀ u v w, Binary u v w → N u v w ≤ N a b c) :
    2151/1000 ≤ (N a b c : ℝ)-x ∧
      ∃ u v w, Binary u v w ∧ N u v w = N a b c := by
  obtain ⟨u,v,w,hbin,hs⟩ := hm.lower hp hq hr
  have hu : (N u v w : ℝ) ≤ (N a b c : ℝ) := by exact_mod_cast hmax u v w hbin
  refine ⟨by linarith only [hs,hu],?_⟩
  by_cases hb : Binary a b c
  · exact ⟨a,b,c,hb,rfl⟩
  by_cases hwin : N u v w = N a b c
  · exact ⟨u,v,w,hbin,hwin⟩
  have hunit : N u v w + 1 ≤ N a b c := by
    have := hmax u v w hbin
    omega
  have hunit' : (N u v w : ℝ) + 1 ≤ (N a b c : ℝ) := by exact_mod_cast hunit
  have hc := hpen.competitive he (by linarith only [hs,hunit'])
  obtain ⟨u',v',w',hb',hs'⟩ := (move_inside hp hq hr hb hc).score hm
  refine ⟨u',v',w',hb',le_antisymm (hmax u' v' w' hb') ?_⟩
  unfold CountEq at he
  exact_mod_cast (show (N a b c : ℝ) ≤ (N u' v' w' : ℝ) by linarith only [he,hs'])

theorem eight_and_three (hp : p ∈ Set.Ico (0 : ℝ) 1) (hq : q ∈ Set.Ico (0 : ℝ) 1)
    (hr : r ∈ Set.Ico (0 : ℝ) 1) (hm : BinaryModel x p q r N)
    (he : CountEq x p q r a b c i j k (N a b c))
    (hpen : LowerPenalties p q r a b c i j k)
    (hmax : ∀ u v w, Binary u v w → N u v w ≤ N a b c)
    (hupper : (N a b c : ℝ)-x < 515/100) :
    (∃ u v w, Binary u v w ∧ N u v w = N a b c) ∧
      N a b c ∈ Icc ⌊x + 315/100⌋ (⌊x + 315/100⌋ + 2) := by
  obtain ⟨hl,hw⟩ := eight_reduction hp hq hr hm he hpen hmax
  exact ⟨hw,three_integers hl hupper⟩

end CoordinateLaws.Optimal.Rounding
