import SeparatedIndicators.Spread

/-!
The q = 2 support inequalities in the geometric window. Indices are
edges, including the two zero-probability sentinels. R is the extra
load on a label when its incoming edge is in the matching.
-/

noncomputable section
namespace SeparatedIndicators.Window
open Finset

variable {α : Type} [Fintype α]

def reward (E : α → Prop) (x : ℝ) (a : α) : ℝ := by
  classical
  exact if E a then x else 0

def suffix (incoming outgoing : α → Prop) (R t w V : ℝ) (a : α) : ℝ :=
  V + reward incoming R a - reward outgoing (t*w*V) a

theorem reward_mean (π : α → ℝ) (E : α → Prop) (x : ℝ) :
    ∑ a, π a*reward E x a = chance π E*x := by
  classical
  rw [chance,sum_mul]
  refine sum_congr rfl (fun a _ => ?_)
  by_cases h : E a <;> simp [reward,h]

theorem suffix_mean {π : α → ℝ} {I O : α → Prop} {R t w V B : ℝ}
    (hs : ∑ a, π a = 1)
    (hb : B = V + chance π I*R - t*(chance π O*(w*V))) :
    ∑ a, π a*suffix I O R t w V a = B := by
  simp only [suffix,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib]
  rw [reward_mean,reward_mean,← sum_mul,hs,hb]
  ring

omit [Fintype α] in
theorem suffix_out {I O : α → Prop} {R t w V : ℝ}
    (hs : ∀ a, I a → ¬ O a) (ht : w^2+2*w*t = 1)
    {a : α} (ha : O a) : suffix I O R t w V a = w*((w+t)*V) := by
  have hn : ¬I a := fun hi => hs a hi ha
  simp only [suffix,reward,if_pos ha,if_neg hn]
  linarith only [congrArg (fun x : ℝ => x*V) ht]

theorem singleton_mean {π : α → ℝ} {I O : α → Prop} {R t w V B : ℝ}
    (hs : ∑ a, π a = 1)
    (hb : B = V + chance π I*R - t*(chance π O*(w*V))) :
    ∑ a, π a*(suffix I O R t w V a - reward O (w*((w+t)*V)) a)
      = B - (w+t)*(chance π O*(w*V)) := by
  simp only [mul_sub,sum_sub_distrib]
  rw [suffix_mean hs hb,reward_mean]
  ring

theorem gapped_mean {π : α → ℝ} {I O L : α → Prop}
    {R t w V B b x W Θ s : ℝ} {g : α → ℝ}
    (hπ : ∀ a, 0 ≤ π a) (hs : ∑ a, π a = 1)
    (ha : ∀ a, I a → ¬ O a) (ht : w^2+2*w*t = 1)
    (hj : chance π (fun a => O a ∧ L a) ≤ chance π O/5)
    (hb : B = V + chance π I*R - t*(chance π O*(w*V)))
    (he : chance π O ≤ Θ) (hc : 1 ≤ B-Θ*(w*((w+t)*V)))
    (hx : 0 ≤ x) (hw : 0 ≤ W) (hm : x*b^2/2 ≤ 4/5*Θ*W)
    (hfull : s ≤ B) (hgap : s ≤ Real.sqrt (1+x^2*b^2))
    (h0 : ∀ a, 0 ≤ g a)
    (hn : ∀ a, ¬O a → suffix I O R t w V a ≤ g a)
    (hl : ∀ a, ¬L a → x*W ≤ g a) :
    s ≤ ∑ a, π a*g a := by
  classical
  have hθ : 0 ≤ chance π O := by
    rw [chance]
    exact sum_nonneg (fun a _ => by split <;> simp [hπ])
  refine (gap_pattern hx hθ he hfull hgap hc hm).trans ?_
  rw [mul_assoc (4/5 : ℝ) x W]
  refine support_average π O L hπ (mul_nonneg hx hw) (suffix_mean hs hb)
    (show _ = chance π O from rfl) ?_ hn ?_ ?_
  · convert hj using 1
    rw [chance]
    apply sum_congr rfl
    intro a _
    by_cases h : O a ∧ L a <;> simp [h]
  · intro a ho
    rw [suffix_out ha ht ho,sub_self]
    exact h0 a
  · intro a ho hl'
    rw [suffix_out ha ht ho,sub_self,zero_add]
    exact hl a hl'

end SeparatedIndicators.Window
