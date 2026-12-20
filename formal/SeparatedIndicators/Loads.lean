import SeparatedIndicators.Pattern

/-!
A matched load is zero on an outgoing swap, receives the preceding
load on an incoming swap, and is unchanged otherwise. These assertions
do not require the probability of either event to be positive.
-/

noncomputable section
namespace SeparatedIndicators.Window
open Finset

variable {α : Type}

def load (I O : α → Prop) (R t w V : ℝ) (a : α) :=
  suffix I O R t w V a - reward O (w*((w+t)*V)) a

theorem load_out {I O : α → Prop} {R t w V : ℝ}
    (hs : ∀ a, I a → ¬O a) (ht : w^2+2*w*t = 1)
    {a : α} (ha : O a) : load I O R t w V a = 0 := by
  rw [load,suffix_out hs ht ha]
  simp [reward,ha]

theorem load_keep {I O : α → Prop} {R t w V : ℝ}
    {a : α} (ha : ¬O a) : load I O R t w V a = suffix I O R t w V a := by
  simp [load,reward,ha]

theorem load_lower {I O : α → Prop} {R t w V : ℝ}
    (hr : 0 ≤ R) {a : α} (ha : ¬O a) :
    V ≤ load I O R t w V a := by
  by_cases hi : I a <;> simp [load,suffix,reward,ha,hi,hr]

theorem load_nonneg {I O : α → Prop} {R t w V : ℝ}
    (hs : ∀ a, I a → ¬O a) (ht : w^2+2*w*t = 1)
    (hr : 0 ≤ R) (hv : 0 ≤ V) (a : α) :
    0 ≤ load I O R t w V a := by
  by_cases h : O a
  · exact (load_out hs ht h).ge
  · exact hv.trans (load_lower hr h)

variable [Fintype α]

theorem load_single {π : α → ℝ} {I O : α → Prop} {R t w V B : ℝ}
    (hs : ∑ a, π a = 1)
    (hb : B = V + chance π I*R - t*(chance π O*(w*V)))
    (he : 1 ≤ B-(w+t)*(chance π O*(w*V))) :
    1 ≤ ∑ a, π a*load I O R t w V a :=
  he.trans_eq (singleton_mean hs hb).symm

theorem load_gap {π : α → ℝ} {I O J L : α → Prop}
    {R T t w V B b x W Θ s : ℝ}
    (hπ : ∀ a, 0 ≤ π a) (hs : ∑ a, π a = 1)
    (ha : ∀ a, I a → ¬O a) (ht : w^2+2*w*t = 1)
    (hj : chance π (fun a => O a ∧ L a) ≤ chance π O/5)
    (hb : B = V + chance π I*R - t*(chance π O*(w*V)))
    (he : chance π O ≤ Θ) (hc : 1 ≤ B-Θ*(w*((w+t)*V)))
    (hv : 0 ≤ V) (hr : 0 ≤ R) (hu : 0 ≤ T)
    (hx : 0 ≤ x) (hw : 0 ≤ W) (hm : x*b^2/2 ≤ 4/5*Θ*W)
    (hfull : s ≤ B) (hgap : s ≤ Real.sqrt (1+x^2*b^2)) :
    s ≤ ∑ a, π a * max (load I O R t w V a) (x*load J L T t w W a) := by
  refine gapped_mean hπ hs ha ht hj hb he hc hx hw hm hfull hgap ?_ ?_ ?_
  · intro a
    exact le_max_of_le_left (load_nonneg ha ht hr hv a)
  · intro a hn
    exact le_max_of_le_left (load_keep hn).ge
  · intro a hn
    exact le_max_of_le_right (mul_le_mul_of_nonneg_left (load_lower hu hn) hx)

theorem load_next {π : α → ℝ} {I O L : α → Prop}
    {R t w V W B : ℝ}
    (hπ : ∀ a, 0 ≤ π a) (hs : ∑ a, π a = 1)
    (ha : ∀ a, I a → ¬O a) (hl : ∀ a, O a → ¬L a)
    (ht : w^2+2*w*t = 1)
    (hb : B = V + chance π I*R - t*(chance π O*(w*V)))
    (he : chance π O*(W-t*V) = 0) :
    B ≤ ∑ a, π a * max (load I O R t w V a) (w*load O L (w*V) t w W a) := by
  have hmean : (∑ a, π a*(suffix I O R t w V a + reward O (w*(W-t*V)) a)) = B := by
    simp only [mul_add,sum_add_distrib]
    rw [suffix_mean hs hb,reward_mean]
    linarith only [congrArg (fun x : ℝ => w*x) he]
  rw [← hmean]
  refine sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left ?_ (hπ a))
  by_cases ho : O a
  · apply le_max_of_le_right
    rw [suffix_out ha ht ho,load_keep (hl a ho)]
    simp only [suffix,reward,if_pos ho,if_neg (hl a ho)]
    exact le_of_eq (by ring)
  · apply le_max_of_le_left
    rw [load_keep ho]
    simp [reward,ho]

end SeparatedIndicators.Window
