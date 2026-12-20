import PriorityChains.Divided
import PriorityChains.Model

/-!
Positive recursions for the two signed differences, before normalization.
Only node positivity and distinctness enter. In particular no integration
identity, regularity of divided differences or analytic extension is used.
-/

noncomputable section
namespace PriorityChains

def increment (xs : List ℝ) (a : ℝ) := -chain Real.sqrt xs a

theorem chain_const (c b : ℝ) (xs : List ℝ) (a : ℝ) :
    chain (fun _ => c) (b::xs) a = 0 := by
  induction xs generalizing a b with
  | nil => simp [chain,step]
  | cons x xs ih => rw [chain,step,ih,ih,sub_self,zero_div]

theorem chain_id_one {a b : ℝ} (h : a ≠ b) : chain id [b] a = -1 := by
  rw [chain,chain,step,id,id]
  field_simp [sub_ne_zero.mpr h.symm]
  ring

theorem chain_id_long {a b c : ℝ} {xs : List ℝ} (h : (a::b::c::xs).Nodup) :
    chain id (b::c::xs) a = 0 := by
  induction xs generalizing a b c with
  | nil =>
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at h
    rw [chain,step,chain_id_one h.1.2,chain_id_one h.2.1,sub_self,zero_div]
  | cons x xs ih =>
    obtain ⟨ha,hb⟩ := List.nodup_cons.mp h
    have hac : (a::c::x::xs).Nodup :=
      List.nodup_cons.mpr ⟨fun hm => ha (List.mem_cons_of_mem _ hm),
        (List.nodup_cons.mp hb).2⟩
    rw [chain,step,ih hac,ih hb,sub_self,zero_div]

theorem increment_pair {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a ≠ b) :
    (Real.sqrt a+Real.sqrt b)*increment [b] a = 1 := by
  have hh : chain (fun x => Real.sqrt x * Real.sqrt x) [b] a = -1 := by
    refine Eq.trans (chain_agree (g := id) ?_) (chain_id_one h)
    intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl
    · exact Real.mul_self_sqrt ha.le
    · exact Real.mul_self_sqrt hb.le
  rw [chain_product,tails,tails,show chain Real.sqrt [] = Real.sqrt from rfl] at hh
  rw [increment]
  linarith only [hh]

theorem increment_long {a b z : ℝ} {xs : List ℝ}
    (hpos : ∀ x ∈ a::b::(xs++[z]), 0 < x) (hd : (a::b::(xs++[z])).Nodup) :
    (Real.sqrt a+Real.sqrt z)*increment (b::(xs++[z])) a =
      middle (fun ys => increment ys a) increment (b::(xs++[z])) := by
  have hh : chain (fun x => Real.sqrt x * Real.sqrt x) (b::(xs++[z])) a = 0 := by
    refine Eq.trans (chain_agree (g := id) ?_) ?_
    · intro x hx
      exact Real.mul_self_sqrt (hpos x hx).le
    · cases xs <;> exact chain_id_long hd
  rw [chain_product,← List.cons_append,tails_last,show chain Real.sqrt [] = Real.sqrt from rfl] at hh
  unfold increment
  rw [(middle_minus (fun ys => chain Real.sqrt ys a) (chain Real.sqrt) _).1,
    ← List.cons_append]
  linarith only [hh]

theorem kernel_long {a z : ℝ} {xs : List ℝ}
    (hpos : ∀ x ∈ a::(xs++[z]), 0 < x) :
    Real.sqrt z*chain kernel (xs++[z]) a =
      kernel a * increment (xs++[z]) a +
        middle (fun ys => chain kernel ys a) increment (xs++[z]) := by
  have hh : chain (fun x => kernel x * Real.sqrt x) (xs++[z]) a = 0 := by
    refine Eq.trans (chain_agree (g := fun _ => 1) ?_) ?_
    · intro x hx
      unfold kernel
      exact div_mul_cancel₀ _ (Real.sqrt_pos.mpr (hpos x hx)).ne'
    · cases xs <;> exact chain_const _ _ _ _
  rw [chain_product,tails_last,show chain Real.sqrt [] = Real.sqrt from rfl] at hh
  unfold increment
  rw [(middle_minus (fun ys => chain kernel ys a) (chain Real.sqrt) _).2]
  linarith only [hh]

end PriorityChains
