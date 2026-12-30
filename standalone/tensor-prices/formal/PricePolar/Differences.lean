module

public import PricePolar.Degree
public import Mathlib.Tactic.Abel

/-! The additive local factors, products and iterated differences in arbitrary characteristic. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Polar

open AddMonoidAlgebra

variable {G H A : Type*} [AddCommGroup G] [AddCommGroup H] [AddCommGroup A]
variable {ι : Type*} [Fintype ι] {d : ℕ}


variable {L : ι → G →+ H} {f g : G → A}

theorem Local.add (hf : Local L f) (hg : Local L g) : Local L (f+g) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨a+b,fun v => by simp [ha,hb,Finset.sum_add_distrib]⟩

theorem Local.sub (hf : Local L f) (hg : Local L g) : Local L (f-g) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨a-b,fun v => by simp [ha,hb,Finset.sum_sub_distrib]⟩

theorem Local.single (i : ι) (h : H → A) : Local L (fun v => h (L i v)) := by
  classical
  exact ⟨fun j t => if j = i then h t else 0,fun v => by simp⟩

theorem Local.const [Nonempty ι] (a : A) : Local L (fun _ => a) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact Local.single i (fun _ => a)

theorem degree_of_table {n : ℕ} (h : DegreeLT (n+1) f)
    (x : Table ℤ G) (hx : x ∈ aug ℤ G ^ (n+1)) : eval f x = 0 :=
  (degree_iff _).mp h x hx

theorem eval_pair (f : G → A) (x y : G) :
    eval f (step ℤ x * step ℤ y) = f (x+y) - f y - f x + f 0 := by
  rw [step,step,sub_mul,mul_sub,one_mul,mul_one,← pt_sum,map_sub,map_sub,map_sub]
  have hu : eval f 1 = f 0 := by rw [← pt_zero,eval_pt]
  simp only [eval_pt,hu]
  abel

theorem pair_add (hf : DegreeLT 3 f) (x y z : G) :
    eval f (step ℤ (x+y) * step ℤ z) =
      eval f (step ℤ x * step ℤ z) + eval f (step ℤ y * step ℤ z) := by
  have he := degree_of_table (n := 2) hf (step ℤ x * step ℤ y * step ℤ z)
    (by
      rw [pow_succ,pow_two]
      exact Ideal.mul_mem_mul (Ideal.mul_mem_mul (step_mem x) (step_mem y)) (step_mem z))
  have e : step ℤ (x+y) * step ℤ z =
      step ℤ x * step ℤ z + step ℤ y * step ℤ z +
      step ℤ x * step ℤ y * step ℤ z := by
    simp only [step,pt_sum]
    ring
  rw [e,map_add,he,add_zero,map_add]

def polarForm (hf : DegreeLT 3 f) : G →+ G →+ A :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk'
    (fun y => eval f (step ℤ x * step ℤ y))
    (by
      intro y z
      rw [mul_comm,pair_add hf,mul_comm _ (step ℤ x),mul_comm _ (step ℤ x)]))
    (by
      intro x y
      ext z
      exact pair_add hf x y z)

theorem polarForm_apply (hf : DegreeLT 3 f) (x y : G) :
    polarForm hf x y = f (x+y) - f y - f x + f 0 :=
  eval_pair f x y

end PhasePrices.Polar
