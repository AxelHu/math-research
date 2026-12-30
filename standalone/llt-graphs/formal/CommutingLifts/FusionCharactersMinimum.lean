module
public import CommutingLifts.FusionCharactersTrace
public import CommutingLifts.FusionCharactersInterlace

/-!
# Interval elimination computes the directed forest minimum, including correction costs
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace FusionCharacters

open Finset
open scoped Classical

open Forest

namespace Network

variable {ι : Type*} [Fintype ι] [Nonempty ι]
  {D : Option ι → Option ι → ℤ} {p u : Option ι → ℤ}
  {A : ι → Prop} {d : ℤ}

def rankAt (D : Option ι → Option ι → ℤ) (u : Option ι → ℤ) :=
  index D (fun i => u (some i)) (u none)

theorem trace_insert (hd : Closed D p) (h : Legal D p u)
    (step : Trace A (twice (cut D (rankAt D u)) (fun i => u (some i))) (2*d)) :
    Trace (more A) (twice D u) (2*(rankAt D u + d)) := by
  have k : 2*rankAt D u = univ.inf' univ_nonempty (fun i => twice D u none (some i)) :=
    min_out h hd
  obtain ⟨t,_,ht⟩ := exists_mem_eq_inf' univ_nonempty (fun i => twice D u none (some i))
  have c : Cheapest (twice D u) (2*rankAt D u) t := by
    refine ⟨fun i => ?_, ht.symm.trans k.symm⟩
    rw [k]
    exact inf'_le _ (mem_univ i)
  rw [Int.mul_add]
  apply Trace.remove c
  have eq : twice (cut D (rankAt D u)) (fun i => u (some i)) =
      reduced (twice D u) (2*rankAt D u) := by
    ext i j
    exact shortcut D u hd _ i j
  rwa [eq] at step

end Network

namespace Forest

variable {ι : Type*} [Fintype ι] {A : ι → Prop} {d : ℤ}
  {c : ι → ι → ℤ}

def correction (A : ι → Prop) (b : ι → ℤ) := ∑ i, if A i then b i else 0

theorem bill_add (A : ι → Prop) (c : ι → ι → ℤ) (b : ι → ℤ) (f : ι → ι) :
    bill A (fun i j => c i j + b i) f = bill A c f + correction A b := by
  unfold bill correction
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => by split_ifs <;> simp

theorem Trace.minimum (h : Trace A c d) (b : ι → ℤ) :
    IsLeast {r : ℤ | ∃ f, Good A f ∧ bill A (fun i j => c i j + b i) f = r}
      (d + correction A b) := by
  constructor
  · obtain ⟨f,hf,hb⟩ := (h.budget d).mpr le_rfl
    have a := (h.budget (bill A c f)).mp ⟨f,hf,le_rfl⟩
    exact ⟨f,hf,(bill_add A c b f).trans (by omega)⟩
  · rintro r ⟨f,hf,rfl⟩
    have a := (h.budget (bill A c f)).mp ⟨f,hf,le_rfl⟩
    rw [bill_add]
    omega

end Forest

end FusionCharacters

end
end CommutingLifts
