import CutOverlaps.HistorySetsFree

/-! There are no nonempty identity spellings. Commuting equal
products then upgrade equal-length freeness to full freeness. -/

noncomputable section
open Set Filter Topology RealMultipliers MobiusOverlaps.Cuts
open scoped Classical Pointwise
namespace CutOverlaps.History.Sets
open DistinctPressure.Pressure
variable {A : Type*} {f : A → ℂ → ℂ} {Ω K : Set ℂ} {o x y : ℂ} {n m : ℕ}
    {a b : Function.End Ω}


variable [Fintype A] [Nonempty A] {F : OpenFamily Ω f} {s t : ℝ}

variable {L d k : ℕ} {u v z : Function.End Ω}
variable {E : Finset (Function.End Ω)} {D : ℝ}

omit [Fintype A] [Nonempty A] in
theorem read_one (F : OpenFamily Ω f) {w : List A} (eq : read F w = 1) : w = [] := by
  by_contra ne
  obtain ⟨p,hp⟩ := F.conn.nonempty
  obtain ⟨i,moved⟩ := F.moves p hp
  have fixed {z} (hz : z ∈ Ω) : RealMultipliers.word f w z = z :=
    (read_word F w hz).symm.trans ((act_ext.mpr eq hz).trans (act_one hz))
  obtain ⟨x,_,unique⟩ := (F.fixed_point w ne).1
  have hi := (F.letter i).maps hp
  exact moved ((unique _ ⟨hi,fixed hi⟩).trans (unique _ ⟨hp,fixed hp⟩).symm)

theorem Free.semigroup (F : OpenFamily Ω f) (free : Free Ω f) : Function.Injective (read F) := by
  have remove (u v : List A) (same : read F u = read F (u ++ v)) : u ++ v = u := by
    rw [read_append] at same
    have eq : read F v = 1 := left_cancel (read_mem F u) (same.symm.trans (mul_one _).symm)
    rw [read_one F eq,List.append_nil]
  intro u v eq
  have both : u ++ v = v ++ u :=
    free.lists F (by simp [Nat.add_comm]) (by rw [read_append,read_append,eq])
  rcases List.append_eq_append_iff.mp both with ⟨w,rfl,_⟩ | ⟨w,rfl,_⟩
  · exact (remove u w eq).symm
  exact remove v w eq.symm

omit [Nonempty A] in
theorem Chosen.semigroup (good : Chosen E D) (sub : E ⊆ level F n) (hn : 0 < n) :
    Function.Injective (fun w : List ↥E => (w.map Subtype.val).prod) := by
  letI := Finset.nonempty_coe_sort.mpr good.live
  have eq : domainLetter (good.open_family sub hn) = fun i => i.val := by
    funext i z
    exact Subtype.ext (at_point i.val z.property)
  have free := good.free_family.semigroup (good.open_family sub hn)
  unfold read at free
  simp only [eq] at free
  exact free

end CutOverlaps.History.Sets
