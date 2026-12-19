import Mathlib.Data.List.Sort
import Mathlib.Tactic

/-! Consecutive transfer windows for separated integer-clock centers.
Cutting at the beginning of the next core suffices; midpoint cuts
are not needed for the uniform padded-boundary estimates. -/
noncomputable section
namespace PeakFlat.PeakWindows

structure Window where
  start : ℕ
  stop : ℕ
  index : ℕ

def windows (D N : ℕ) : ℕ→List ℕ→List Window
  | _, [] => []
  | t, j::rest =>
      let e := rest.head?.elim N (·*D)
      ⟨t,e,j⟩ :: windows D N e rest

theorem windows_indices (D N t : ℕ) (l : List ℕ) :
    (windows D N t l).map Window.index=l := by
  induction l generalizing t with
  | nil => rfl
  | cons j l ih => simp only [windows,List.map_cons,ih]

theorem windows_length (D N t : ℕ) (l : List ℕ) :
    (windows D N t l).length=l.length := by
  simpa only [List.length_map] using congrArg List.length (windows_indices D N t l)

theorem windows_control (D N t : ℕ) (l older : List ℕ) (hs : l.Pairwise (·<·))
    (hStart : ∀ j∈l,t≤j*D) (hEnd : ∀ j∈l,(j+1)*D≤N)
    (hOlder : ∀ j∈older,(j+1)*D≤t) :
    ∀ b∈windows D N t l, b.start≤b.index*D ∧ (b.index+1)*D≤b.stop ∧
      ∀ j∈older++l,j≠b.index→(j+1)*D≤b.start ∨ b.stop≤j*D := by
  induction l generalizing t older with
  | nil => intro b hb; simp [windows] at hb
  | cons j l ih =>
      obtain ⟨hJ,hSorted⟩ := List.pairwise_cons.mp hs
      let e := l.head?.elim N (·*D)
      have hStop : (j+1)*D≤e := by
        cases l with
        | nil => exact hEnd j List.mem_cons_self
        | cons k ks =>
            change (j+1)*D≤k*D
            exact Nat.mul_le_mul_right _ (hJ k List.mem_cons_self)
      have hNext (k : ℕ) (hk : k∈l) : e≤k*D := by
        cases l with
        | nil => simp at hk
        | cons m ms =>
          change m*D≤k*D
          rcases List.mem_cons.mp hk with he|he
          · subst k; exact le_rfl
          · exact Nat.mul_le_mul_right _ ((List.pairwise_cons.mp hSorted).1 k he).le
      intro b hb
      change b∈⟨t,e,j⟩ :: windows D N e l at hb
      rcases List.mem_cons.mp hb with rfl|hb
      · refine ⟨hStart j List.mem_cons_self,hStop,?_⟩
        intro k hk he
        rcases List.mem_append.mp hk with hm|hm
        · exact Or.inl (hOlder _ hm)
        · exact Or.inr (hNext _ ((List.mem_cons.mp hm).resolve_left he))
      · obtain ⟨hb₁,hb₂,H⟩ := ih e (older++[j]) hSorted hNext
          (fun k hk=>hEnd k (List.mem_cons_of_mem _ hk))
          (fun k hk=>by
            rcases List.mem_append.mp hk with hOld|hNew
            · exact (hOlder _ hOld).trans ((hStart j List.mem_cons_self).trans
                ((Nat.mul_le_mul_right _ (Nat.le_succ j)).trans hStop))
            · have H := List.mem_singleton.mp hNew
              simpa only [H] using hStop)
          b hb
        refine ⟨hb₁,hb₂,?_⟩
        intro k hk he
        apply H k _ he
        simpa only [List.append_assoc,List.singleton_append] using hk

theorem windows_lengths_sum (D N t : ℕ) (l : List ℕ) (hs : l.Pairwise (·<·)) (hne : l≠[])
    (hStart : ∀ j∈l,t≤j*D) (hEnd : ∀ j∈l,(j+1)*D≤N) :
    ((windows D N t l).map (fun b=>b.stop-b.start)).sum=N-t := by
  induction l generalizing t with
  | nil => contradiction
  | cons j l ih =>
      cases l with
      | nil =>
          change (N-t)+0=N-t
          exact Nat.add_zero _
      | cons k ks =>
          have hSorted := (List.pairwise_cons.mp hs).2
          have hNext (m : ℕ) (hm : m∈k::ks) : k*D≤m*D := by
            rcases List.mem_cons.mp hm with rfl|h
            · exact le_rfl
            · exact Nat.mul_le_mul_right _ ((List.pairwise_cons.mp hSorted).1 m h).le
          have hT : t≤k*D := hStart k (by simp)
          have hN : k*D≤N := (Nat.mul_le_mul_right _ (Nat.le_succ k)).trans (hEnd k (by simp))
          have H := ih (k*D) hSorted (by simp) hNext
            (fun m hm=>hEnd m (List.mem_cons_of_mem _ hm))
          change (k*D-t)+((windows D N (k*D) (k::ks)).map
            (fun b=>b.stop-b.start)).sum=N-t
          rw [H]
          omega

#print axioms windows_control
#print axioms windows_lengths_sum
end PeakFlat.PeakWindows
