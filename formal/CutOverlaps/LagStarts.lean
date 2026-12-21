import CutOverlaps.LagDraws

/-! The first half of the starts in blocks of length 4 n.
The other half of the independent offsets remain available
to the exceptional-set rule. -/

noncomputable section
open Finset
namespace CutOverlaps.Lags.Draws

variable {n m : ℕ}

def slot (k : Fin m) : Fin (2*m) := ⟨k.val,by omega⟩

def start (u : Space n m) (k : Fin m) := 4*n*k.val + n + (u (slot k)).val

def samples (u : Space n m) := univ.image (start u)

theorem slot_inj : Function.Injective (slot (m := m)) :=
  fun _ _ h => Fin.ext (congrArg (fun k : Fin (2*m) => k.val) h)

theorem ordered (u v : Space n m) {k l : Fin m} (lt : k < l) :
    start u k < start v l := by
  have le := Nat.mul_le_mul_left (4*n) (show k.val+1 ≤ l.val from lt)
  unfold start
  nlinarith only [le,(u (slot k)).isLt,Nat.zero_le (v (slot l)).val]

theorem decode {u v : Space n m} {k l : Fin m} (eq : start u k = start v l) :
    k = l ∧ u (slot k) = v (slot l) := by
  rcases lt_trichotomy k l with lt|same|gt
  · exact False.elim ((ordered u v lt).ne eq)
  · subst l
    exact ⟨rfl,Fin.ext (Nat.add_left_cancel eq)⟩
  exact False.elim ((ordered v u gt).ne eq.symm)

theorem cardinal (u : Space n m) : (samples u).card = m := by
  have inj : Function.Injective (start u) := fun _ _ h => (decode h).1
  rw [samples,card_image_of_injective _ inj,card_univ,Fintype.card_fin]

theorem subset (u : Space n m) : samples u ⊆ range (8*n*m) := by
  intro i hi
  obtain ⟨k,_,rfl⟩ := mem_image.mp hi
  apply mem_range.mpr
  have le := Nat.mul_le_mul_left (4*n) (show k.val+1 ≤ m from k.isLt)
  unfold start
  nlinarith only [le,(u (slot k)).isLt,Nat.zero_le (n*m)]

theorem unique {u v : Space n m} {k : Fin m} (h : start u k ∈ samples v) :
    v (slot k) = u (slot k) := by
  obtain ⟨l,_,eq⟩ := mem_image.mp h
  obtain ⟨rfl,eq⟩ := decode eq
  exact eq

theorem sparse (pos : 0 < n) (m : ℕ) (i j : ℕ) (lt : i < j) :
    (∑ u : Space n m, if i ∈ samples u ∧ j ∈ samples u then prob n m u else 0) ≤
      1/((n:ℝ)*n) := by
  by_cases hit : ∃ u : Space n m, i ∈ samples u ∧ j ∈ samples u
  · obtain ⟨u,hi,hj⟩ := hit
    obtain ⟨k,_,rfl⟩ := mem_image.mp hi
    obtain ⟨l,_,rfl⟩ := mem_image.mp hj
    have ne : slot k ≠ slot l := fun e => lt.ne (congrArg (start u) (slot_inj e))
    let a := (u (slot k),u (slot l))
    refine le_trans ?_ (marginal ne a pos).le
    unfold pairMass
    refine sum_le_sum ?_
    intro v _
    by_cases both : start u k ∈ samples v ∧ start u l ∈ samples v
    · have same : restrictTwo (slot k) (slot l) v = a :=
        Prod.ext (unique both.1) (unique both.2)
      rw [if_pos both,if_pos same]
    rw [if_neg both]
    split
    · unfold prob
      positivity
    exact le_rfl
  push Not at hit
  have none (u : Space n m) : ¬(i ∈ samples u ∧ j ∈ samples u) :=
    fun h => hit u h.1 h.2
  simp only [none,if_false,sum_const_zero]
  positivity

def plan (pos : 0 < n) (m : ℕ) : Schedule (Space n m) (8*n*m) n m where
  prob := prob n m
  nn _ := by unfold prob; positivity
  total := total pos m
  starts := samples
  inside := subset
  size := cardinal
  sparse := sparse pos m

end CutOverlaps.Lags.Draws
