module

public import PriceProfile.Alternating

/-!
# Corner expansion of the oriented integral

The selected set consists of upper endpoints. Thus the integration
sign is the alternating sign times a global factor (−1)^dimension.
The corner formula works for a partial list of coordinates, leaving
unlisted coordinates fixed at the base point.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Profile

open Finset Function

variable {ι : Type*} [DecidableEq ι]

/-- Endpoints a,b are read from the original vectors, never from x. -/
def corner (a b : Point ι) (s A : Finset ι) (x : Point ι) : Point ι :=
  fun j => if j ∈ A then b j else if j ∈ s then a j else x j

variable (a b : Point ι)

theorem corner_lower {s A : Finset ι} {i : ι} (hi : i ∉ s) (x : Point ι) :
    corner a b s A (update x i (a i)) = corner a b (insert i s) A x := by
  funext j
  by_cases he : j = i
  · subst j
    simp [corner,hi]
  simp [corner,he]

theorem corner_upper {s A : Finset ι} {i : ι} (hi : i ∉ s) (hA : A ⊆ s) (x : Point ι) :
    corner a b s A (update x i (b i)) = corner a b (insert i s) (insert i A) x := by
  funext j
  by_cases he : j = i
  · subst j
    have hn : i ∉ A := fun h => hi (hA h)
    simp [corner,hi,hn]
  simp [corner,he]

theorem boundary_corners (F : FieldOn ι) {L : List ι} (hn : L.Nodup) (x : Point ι) :
    boundary a b L F x = (-1 : ℝ)^L.length *
      alternating L.toFinset (fun A => F (corner a b L.toFinset A x)) := by
  induction L generalizing x with
  | nil =>
    have he : corner a b ∅ ∅ x = x := by
      funext i
      simp [corner]
    simp [boundary,alternating,he]
  | cons i L ih =>
    obtain ⟨hi,hL⟩ := List.nodup_cons.mp hn
    have hi' : i ∉ L.toFinset := by simpa using hi
    have hupper :
        alternating L.toFinset (fun A => F (corner a b L.toFinset A (update x i (b i)))) =
        alternating L.toFinset
          (fun A => F (corner a b (insert i L.toFinset) (insert i A) x)) := by
      refine sum_congr rfl fun A hA => ?_
      simp only [corner_upper a b hi' (mem_powerset.mp hA)]
    rw [boundary,ih hL,ih hL,List.toFinset_cons,alternating_insert hi',hupper,
      List.length_cons,pow_succ]
    simp only [corner_lower a b hi']
    ring

variable [Fintype ι]

/-- A simultaneous selection among the original endpoints. -/
def select (A : Finset ι) : Point ι := fun i => if i ∈ A then b i else a i

theorem Mixed.corners {L : List ι} {F G : FieldOn ι} (h : Mixed L F G)
    (hn : L.Nodup) (ha : L.toFinset = univ) (x : Point ι) :
    rectangle a b L G x =
      (-1 : ℝ)^(Fintype.card ι) * alternating univ (fun A => F (select a b A)) := by
  have he : L.length = Fintype.card ι := by
    rw [← List.toFinset_card_of_nodup hn,ha,card_univ]
  rw [h.integral hn,boundary_corners a b F hn,ha,he]
  have hc (A : Finset ι) : corner a b univ A x = select a b A := by
    funext i
    simp [corner,select]
  simp only [hc]

end PhasePrices.Profile
