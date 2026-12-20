import RealMultipliers.SpeedForcing
import RealMultipliers.Exchange

/-! A finite collection of slots, each followed by the same guard. An
offset-dependent permutation of the slots suffices for matching all counts. -/
noncomputable section
namespace RealMultipliers.Rows
open Blocks Finset
variable {X ι : Type*} {f g : X → List ι} {k j N : ℕ} {G : List ι}

def row (f : X → List ι) (G : List ι) (l : List X) : List ι :=
  l.flatMap (fun x => f x ++ G)

@[simp] theorem row_nil (f : X → List ι) (G : List ι) : row f G [] = [] := rfl

theorem row_cons (x : X) (l : List X) :
    row f G (x::l) = f x ++ (G ++ row f G l) := by
  simp only [row, List.flatMap_cons, List.append_assoc]

theorem row_length (hf : ∀ x, (f x).length = N) (G : List ι) (l : List X) :
    (row f G l).length = (N + G.length) * l.length := by
  induction l with
  | nil => simp
  | cons x l ih => rw [row_cons, List.length_append, hf, List.length_append, ih,
      List.length_cons, Nat.mul_succ]; omega

theorem row_swaps (h : ∀ x, Swaps 1 (f x) (g x)) (G : List ι) (l : List X) :
    Swaps l.length (row f G l) (row g G l) := by
  induction l with
  | nil => exact Swaps.refl _
  | cons x l ih =>
    rw [row_cons, row_cons, List.length_cons, Nat.add_comm]
    have he : Swaps l.length (G ++ row f G l) (G ++ row g G l) := by
      simpa using ih.context G []
    exact (h x).append he

theorem row_initial (h : ∀ x, (f x).take k = (g x).take k)
    (hl : ∀ x, (f x).length = (g x).length) (G : List ι) (l : List X) :
    (row f G l).take k = (row g G l).take k := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [row_cons, row_cons]
    exact prefix_append (h x) (hl x) (prefix_under ih _)

theorem row_balance [DecidableEq ι] (h : ∀ x, (f x).take k = (g x).take k)
    (hl : ∀ x, (f x).length = (g x).length) (hg : k ≤ G.length) (hj : j ≤ k)
    (z b : List ι) (l : List X) :
    (starts j (row f G l) z).count b +
        (l.map fun x => (starts j (g x) G).count b).sum =
      (starts j (row g G l) z).count b +
        (l.map fun x => (starts j (f x) G).count b).sum := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have hp := row_initial h hl G l
    have hlen : (row f G l).length = (row g G l).length := by
      clear ih hp
      induction l with
      | nil => rfl
      | cons y l ih => simp only [row_cons, List.length_append, hl, ih]
    have e := prefix_append (shorter hp hj) hlen (show z.take j = z.take j from rfl)
    rw [row_cons, row_cons, starts_append, starts_append j G (row f G l),
      starts_append j (g x), starts_append j G (row g G l),
      List.append_assoc G (row f G l), List.append_assoc G (row g G l),
      starts_congr (List.take_append_of_le_length (hj.trans hg)) (f x),
      starts_congr (List.take_append_of_le_length (hj.trans hg)) (g x), starts_congr e G]
    simp only [List.count_append, List.map_cons, List.sum_cons]
    omega

def one_count [BEq ι] (x : Option ι) (b : ι) : ℕ := x.toList.count b

theorem count_positions [BEq ι] (w : List ι) (b : ι) :
    w.count b = ∑ i ∈ range w.length, one_count w[i]? b := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.length_cons, sum_range_succ', List.count_cons, ih]
    simp only [one_count, List.getElem?_cons_zero, Option.toList_some, List.getElem?_cons_succ,
      List.count_cons, List.count_nil, Nat.zero_add]

theorem equal_positions [Fintype X] [BEq ι] (F G : X → List ι)
    (hF : ∀ x, (F x).length = N) (hG : ∀ x, (G x).length = N)
    (h : ∀ i < N, ∃ E : X ≃ X, ∀ x, (F x)[i]? = (G (E x))[i]?) (b : ι) :
    ∑ x, (F x).count b = ∑ x, (G x).count b := by
  simp_rw [count_positions, hF, hG]
  rw [sum_comm, sum_comm (s := univ)]
  apply sum_congr rfl
  intro i hi
  obtain ⟨E, he⟩ := h i (mem_range.mp hi)
  exact sum_equiv E (by simp) (by simp [he])

theorem row_matched [Fintype X] (hf : ∀ x, (f x).length = N)
    (hg : ∀ x, (g x).length = N)
    (hp : ∀ x, (f x).take k = (g x).take k) (hG : k ≤ G.length)
    (hmatch : ∀ j ≤ k, ∀ i < N, ∃ E : X ≃ X, ∀ x,
       ((f x ++ G).drop i).take j = ((g (E x) ++ G).drop i).take j) :
    Matched k (row f G univ.toList) (row g G univ.toList) := by
  classical
  have hl : ∀ x, (f x).length = (g x).length := fun x => (hf x).trans (hg x).symm
  refine ⟨(row_length hf G _).trans (row_length hg G _).symm, row_initial hp hl _ _, ?_⟩
  intro j hj z
  apply List.perm_iff_count.mpr
  intro b
  have e := row_balance hp hl hG hj z b univ.toList
  rw [← List.sum_toFinset _ (nodup_toList _), ← List.sum_toFinset _ (nodup_toList _),
    toList_toFinset] at e
  have he : ∑ x, (starts j (f x) G).count b = ∑ x, (starts j (g x) G).count b := by
    apply equal_positions (N := N) (fun x => starts j (f x) G) (fun x => starts j (g x) G)
      (fun x => by rw [starts_length, hf]) (fun x => by rw [starts_length, hg])
    intro i hi
    obtain ⟨E, hE⟩ := hmatch j hj i hi
    refine ⟨E, fun x => ?_⟩
    rw [starts_get _ _ (show i < (f x).length by rwa [hf]),
        starts_get _ _ (show i < (g (E x)).length by rwa [hg]), hE]
  rw [he] at e
  exact Nat.add_right_cancel e

end RealMultipliers.Rows
