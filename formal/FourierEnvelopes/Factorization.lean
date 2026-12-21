import FourierEnvelopes.Interactions

/-!
# Intersections and their free variables

Disjoint constraints factor exactly. In particular a partial pairing
contributes its product of contractions times the unpaired row sums.
-/

namespace FourierEnvelopes

noncomputable section
open Finset SemigroupLimits
open scoped Classical

variable {J A : Type*} [Fintype J] [DecidableEq J] [Fintype A]
variable (d : A) (k : A → ℤ) (v : J → A → ℂ) (E : Finset (Finset J))

def restricted (x : J → A) : ℂ :=
  if Satisfies k E x then ∏ i ∈ touched E, v i (x i) else 0

def activeSum : ℂ := ∑ x ∈ pinned d (touched E), restricted k v E x

def unpaired : ℂ := ∏ i ∈ (univ \ touched E), ∑ a, v i a

def intersection : ℂ := ∑ x with Satisfies k E x, ∏ i, v i (x i)

omit [Fintype J] [Fintype A] in
theorem restricted_local : LocalOn (touched E) (restricted k v E) := by
  intro x y hxy
  have he : Satisfies k E x ↔ Satisfies k E y :=
    ⟨fun h => h.local_eq hxy, fun h => h.local_eq (fun i hi => (hxy i hi).symm)⟩
  unfold restricted
  rw [he]
  split
  · exact prod_congr rfl fun i hi => congrArg (v i) (hxy i hi)
  · rfl

theorem intersection_eq : intersection k v E = activeSum d k v E * unpaired v E := by
  let s := touched E
  let t := univ \ s
  have hst : Disjoint s t := disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hj).2 hi
  have hu : s ∪ t = univ := union_sdiff_of_subset (subset_univ _)
  let g (x : J → A) := ∏ i ∈ t, v i (x i)
  have hg : LocalOn t g := by
    intro x y hxy
    exact prod_congr rfl fun i hi => congrArg (v i) (hxy i hi)
  calc
    _ = ∑ x ∈ pinned d (s ∪ t), restricted k v E x * g x := by
      rw [hu, pinned_univ, intersection, sum_filter]
      refine sum_congr rfl fun x _ => ?_
      unfold restricted
      split
      · calc
          _ = ∏ i ∈ s ∪ t, v i (x i) := by rw [hu]
          _ = _ := prod_union hst
      · exact (zero_mul _).symm
    _ = _ := by
      rw [split_pinned _ _ _ hst _ _ (restricted_local _ _ _) hg]
      exact congrArg (activeSum d k v E * ·) (pinned_sum d t v)

omit [Fintype J] [Fintype A] in
theorem active_insert_point {e : Finset J} (hd : Disjoint e (touched E)) (x : J → A) :
    restricted k v (insert e E) x = restricted k v {e} x * restricted k v E x := by
  have he : Satisfies k (insert e E) x ↔ Satisfies k {e} x ∧ Satisfies k E x := by
    simp [Satisfies]
  have hs : touched ({e} : Finset (Finset J)) = e := by ext; simp
  unfold restricted
  rw [he, touched_insert, prod_union hd, hs]
  by_cases h₁ : Satisfies k {e} x <;> by_cases h₂ : Satisfies k E x <;> simp [h₁, h₂]

theorem active_insert {e : Finset J} (hd : Disjoint e (touched E)) :
    activeSum d k v (insert e E) = activeSum d k v {e} * activeSum d k v E := by
  have hs : touched ({e} : Finset (Finset J)) = e := by ext; simp
  have hd' : Disjoint (touched {e}) (touched E) := hs.symm ▸ hd
  unfold activeSum
  simp_rw [active_insert_point k v E hd]
  rw [← split_pinned _ _ _ hd' _ _ (restricted_local _ _ _) (restricted_local _ _ _)]
  rw [touched_insert, hs]

theorem pairing_value (h : Pairing E) :
    activeSum d k v E = ∏ e ∈ E, activeSum d k v {e} := by
  induction E using Finset.induction_on with
  | empty =>
    have hs : touched (∅ : Finset (Finset J)) = ∅ := by ext; simp
    simp [activeSum, restricted, hs, Satisfies]
  | @insert e E he ih =>
    have hd : Disjoint e (touched E) := by
      rw [disjoint_left]
      intro i hi hi'
      obtain ⟨f, hf, hj⟩ := mem_touched.mp hi'
      have hne : e ≠ f := by
        intro hef
        exact he (hef.symm ▸ hf)
      exact disjoint_left.mp (h.2 e (mem_insert_self _ _) f (mem_insert_of_mem hf) hne) hi hj
    have hE : Pairing E := ⟨fun a ha => h.1 a (mem_insert_of_mem ha),
      fun a ha b hb => h.2 a (mem_insert_of_mem ha) b (mem_insert_of_mem hb)⟩
    rw [prod_insert he, active_insert _ _ _ _ hd, ih hE]

end
end FourierEnvelopes
