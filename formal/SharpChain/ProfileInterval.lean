import SharpChain.ProfileScore
import Mathlib.Order.LatticeIntervals

/-! Passing to actual closed intervals preserves the two point masses
and the chain objective. The ambient lattice need not be bounded. -/

noncomputable section
namespace SharpChain.Profile

open scoped Classical
open SharpChain.Separation

universe u
variable {α : Type u} [Lattice α] {S : Finset α} {r : α → ℕ}
    {w : α → ℝ} {p : α → Prop} {a b : α} {D : ℝ}

theorem map_row (U : Finset (Subtype p)) (w : α → ℝ) (x : Subtype p) :
    chainConflict (U.map (Function.Embedding.subtype p)) w x.val =
      chainConflict U (fun y => w y.val) x := by
  rw [← sum_miss, ← sum_miss, Finset.sum_map]
  exact Finset.sum_congr rfl fun _ _ => rfl

theorem map_cross (U : Finset (Subtype p)) (w : α → ℝ) :
    crossMass (U.map (Function.Embedding.subtype p)) (U.map (Function.Embedding.subtype p)) w =
      crossMass U U (fun y => w y.val) := by
  rw [crossMass_conflict, crossMass_conflict, Finset.sum_map]
  exact Finset.sum_congr rfl fun x _ => congrArg (w x.val * ·) (map_row U w x)

theorem map_score (U : Finset (Subtype p)) (h : ScoreLE U (fun y => w y.val) D) :
    ScoreLE (U.map (Function.Embedding.subtype p)) w D := by
  letI : DecidableEq (Subtype p) := fun x y => Classical.propDecidable (x=y)
  obtain ⟨T, ht, hc, hb⟩ := h
  refine ⟨T.map (Function.Embedding.subtype p), Finset.map_subset_map.mpr ht, ?_, ?_⟩
  · intro x y hx hy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hy
    exact hc hu hv
  rw [← Finset.map_sdiff, Finset.sum_map, map_cross]
  exact hb

def InsideCut (S : Finset α) (r : α → ℕ) (a b : α) : Prop :=
  ∃ z, a ≤ z ∧ z ≤ b ∧ r a + 2 ≤ r z ∧ r z + 2 ≤ r b ∧
    ∀ x ∈ S, z ≤ x ∨ x ≤ z

private theorem relrank (hr : StrictMono r) (a b : α) :
    StrictMono (fun x : Set.Icc a b => r x.val - r a) := by
  intro x y hxy
  have h1 := hr.monotone x.property.1
  have h2 := hr (show x.val < y.val from hxy)
  dsimp
  omega

theorem span_three (hr : StrictMono r) (hab : a ≤ b)
    (hs : ∀ x ∈ S, x ∈ Set.Icc a b) (hd : r b - r a = 3)
    (hw : ∀ x, 0 ≤ w x) : ScoreLE S w (200/189) := by
  letI : Fact (a ≤ b) := ⟨hab⟩
  letI : DecidableEq (Set.Icc a b) := fun x y => Classical.propDecidable (x=y)
  let U := S.subtype (fun t => t ∈ Set.Icc a b)
  have hu : U.map (Function.Embedding.subtype _) = S := Finset.subtype_map_of_mem hs
  have hd' : r (⊤ : Set.Icc a b).val - r a = 3 := hd
  obtain ⟨T, ht, hc, _, hp⟩ := sharp_chain (w := fun t => w t.val)
    (RectRank.of_sup (relrank hr a b)) (by dsimp; omega) U (fun t => hw t.val)
  rw [← hu]
  refine map_score U ⟨T, ht, hc, ?_⟩
  change _ ≤ Path.sharp (r (⊤ : Set.Icc a b).val - r a) * _ at hp
  rw [hd'] at hp
  norm_num [Path.sharp] at hp
  linarith only [hp, sq_nonneg ((∑ t ∈ U \ T, w t.val)-200/189)]

theorem span_long (hr : StrictMono r) (hab : a ≤ b)
    (hs : ∀ x ∈ S, x ∈ Set.Icc a b) (hd : 4 ≤ r b - r a)
    (hw : ∀ x, 0 ≤ w x) (hm : ∀ x ∈ S, chainConflict S w x < 1)
    (hc : ¬ InsideCut S r a b) :
    ScoreLE S w (Path.sharp (r b-r a) - (singleCount (r b-r a) : ℝ)/9600) := by
  letI : Fact (a ≤ b) := ⟨hab⟩
  letI : DecidableEq (Set.Icc a b) := fun x y => Classical.propDecidable (x=y)
  let U := S.subtype (fun t => t ∈ Set.Icc a b)
  let v := fun x : Set.Icc a b => w x.val
  let q := fun x : Set.Icc a b => r x.val - r a
  have hu : U.map (Function.Embedding.subtype _) = S := Finset.subtype_map_of_mem hs
  have hn : ¬ HasCut U q (q ⊤) := by
    rintro ⟨z,hz,hz',hcmp⟩
    change 2 ≤ r z.val - r a at hz
    change r z.val - r a + 2 ≤ r b - r a at hz'
    refine hc ⟨z.val,z.property.1,z.property.2,by omega,by omega,?_⟩
    intro x hx
    exact hcmp ⟨x,hs x hx⟩ (Finset.mem_subtype.mpr hx)
  have hrow (x) (hx : x ∈ U) : chainConflict U v x < 1 := by
    unfold v
    rw [← map_row, hu]
    exact hm x.val (Finset.mem_subtype.mp hx)
  obtain ⟨T, ht, hT, hmin⟩ := best_on U v
  have H := uniform_gap (relrank hr a b) hd (fun x => hw x.val) hrow hn hmin
  change (singleCount (r b-r a) : ℝ)/9600 <
    crossMass U U v - 2*(∑ x ∈ U \ T, v x) + Path.sharp (r b-r a) at H
  rw [← hu]
  apply map_score U
  change ScoreLE U v _
  exact ⟨T,ht,hT,by linarith only [H]⟩

end SharpChain.Profile
