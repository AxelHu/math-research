import PinnedFourier.RecordsNet

/-! One coarse step on eight coordinates. The first coordinate is
subdivided by a projection tree. The other seven use unrestricted
finite child sets. The tag may depend on the entire child tuple. -/

open Finset
noncomputable section
namespace PinnedFourier.Records

abbrev Octet (α : Type*) := α × (Fin 7 → α)

structure Step (α V β : Type*) where
  tree : Tree α V β
  root : α
  depth : ℕ
  net : Net V
  cap : ℝ
  scale : ℝ
  free : Fin 7 → Finset α
  tag : Octet α → V

namespace Step
variable {α V β : Type*} (G : Step α V β) [DecidableEq α] [DecidableEq V] [DecidableEq β]

/-- The possible first children for fixed seven children and fixed tag. -/
def fibre (S : Finset (Octet α)) (y : Fin 7 → α) (v : V) : Finset α :=
  (G.tree.leaves G.depth G.root).filter fun x => (x,y) ∈ S ∧ G.tag (x,y) = v

/-- All projection assumptions on actual contributing child tuples.
No tube cardinality or reciprocal-probability bound is assumed. -/
structure Located (S : Finset (Octet α)) : Prop where
  sep : G.tree.Separated
  cap_nonneg : 0 ≤ G.cap
  scale_nonneg : 0 ≤ G.scale
  first : ∀ z ∈ S, z.1 ∈ G.tree.survivors G.net G.depth G.root G.scale
  rest : ∀ z ∈ S, ∀ i, z.2 i ∈ G.free i
  tag_mem : ∀ z ∈ S, G.tag z ∈ G.net.tags
  eligible : ∀ z ∈ S, G.net.eligible
    (G.tree.record G.net G.depth G.root z.1 G.scale) (G.tag z)
  bins : ∀ y ∈ Fintype.piFinset G.free, ∀ v ∈ G.net.tags,
    G.tree.Narrow v G.cap (G.fibre S y v) G.depth G.root

def firstCost : ℝ :=
  G.tree.count G.depth G.root * G.cap ^ G.depth * G.tree.cutoff G.depth G.root G.scale

theorem firstCost_nonneg {S : Finset (Octet α)} (h : G.Located S) : 0 ≤ G.firstCost :=
  mul_nonneg (mul_nonneg (G.tree.count_nonneg _ _) (pow_nonneg h.cap_nonneg _))
    (G.tree.cutoff_nonneg _ _ _)

theorem fibre_card {S : Finset (Octet α)} (h : G.Located S)
    {y : Fin 7 → α} (hy : y ∈ Fintype.piFinset G.free) {v : V} (hv : v ∈ G.net.tags) :
    ((G.fibre S y v).card : ℝ) ≤ G.firstCost := by
  refine G.tree.tagged_tube h.sep h.cap_nonneg hv ?_ ?_ (h.bins y hy v hv)
  · exact fun x hx => h.first (x,y) (mem_filter.mp hx).2.1
  · intro x hx
    obtain ⟨_,hz,he⟩ := mem_filter.mp hx
    rw [← he]
    exact h.eligible (x,y) hz

theorem count_raw {S : Finset (Octet α)} (h : G.Located S) :
    (S.card : ℝ) ≤ ((Fintype.piFinset G.free).card : ℝ) * (G.net.tags.card : ℝ) *
      G.firstCost := by
  let I := Fintype.piFinset G.free ×ˢ G.net.tags
  let A := fun z : (Fin 7 → α) × V => (G.fibre S z.1 z.2).image fun x => (x,z.1)
  have hsub : S ⊆ I.biUnion A := by
    rintro ⟨x,y⟩ hz
    refine mem_biUnion.mpr ⟨(y,G.tag (x,y)),mem_product.mpr
      ⟨Fintype.mem_piFinset.mpr (h.rest _ hz),h.tag_mem _ hz⟩,?_⟩
    have hx := (mem_sdiff.mp (h.first _ hz)).1
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,hz,rfl⟩,rfl⟩
  calc
    _ ≤ ∑ z ∈ I, ((A z).card : ℝ) := by
      rw [← Nat.cast_sum]
      exact_mod_cast (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _z ∈ I, G.firstCost := by
      refine sum_le_sum fun z hz => ?_
      obtain ⟨hy,hv⟩ := mem_product.mp hz
      apply le_trans _ (G.fibre_card h hy hv)
      exact_mod_cast (card_image_le (s := G.fibre S z.1 z.2) (f := fun x => (x,z.1)))
    _ = _ := by simp only [I,sum_const,nsmul_eq_mul,card_product,Nat.cast_mul]

end Step

variable {α : Type*}

/-- A disjoint collection of child cells of mass at least Q/2 inside
a parent of mass at most P. -/
structure Family (s : Finset α) (w : α → ℝ) (P Q : ℝ) : Prop where
  lower : ∀ x ∈ s, Q / 2 ≤ w x
  total : ∑ x ∈ s, w x ≤ P

theorem Family.card_bound {s : Finset α} {w : α → ℝ} {P Q : ℝ}
    (h : Family s w P Q) (hq : 0 < Q) : (s.card : ℝ) ≤ 2 * P / Q := by
  have hl : (s.card : ℝ) * (Q/2) ≤ P := by
    rw [← nsmul_eq_mul,← sum_const]
    exact (sum_le_sum h.lower).trans h.total
  exact (le_div_iff₀ hq).mpr (by linarith)

theorem pi_size {n : ℕ} {s : Fin n → Finset α} {B : ℝ}
    (hb : ∀ i, ((s i).card : ℝ) ≤ B) :
    ((Fintype.piFinset s).card : ℝ) ≤ B^n := by
  rw [Fintype.card_piFinset,Nat.cast_prod]
  calc
    _ ≤ ∏ _i : Fin n, B := prod_le_prod (fun i _ => Nat.cast_nonneg _) (fun i _ => hb i)
    _ = _ := by simp

end PinnedFourier.Records
