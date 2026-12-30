module
public import Mathlib.Tactic.NormNum
public import Splitting.Socle

/-!
# The other orientation of the Euler rectangle
-/

@[expose] public section

namespace PhasePrices.Splitting
noncomputable section


namespace TwoStep

/-- For precision four we repeat the last column of the precision-four
rectangle. The repeated column gives a zero difference. -/
structure Column where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

def eulerColumn (x y : Column) : ℤ :=
  x.a * (y.a-y.b) + x.b * (y.b-y.c) + x.c * (y.c-y.d) + x.d*y.d

def q (u v : Column) : ℤ :=
  eulerColumn u u + eulerColumn v u + eulerColumn v v

def plus (u v : Column) : Column := ⟨u.a+v.a, u.b+v.b, u.c+v.c, u.d+v.d⟩

def transform (u v : Column) : Four :=
  let w := plus u v
  ⟨(u.a,w.a), (u.b-u.a,w.b-w.a), (u.c-u.b,w.c-w.b), (u.d-u.c,w.d-w.c)⟩

theorem transform_q (u v : Column) : (transform u v).q = q u v := by
  simp only [q, eulerColumn, Four.q, transform, plus, form, euler, Prod.fst_add, Prod.snd_add]
  ring

def ind (i : Fin 5) (r : ℕ) : ℤ := if r ≤ i.val then 1 else 0

def block (i j k : Fin 5) (r : ℕ) : Weight :=
  (ind k r - ind j r, ind i r - ind k r)

def functional (i j k : Fin 5) : Four :=
  ⟨block i j k 1, block i j k 2, block i j k 3, block i j k 4⟩

set_option maxHeartbeats 2000000 in
theorem functional_table : ∀ i j k : Fin 5,
    let l := functional i j k
    l.dual.q ≤ 4 ∧ (l.dual.q = 4 → ¬ l.dual.evenEntries) ∧ l.dualThree.q ≤ 15 := by
  decide +kernel

/-- The omitted base coordinate is zero. -/
def entry (i : Fin 5) (x : Column) : ℤ :=
  ind i 1*x.a + ind i 2*(x.b-x.a) + ind i 3*(x.c-x.b) + ind i 4*(x.d-x.c)

theorem evaluation (i j k : Fin 5) (u v : Column) :
    (functional i j k).pairing (transform u v) =
      entry i (plus u v) - entry j u - entry k v := by
  simp only [Four.pairing, functional, block, transform, plus, dotPair, entry]
  ring

def hi (x : Column) := max 0 (max x.a (max x.b (max x.c x.d)))
def lo (x : Column) := min 0 (min x.a (min x.b (min x.c x.d)))

lemma entries (x : Column) : entry 0 x = 0 ∧ entry 1 x = x.a ∧ entry 2 x = x.b ∧
    entry 3 x = x.c ∧ entry 4 x = x.d := by
  norm_num [entry, ind]

lemma hi_entry (x : Column) : ∃ i, entry i x = hi x := by
  obtain ⟨a,b,c,d,e⟩ := entries x
  have h : 0 = hi x ∨ x.a = hi x ∨ x.b = hi x ∨ x.c = hi x ∨ x.d = hi x := by
    unfold hi
    omega
  rcases h with h | h | h | h | h
  · exact ⟨0, a.trans h⟩
  · exact ⟨1, b.trans h⟩
  · exact ⟨2, c.trans h⟩
  · exact ⟨3, d.trans h⟩
  · exact ⟨4, e.trans h⟩

lemma lo_entry (x : Column) : ∃ i, entry i x = lo x := by
  obtain ⟨a,b,c,d,e⟩ := entries x
  have h : 0 = lo x ∨ x.a = lo x ∨ x.b = lo x ∨ x.c = lo x ∨ x.d = lo x := by
    unfold lo
    omega
  rcases h with h | h | h | h | h
  · exact ⟨0, a.trans h⟩
  · exact ⟨1, b.trans h⟩
  · exact ⟨2, c.trans h⟩
  · exact ⟨3, d.trans h⟩
  · exact ⟨4, e.trans h⟩

def cost (u v : Column) : ℤ := hi (plus u v) - lo u - lo v

theorem bound (u v : Column) (h : q u v = 1) :
    cost u v ≤ 3 ∧ (u.d = u.c → v.d = v.c → cost u v ≤ 2) := by
  obtain ⟨i,hi'⟩ := hi_entry (plus u v)
  obtain ⟨j,hj⟩ := lo_entry u
  obtain ⟨k,hk⟩ := lo_entry v
  have he : (functional i j k).pairing (transform u v) = cost u v := by
    rw [evaluation, hi', hj, hk]
    rfl
  have hq := (transform_q u v).trans h
  obtain ⟨h₁,h₂,h₃⟩ := functional_table i j k
  rw [← he]
  refine ⟨Four.pairing_le_three _ _ hq h₁ h₂, ?_⟩
  intro hu hv
  have h0 : (transform u v).d = 0 := by simp [transform, plus, hu, hv]
  exact Four.pairing_le_two _ _ hq h0 h₃

end TwoStep

end
end PhasePrices.Splitting
