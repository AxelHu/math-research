import OrbitImages.Flags.Rank
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Pairwise

/-! A flag is given by a finite ordered list of atoms. Repeated
subspaces and zero weights are harmless and simplify the endpoints. -/

noncomputable section

namespace OrbitFlags

variable {L : Type*} [Lattice L] {ι : Type*} {r : Rank L}

abbrev Blocks (L : Type*) := List (L × ℝ)

def mass (w : Blocks L) : ℝ := (w.map Prod.snd).sum

def value (r : Rank L) (w : Blocks L) (v : L) : ℝ :=
  (w.map (fun p => p.2 * r.dim (v ⊓ p.1))).sum

structure Flag (s : Sym r ι) (a b : L) (w : Blocks L) : Prop where
  support : ∀ p ∈ w, a ≤ p.1 ∧ p.1 ≤ b ∧ s.Fixed p.1 ∧ 0 ≤ p.2
  chain : List.Pairwise (fun p q => p.1 ≤ q.1) w

variable {s : Sym r ι} {a b c : L} {w z : Blocks L}

theorem Flag.append (hw : Flag s a c w) (hz : Flag s c b z) (hac : a ≤ c) (hcb : c ≤ b) :
    Flag s a b (w ++ z) := by
  constructor
  · intro p hp
    rcases List.mem_append.1 hp with hp|hp
    · obtain ⟨l,u,e,t⟩ := hw.support p hp
      exact ⟨l,u.trans hcb,e,t⟩
    · obtain ⟨l,u,e,t⟩ := hz.support p hp
      exact ⟨hac.trans l,u,e,t⟩
  · rw [List.pairwise_append]
    exact ⟨hw.chain, hz.chain, fun p hp q hq =>
      (hw.support p hp).2.1.trans (hz.support q hq).1⟩

theorem Flag.ends (ha : s.Fixed a) (hb : s.Fixed b) (hab : a ≤ b)
    {l u : ℝ} (hl : 0 ≤ l) (hu : 0 ≤ u) : Flag s a b [(a,l),(b,u)] := by
  constructor
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl|rfl
    · exact ⟨le_rfl,hab,ha,hl⟩
    · exact ⟨hab,le_rfl,hb,hu⟩
  · simp [hab]

omit [Lattice L] in
theorem mass_append : mass (w ++ z) = mass w + mass z := by simp [mass]

theorem value_append (v : L) : value r (w ++ z) v = value r w v + value r z v := by
  simp [value]

def cost (r : Rank L) (f : L → ℝ) (a b : L) (l u : ℝ) (v : L) : ℝ :=
  (f (v ⊓ b) - l * r.dim (v ⊓ b)) - (f (v ⊓ a) - u * r.dim (v ⊓ a))

structure Majorant (s : Sym r ι) (f : L → ℝ) (a b : L) (l u : ℝ)
    (w : Blocks L) : Prop extends Flag s a b w where
  total : mass w = u - l
  dominates : ∀ v, cost r f a b l u v ≤ value r w v
  tight : ∀ v, b ≤ v → cost r f a b l u v = value r w v

end OrbitFlags
