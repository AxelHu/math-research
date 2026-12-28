module
public import CommutingLifts.CumulantsFaces

/-!
# Strict chains carrying nested free coefficient modules
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Chains

variable {P : Type*} [PartialOrder P] [OrderTop P] {n : ℕ}
  {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The cochain in degree n−1 is indexed by cells of length n. -/
def Good (n : ℕ) (l : List P) : Prop :=
  l.length = n ∧ l.Pairwise (· < ·) ∧ ⊤ ∈ l

abbrev Cell (P : Type*) [PartialOrder P] [OrderTop P] (n : ℕ) :=
  {l : List P // Good n l}

theorem Good.nonempty {l : List P} (hl : Good n l) : l ≠ [] := by
  rintro rfl
  exact List.not_mem_nil hl.2.2

theorem Good.weak {l : List P} (hl : Good n l) : l.Pairwise (· ≤ ·) :=
  hl.2.1.imp (fun h => le_of_lt h)

theorem Good.start_le {l : List P} (hl : Good n l) (a : P) (ha : a ∈ l) :
    l.headD ⊤ ≤ a := by
  cases l with
  | nil => simp at ha
  | cons b t =>
    rcases List.mem_cons.mp ha with rfl | ht
    · exact le_rfl
    · exact (List.pairwise_cons.mp hl.weak).1 _ ht

theorem Good.comparable {l t : List P} {k : ℕ} (hl : Good n l)
    (ht : Good k t) (h : Omit l t) : l.headD ⊤ ≤ t.headD ⊤ := by
  apply hl.start_le
  apply h.sub.subset
  cases t with
  | nil => exact (ht.nonempty rfl).elim
  | cons a t => exact List.mem_cons_self

/-- A family of free modules included in one ambient module. The restriction
map from b to a, a ≤ b, is literal inclusion in the chosen realizations. -/
structure Diagram (P R M : Type*) [PartialOrder P] [CommRing R]
    [AddCommGroup M] [Module R M] where
  B : P → Type*
  emb : ∀ a, (B a → R) →ₗ[R] M
  inj : ∀ a, Function.Injective (emb a)
  res : ∀ a b, a ≤ b → LinearMap.range (emb b) ≤ LinearMap.range (emb a)

namespace Diagram

variable (D : Diagram P R M)

abbrev slot (n : ℕ) := (l : Cell P n) × D.B (l.val.headD ⊤)
abbrev Vec (n : ℕ) := D.slot n → R

/-- The actual polynomial value in the common module, extended by zero. -/
def read (v : D.Vec n) (l : List P) : M := by
  classical
  exact if h : Good n l then D.emb (l.headD ⊤) (fun b => v ⟨⟨l,h⟩,b⟩) else 0

theorem read_good (v : D.Vec n) (l : List P) (h : Good n l) :
    D.read v l = D.emb (l.headD ⊤) (fun b => v ⟨⟨l,h⟩,b⟩) := by
  rw [read, dite_eq_left h]

theorem support (v : D.Vec n) (l : List P) (h : D.read v l ≠ 0) : Good n l := by
  by_contra hn
  exact h (by rw [read, dite_eq_right hn])

theorem range (v : D.Vec n) (l : List P) :
    D.read v l ∈ LinearMap.range (D.emb (l.headD ⊤)) := by
  by_cases h : Good n l
  · rw [D.read_good _ _ h]
    exact ⟨_, rfl⟩
  · rw [read, dite_eq_right h]
    exact Submodule.zero_mem _

theorem normal (v : D.Vec n) : Normal (D.read v) := by
  intro u a l
  by_contra hn
  have hs := (D.support _ _ hn).2.1
  have h := (List.pairwise_append.mp hs).2.1
  exact lt_irrefl _ ((List.pairwise_cons.mp h).1 _ List.mem_cons_self)

theorem ext {v w : D.Vec n} (h : ∀ l, Good n l → D.read v l = D.read w l) :
    v = w := by
  funext b
  rcases b with ⟨⟨l,hl⟩,i⟩
  have he := h l hl
  rw [D.read_good _ _ hl, D.read_good _ _ hl] at he
  exact congrFun (D.inj _ he) i

theorem pack (n : ℕ) (f : List P → M)
    (hf : ∀ l, Good n l → f l ∈ LinearMap.range (D.emb (l.headD ⊤))) :
    ∃ v : D.Vec n, ∀ l, Good n l → D.read v l = f l := by
  choose u hu using fun c : Cell P n => hf c.val c.property
  refine ⟨fun b => u b.1 b.2, fun l hl => ?_⟩
  rw [D.read_good _ _ hl]
  exact hu ⟨l,hl⟩

theorem read_add (v w : D.Vec n) (l : List P) :
    D.read (v+w) l = D.read v l + D.read w l := by
  by_cases h : Good n l
  · rw [D.read_good _ _ h, D.read_good _ _ h, D.read_good _ _ h, ← map_add]
    rfl
  · simp [read, h]

theorem read_smul (r : R) (v : D.Vec n) (l : List P) :
    D.read (r • v) l = r • D.read v l := by
  by_cases h : Good n l
  · rw [D.read_good _ _ h, D.read_good _ _ h, ← map_smul]
    rfl
  · simp [read, h]

@[simp]
theorem read_zero (l : List P) : D.read (0 : D.Vec n) l = 0 := by
  rw [read]
  split
  · exact map_zero _
  · rfl


theorem differential_exists (v : D.Vec n) :
    ∃ w : D.Vec (n+1), ∀ l, Good (n+1) l → D.read w l = delta (D.read v) l := by
  apply D.pack
  intro l h
  apply delta_mem
  intro t ht
  by_cases hz : D.read v t = 0
  · rw [hz]
    exact Submodule.zero_mem _
  · have hg := D.support _ _ hz
    exact D.res _ _ (h.comparable hg ht) (D.range v t)

def boundary (n : ℕ) : D.Vec n →ₗ[R] D.Vec (n+1) where
  toFun v := (D.differential_exists v).choose
  map_add' v w := by
    apply D.ext
    intro l hl
    rw [(D.differential_exists (v+w)).choose_spec l hl, D.read_add,
      (D.differential_exists v).choose_spec l hl, (D.differential_exists w).choose_spec l hl,
      ← delta_add]
    exact delta_eq _ _ fun t _ => D.read_add v w t
  map_smul' r v := by
    apply D.ext
    intro l hl
    rw [RingHom.id_apply, (D.differential_exists (r • v)).choose_spec l hl,
      D.read_smul, (D.differential_exists v).choose_spec l hl, ← delta_smul]
    exact delta_eq _ _ fun t _ => D.read_smul r v t

theorem boundary_good (v : D.Vec n) (l : List P) (hl : Good (n+1) l) :
    D.read (D.boundary n v) l = delta (D.read v) l :=
  (D.differential_exists v).choose_spec l hl

/-- The differential agrees with the unrestricted formula on every weak
chain. Degeneracies cancel, and faces cannot create a missing endpoint. -/
theorem boundary_weak (v : D.Vec n) (l : List P) (hl : l.Pairwise (· ≤ ·)) :
    D.read (D.boundary n v) l = delta (D.read v) l := by
  by_cases h : Good (n+1) l
  · exact D.boundary_good v l h
  rw [read, dite_eq_right h, eq_comm]
  by_contra hn
  apply h
  have hs := (D.normal v).delta.strict hl hn
  have hex : ∃ t, Omit l t ∧ D.read v t ≠ 0 := by
    by_contra! hempty
    exact hn (delta_vanish _ hempty)
  obtain ⟨t,ht,hv⟩ := hex
  have hg := D.support _ _ hv
  exact ⟨ht.shorter.symm.trans (congrArg Nat.succ hg.1), hs, ht.sub.subset hg.2.2⟩

theorem boundary_boundary (v : D.Vec n) :
    D.boundary (n+1) (D.boundary n v) = 0 := by
  apply D.ext
  intro l hl
  rw [D.boundary_good _ _ hl, D.read_zero]
  refine (delta_eq _ (delta (D.read v)) ?_).trans (delta_delta _ l)
  intro t ht
  exact D.boundary_weak v t (hl.weak.sublist ht.sub)

theorem boundary_start : D.boundary 0 = 0 := by
  have h (v : D.Vec 0) : v = 0 := by
    apply D.ext
    intro l hl
    exact (hl.nonempty (List.length_eq_zero_iff.mp hl.1)).elim
  apply LinearMap.ext
  intro v
  rw [h v, map_zero, map_zero]

def complex : Cochains R D.Vec where
  d := D.boundary
  zero := D.boundary_start
  dd _ := D.boundary_boundary


end Diagram

end Chains

end Cumulants

end
end CommutingLifts
