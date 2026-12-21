import PhaseDetection.MDSBasic

/-!
# Complementary partitions of the non-anchor columns

Each part of size d-1 determines a line of vectors vanishing there.
The anchor coordinate is a free parameter on that line. Normalizing it
to one selects a unique vector.
-/

namespace PhaseDetection.MDS

open Finset
open scoped Classical

variable {F V J : Type*} [Field F] [AddCommGroup V] [Module F V]
variable {L : J → V →ₗ[F] F} {d : ℕ} {j : J}

/-- The first vector vanishes on U. The second vanishes on the remaining
columns other than the anchor j. -/
structure Frame (L : J → V →ₗ[F] F) (d : ℕ) (j : J) where
  U : Finset J
  size : U.card + 1 = d
  miss : j ∉ U
  a : V
  b : V
  ua : L j a = 1
  ub : L j b = 1
  za : ∀ i ∈ U, L i a = 0
  zb : ∀ i, i ≠ j → i ∉ U → L i b = 0

variable [Fintype J]

/-- A prescribed anchor value and d-1 prescribed zeros determine the row. -/
theorem Full.unit (h : Full L d) {U : Finset J} (hu : U.card + 1 = d) (hj : j ∉ U) :
    ∃ a, L j a = 1 ∧ ∀ i ∈ U, L i a = 0 := by
  have hc : (insert j U).card = d := by rw [card_insert_of_notMem hj, hu]
  obtain ⟨a, ha⟩ := (h.project _ hc).2 (fun i => if i.val = j then 1 else 0)
  refine ⟨a, ?_, fun i hi => ?_⟩
  · simpa using congrFun ha ⟨j, mem_insert_self _ _⟩
  · have ne : i ≠ j := fun he => hj (he ▸ hi)
    simpa only [ne, if_false] using congrFun ha ⟨i, mem_insert_of_mem hi⟩

theorem Full.line (h : Full L d) {U : Finset J} (hu : U.card + 1 = d) (hj : j ∉ U)
    {a : V} (ha : L j a = 1) (hz : ∀ i ∈ U, L i a = 0)
    (x : V) (hx : ∀ i ∈ U, L i x = 0) : x = L j x • a := by
  apply (h.project (insert j U) (by rw [card_insert_of_notMem hj, hu])).1
  funext i
  change L i.val x = L i.val (L j x • a)
  rw [map_smul]
  rcases mem_insert.mp i.property with he | hi
  · rw [he, ha, smul_eq_mul, mul_one]
  · rw [hz _ hi, smul_zero, hx _ hi]

theorem Full.off_nonzero (h : Full L d) {U : Finset J} (hu : U.card + 1 = d)
    {a : V} (ha : L j a = 1) (hz : ∀ i ∈ U, L i a = 0)
    {k : J} (hk : k ∉ U) : L k a ≠ 0 := by
  intro he
  have zero : a = 0 := by
    apply h.zero_of_many (insert k U) (by rw [card_insert_of_notMem hk, hu])
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · exact he
    · exact hz i hi
  exact one_ne_zero (ha.symm.trans (by rw [zero, map_zero]))

theorem Full.other_size (h : Full L d) {U : Finset J} (hu : U.card + 1 = d)
    (hj : j ∉ U) : (insert j U)ᶜ.card + 1 = d := by
  have ht := h.size
  rw [card_compl, card_insert_of_notMem hj]
  omega

theorem Full.frame (h : Full L d) {U : Finset J} (hu : U.card + 1 = d) (hj : j ∉ U) :
    ∃ P : Frame L d j, P.U = U := by
  obtain ⟨a, ha, za⟩ := h.unit hu hj
  obtain ⟨b, hb, zb⟩ := h.unit (h.other_size hu hj) (j := j) (by simp)
  exact ⟨⟨U, hu, hj, a, b, ha, hb, za, fun i hn hi => zb i (by simp [hn, hi])⟩, rfl⟩

theorem Full.some_frame (h : Full L d) (j : J) : Nonempty (Frame L d j) := by
  obtain ⟨S, hj, hs⟩ := h.subset {j} (by rw [card_singleton]; exact h.pos)
  have jmem : j ∈ S := hj (mem_singleton_self j)
  have hc : (S.erase j).card + 1 = d :=
    (card_erase_add_one jmem).trans hs
  obtain ⟨P, _⟩ := h.frame hc (notMem_erase j S)
  exact ⟨P⟩

/-- A normalized pair with a single common nonzero readout is necessarily
a frame. Neither vector can have d zero readouts. -/
theorem Full.frame_of_pair (h : Full L d) {x y : V} (hx : L j x = 1) (hy : L j y = 1)
    (hxy : ∀ i, i ≠ j → L i x * L i y = 0) :
    ∃ P : Frame L d j, P.a = x ∧ P.b = y := by
  let U := univ.filter (fun i => L i x = 0)
  have hj : j ∉ U := by simp [U, hx]
  have zx : ∀ i ∈ U, L i x = 0 := fun _ hi => (mem_filter.mp hi).2
  have zy (i : J) (hi : i ≠ j) (hu : i ∉ U) : L i y = 0 :=
    (mul_eq_zero.mp (hxy i hi)).resolve_left
      (fun he => hu (mem_filter.mpr ⟨mem_univ _, he⟩))
  have lt : U.card < d := by
    by_contra! he
    rw [h.zero_of_many _ he zx, map_zero] at hx
    exact zero_ne_one hx
  have ge : d ≤ U.card + 1 := by
    by_contra! he
    have ht := h.size
    have hc : d ≤ (insert j U)ᶜ.card := by
      rw [card_compl, card_insert_of_notMem hj]
      omega
    have zero : y = 0 := by
      apply h.zero_of_many _ hc
      intro i hi
      simp only [mem_compl, mem_insert, not_or] at hi
      exact zy i hi.1 hi.2
    rw [zero, map_zero] at hy
    exact zero_ne_one hy
  exact ⟨⟨U, by omega, hj, x, y, hx, hy, zx, zy⟩, rfl, rfl⟩

theorem Frame.line_a (P : Frame L d j) (h : Full L d) (x : V)
    (hx : ∀ i ∈ P.U, L i x = 0) : x = L j x • P.a :=
  h.line P.size P.miss P.ua P.za x hx

theorem Frame.line_b (P : Frame L d j) (h : Full L d) (x : V)
    (hx : ∀ i, i ≠ j → i ∉ P.U → L i x = 0) : x = L j x • P.b := by
  apply h.line (h.other_size P.size P.miss) (by simp) P.ub
  · intro i hi
    simp only [mem_compl, mem_insert, not_or] at hi
    exact P.zb i hi.1 hi.2
  · intro i hi
    simp only [mem_compl, mem_insert, not_or] at hi
    exact hx i hi.1 hi.2

theorem Frame.ne_a (P : Frame L d j) (h : Full L d) {i : J} (hi : i ∉ P.U) :
    L i P.a ≠ 0 :=
  h.off_nonzero P.size P.ua P.za hi

theorem Frame.ne_b (P : Frame L d j) (h : Full L d) {i : J} (hi : i ∈ P.U) :
    L i P.b ≠ 0 := by
  apply h.off_nonzero (h.other_size P.size P.miss) P.ub _ (by simp [hi])
  intro k hk
  simp only [mem_compl, mem_insert, not_or] at hk
  exact P.zb k hk.1 hk.2

end PhaseDetection.MDS
