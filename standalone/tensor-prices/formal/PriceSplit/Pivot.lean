module
public import PriceSplit.Double

/-!
# A pivot exchange for the two-bases estimate

Fix the first basis I. We need an outside coordinate approximation modulo
the *single* space spanned by the pivot rows and the I-coordinate rows.
To arrange this, exchange a column of the other basis when necessary.
-/

@[expose] public section

namespace PhasePrices.Split

open Module Submodule Finset

variable {K α β : Type*} [Field K] [Fintype β] [DecidableEq β]
  {A : Matrix α β K} {R : Finset α} {I : Finset β}

omit [Fintype β] in
/-- Exchange one column using an interpolating row that vanishes on
all retained columns and is nonzero on the incoming one. -/
theorem Minor.exchange (h : Minor A R I) {b k : β} (hb : b ∈ I) (hk : k ∉ I)
    {x : β → K} (hx : x ∈ rows A R) (he : ∀ l ∈ I, l ≠ b → x l = 0) (hn : x k ≠ 0) :
    Minor A R (insert k (I.erase b)) := by
  refine (minor_iff ..).mpr ⟨?_, fun t => ?_⟩
  · rw [h.1, card_insert_of_notMem (fun h' => hk (mem_erase.mp h').2),
      card_erase_of_mem hb]
    have := card_pos.mpr ⟨b, hb⟩
    omega
  obtain ⟨y, hy, hyt⟩ := ((minor_iff A R I).mp h).2 t
  let c := (t k - y k) / x k
  refine ⟨y + c • x, add_mem hy (smul_mem _ _ hx), ?_⟩
  intro l hl
  rcases mem_insert.mp hl with rfl | hl
  · simp [c, div_mul_cancel₀ _ hn]
  obtain ⟨hne, hl'⟩ := mem_erase.mp hl
  simp [he l hl' hne, hyt l hl']

/-- A row in the pivot span that is nonzero on an outside column
has a nonzero basis coordinate that can be exchanged for that column. -/
theorem Minor.find_exchange (h : Minor A R I) (ha : LinearIndependent K A.row)
    {v : β → K} (hv : v ∈ rows A R) {k : β} (hk : k ∉ I) (hn : v k ≠ 0) :
    ∃ b ∈ I, v b ≠ 0 ∧ Minor A R (insert k (I.erase b)) := by
  let f := (LinearMap.funLeft K K (fun i : I => i.val)).comp (rows A R).subtype
  have hf : Function.Injective f := by
    have hd : finrank K (rows A R) = finrank K (I → K) := by
      rw [rows_dim ha, h.1, finrank_pi, Fintype.card_coe]
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr
    intro t
    obtain ⟨x, hx, hxt⟩ := ((minor_iff A R I).mp h).2
      (fun k => if hk : k ∈ I then t ⟨k, hk⟩ else 0)
    exact ⟨⟨x, hx⟩, funext fun i => (hxt i i.property).trans (dite_eq_left i.property)⟩
  have hall : ∀ b : β, ∃ x ∈ rows A R, ∀ l ∈ I, x l = if l = b then 1 else 0 :=
    fun b => ((minor_iff A R I).mp h).2 _
  choose x hx hxI using hall
  let z := ∑ b ∈ I, v b • x b
  have hz : z ∈ rows A R := sum_mem fun b _ => smul_mem _ _ (hx b)
  have he : z = v := by
    apply congrArg Subtype.val (a₁ := (⟨z, hz⟩ : rows A R)) (a₂ := ⟨v, hv⟩)
    apply hf
    ext i
    change z i = v i
    dsimp only [z]
    rw [Finset.sum_apply, sum_eq_single_of_mem i.val i.property]
    · simp [hxI i i i.property]
    · intro b _ hb
      simp [hxI b i i.property, Ne.symm hb]
  have hn' : z k ≠ 0 := he.symm ▸ hn
  dsimp only [z] at hn'
  rw [Finset.sum_apply] at hn'
  obtain ⟨b, hb, hne⟩ := exists_ne_zero_of_sum_ne_zero hn'
  simp only [Pi.smul_apply, smul_eq_mul, ne_eq, mul_eq_zero, not_or] at hne
  exact ⟨b, hb, hne.1, h.exchange hb hk (hx b)
    (fun l hl hlb => by simp [hxI b l hl, hlb]) hne.2⟩

/-- Find a column augmenting the first basis while preserving a disjoint
second basis for the old rows. This uses only that the row lies outside
the pivot span plus the coordinates of the first basis. -/
theorem Double.free_column {I' : Finset β} (h : Double A R I I')
    (ha : LinearIndependent K A.row) (j : α)
    (hj : A j ∉ rows A R ⊔ onColumns K I) {x : β → K}
    (hx : x ∈ rows A R) :
    ∃ b S, Disjoint (insert b I) S ∧ Minor A R S ∧ A j b ≠ x b := by
  by_cases he : ∃ b ∉ I', A j b ≠ x b
  · obtain ⟨b, hb, hne⟩ := he
    exact ⟨b, I', disjoint_insert_left.mpr ⟨hb, h.1⟩, h.2.2, hne⟩
  push Not at he
  obtain ⟨y, hy, hI'⟩ := h.2.2.cancel j
  have hn : ∃ k ∉ I, A j k ≠ y k := by
    by_contra! hzero
    apply hj
    refine mem_sup.mpr ⟨y, hy, A j - y, ?_, add_sub_cancel _ _⟩
    exact fun k hk => sub_eq_zero.mpr (hzero k hk)
  obtain ⟨k, hk, hkne⟩ := hn
  have hk' : k ∉ I' := fun hm => hkne (hI' k hm)
  have hne : (x - y) k ≠ 0 := sub_ne_zero.mpr ((he k hk').symm ▸ hkne)
  obtain ⟨b, hb, hbn, hnew⟩ := h.2.2.find_exchange ha (sub_mem hx hy) hk' hne
  have hd : Disjoint (insert b I) (insert k (I'.erase b)) := by
    have hbk : b ≠ k := fun h₀ => hk' (h₀ ▸ hb)
    refine disjoint_insert_left.mpr ⟨by simp [hbk], disjoint_insert_right.mpr ⟨hk, ?_⟩⟩
    exact h.1.mono_right (erase_subset _ _)
  refine ⟨b, _, hd, hnew, fun hb' => hbn ?_⟩
  exact sub_eq_zero.mpr (hb'.symm.trans (hI' b hb))

/-- Outside the error space one gets a nonzero coordinate row modulo
that space. An additional nonzero residual would extend both bases. -/
theorem Double.reserved {I' : Finset β} (h : Double A R I I')
    (ha : LinearIndependent K A.row)
    (hmax : ∀ R' S S', Double A R' S S' → #R' ≤ #R)
    (j : α) (hj : A j ∉ rows A R ⊔ onColumns K I) :
    ∃ b ∉ I, ∃ c : K, c ≠ 0 ∧
      A j - Pi.single b c ∈ rows A R ⊔ onColumns K I := by
  classical
  have hjR : j ∉ R := fun hR => hj (mem_sup_left (row_mem A hR))
  obtain ⟨x, hx, hI⟩ := h.2.1.cancel j
  obtain ⟨b, S, hd, hm, hb⟩ := h.free_column ha j hj hx
  have hbI : b ∉ I := fun hi => hb (hI b hi)
  obtain ⟨y, hy, hs⟩ := hm.cancel j
  have hzero : ∀ l ∉ insert b I, A j l = y l := by
    intro l hl
    by_contra hne
    have h₁ := h.2.1.grow hjR hx hI hb
    have h₂ := hm.grow hjR hy hs hne
    have hc := hmax _ _ _ ⟨disjoint_insert_right.mpr ⟨hl, hd⟩, h₁, h₂⟩
    rw [card_insert_of_notMem hjR] at hc
    omega
  have hn : A j b ≠ y b := by
    intro hby
    apply hj
    refine mem_sup.mpr ⟨y, hy, A j - y, ?_, add_sub_cancel _ _⟩
    intro l hl
    apply sub_eq_zero.mpr
    by_cases he : l = b
    · exact he.symm ▸ hby
    · exact hzero l (by simp [he, hl])
  refine ⟨b, hbI, _, sub_ne_zero.mpr hn, mem_sup.mpr ⟨y, hy, _, ?_, add_sub_cancel _ _⟩⟩
  intro l hl
  by_cases he : l = b
  · subst l
    simp
  · simp [he, hzero l (by simp [he, hl])]

end PhasePrices.Split
