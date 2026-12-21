import PinnedFourier.RecordsHeavy
import PinnedFourier.RecordsTube

/-! A canonical pruning and record selection. A geometric implementation
takes `eligible S v` to mean that v is sufficiently far from span S.
Only the tested tuples enter the pruning step. -/

open Finset
noncomputable section
namespace PinnedFourier.Records

structure Net (V : Type*) where
  tags : Finset V
  eligible : Finset V → V → Prop

namespace Net
variable {V : Type*} (D : Net V) [DecidableEq V]

def tested (q : Quad V) : Prop :=
  D.eligible ∅ q.first ∧ D.eligible {q.first} q.second ∧
    D.eligible {q.second,q.first} q.third ∧ D.eligible {q.third,q.second,q.first} q.fourth

def quads : Finset (Quad V) := by
  classical
  exact ((D.tags ×ˢ D.tags ×ˢ D.tags ×ˢ D.tags).image
    fun v => (⟨v.1,v.2.1,v.2.2.1,v.2.2.2⟩ : Quad V)).filter D.tested

theorem mem_quads {q : Quad V} : q ∈ D.quads ↔
    q.first ∈ D.tags ∧ q.second ∈ D.tags ∧ q.third ∈ D.tags ∧
    q.fourth ∈ D.tags ∧ D.tested q := by
  cases q
  simp [quads,and_assoc]

theorem quads_size : D.quads.card ≤ D.tags.card ^ 4 := by
  classical
  unfold quads
  apply (card_filter_le _ _).trans
  apply card_image_le.trans
  rw [card_product,card_product,card_product]
  exact le_of_eq (by ring)

end Net

namespace Tree
variable {α V β : Type*} (T : Tree α V β) [DecidableEq α] [DecidableEq β] [DecidableEq V]

/-- The fourth root of the allowed loss divided by the original leaf count. -/
def cutoff (k : ℕ) (a : α) (U : ℝ) : ℝ :=
  Real.sqrt (Real.sqrt (U / T.count k a))

omit [DecidableEq β] [DecidableEq V] in
theorem cutoff_nonneg (k : ℕ) (a : α) (U : ℝ) : 0 ≤ T.cutoff k a U :=
  Real.sqrt_nonneg _

omit [DecidableEq β] [DecidableEq V] in
theorem cutoff_four (k : ℕ) (a : α) {U : ℝ} (hu : 0 ≤ U) :
    T.cutoff k a U ^ 4 = U / T.count k a := by
  rw [cutoff,show 4 = 2 * 2 by rfl,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),
    Real.sq_sqrt (div_nonneg hu (T.count_nonneg _ _))]

def survivors (D : Net V) (k : ℕ) (a : α) (U : ℝ) : Finset α :=
  T.good D.quads k a (T.cutoff k a U)

theorem survivors_count (ht : T.Separated) {D : Net V} {k : ℕ} {a : α}
    {U K ε : ℝ} (hk : 0 ≤ K) (hu : 0 < U)
    (hi : ∀ q ∈ D.quads, T.Thin q K k a)
    (hscale : (D.tags.card : ℝ)^4 * K^k ≤ ε * U) :
    (1 - ε) * T.count k a ≤ ((T.survivors D k a U).card : ℝ) := by
  rcases (T.count_nonneg k a).eq_or_lt with h|h
  · rw [← h,mul_zero]
    positivity
  have hh : 0 < T.cutoff k a U := by unfold cutoff; positivity
  apply T.good_count ht hk hh hi
  rw [T.cutoff_four k a hu.le,mul_assoc,mul_div_cancel₀ _ h.ne']
  apply le_trans _ hscale
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hk k)
  exact_mod_cast D.quads_size

/-- A recorded list of at most three tags. Its span tests the tagged
portions independently of the probability weights of the selected points. -/
def RecordsFor (D : Net V) (k : ℕ) (a x : α) (U : ℝ) (S : Finset V) : Prop :=
  S ⊆ D.tags ∧ S.card ≤ 3 ∧ (∀ v ∈ S, T.cutoff k a U < T.score v k a x) ∧
    ∀ v ∈ D.tags, D.eligible S v → T.score v k a x ≤ T.cutoff k a U

theorem record_exists {D : Net V} {k : ℕ} {a x : α} {U : ℝ}
    (hx : x ∈ T.survivors D k a U) :
    ∃ S : Finset V, T.RecordsFor D k a x U S := by
  apply T.three_tags hx D.tags D.eligible
  intro i hi ei j hj ej l hl el v hv ev
  exact D.mem_quads.mpr ⟨hi,hj,hl,hv,ei,ej,el,ev⟩

def record (D : Net V) (k : ℕ) (a x : α) (U : ℝ) : Finset V :=
  if hx : x ∈ T.survivors D k a U then (T.record_exists hx).choose else ∅

theorem record_spec {D : Net V} {k : ℕ} {a x : α} {U : ℝ}
    (hx : x ∈ T.survivors D k a U) : T.RecordsFor D k a x U (T.record D k a x U) := by
  rw [record,dif_pos hx]
  exact (T.record_exists hx).choose_spec

theorem tagged_tube (ht : T.Separated) {D : Net V} {k : ℕ} {a : α} {v : V} {C U : ℝ}
    {S : Finset α} (hc : 0 ≤ C) (hv : v ∈ D.tags) (hs : S ⊆ T.survivors D k a U)
    (he : ∀ x ∈ S, D.eligible (T.record D k a x U) v) (hn : T.Narrow v C S k a) :
    (S.card : ℝ) ≤ T.count k a * C^k * T.cutoff k a U := by
  apply T.tube ht hc (T.cutoff_nonneg _ _ _) (hs.trans sdiff_subset) hn
  exact fun x hx => (T.record_spec (hs hx)).2.2.2 v hv (he x hx)

omit [DecidableEq β] [DecidableEq V] in
theorem tube_factor_four (k : ℕ) (a : α) (C : ℝ) {U : ℝ} (hu : 0 ≤ U) :
    (T.count k a * C^k * T.cutoff k a U)^4 =
      T.count k a ^ 3 * (C^k)^4 * U := by
  rw [mul_pow,T.cutoff_four k a hu]
  rcases (T.count_nonneg k a).eq_or_lt with h|h
  · simp [← h]
  field_simp

end Tree
end PinnedFourier.Records
