import PinnedFourier.RecordsVolume

/-! Quantitative pruning for lattice centres, with actual masses. The
discarded fraction is computed before the split by normal records. -/

open Finset
noncomputable section
namespace PinnedFourier.Records

variable {α V : Type*}

theorem discarded_weight [DecidableEq α] {s r : Finset α} {w : α → ℝ} {ε P : ℝ}
    (hs : r ⊆ s) (he : 0 ≤ ε) (hp : 0 ≤ P)
    (hcard : (1-ε) * (s.card : ℝ) ≤ (r.card : ℝ))
    (hw : ∀ x ∈ s, P / 2 ≤ w x ∧ w x ≤ P) :
    ∑ x ∈ s \ r, w x ≤ 2 * ε * ∑ x ∈ s, w x := by
  have htot : ((s \ r).card : ℝ) + (r.card : ℝ) = (s.card : ℝ) := by
    exact_mod_cast card_sdiff_add_card_eq_card hs
  have hnum : ((s \ r).card : ℝ) ≤ ε * (s.card : ℝ) := by linarith
  have hlow : (s.card : ℝ) * (P / 2) ≤ ∑ x ∈ s, w x := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun x hx => (hw x hx).1
  calc
    _ ≤ ∑ _x ∈ s \ r, P := sum_le_sum fun x hx => (hw x (mem_sdiff.mp hx).1).2
    _ = ((s \ r).card : ℝ) * P := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ε * s.card * P := mul_le_mul_of_nonneg_right hnum hp
    _ = 2 * ε * (s.card * (P / 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlow (by positivity)

namespace Grid
variable {T : Tree α V ℤ} {vec : V → Vec} (G : Grid T vec) [DecidableEq α] [DecidableEq V]

omit [DecidableEq α] in
include G in
theorem projections {D : Finset V} {ρ : ℝ} (hr : 0 < ρ)
    (hv : ∀ v ∈ D, IsUnitVec (vec v)) (k : ℕ) (a : α)
    (q : Quad V) (hq : q ∈ (normalNet D vec ρ).quads) :
    T.Thin q (latticeBound (ρ^3 / 24)) k a :=
  T.thin_of_all (G.inverse_bound (by positivity) (normalNet_volume hr.le hv hq)) k a

include G in
theorem prune (ht : T.Separated) {D : Finset V} {k : ℕ} {a : α} {U ρ ε P : ℝ}
    (hr : 0 < ρ) (hv : ∀ v ∈ D, IsUnitVec (vec v)) (hu : 0 < U) (he : 0 ≤ ε)
    (hp : 0 ≤ P) {w : α → ℝ}
    (hw : ∀ x ∈ T.leaves k a, P / 2 ≤ w x ∧ w x ≤ P)
    (hscale : (D.card : ℝ)^4 * latticeBound (ρ^3 / 24)^k ≤ ε * U) :
    ∑ x ∈ T.leaves k a \ T.survivors (normalNet D vec ρ) k a U, w x ≤
      2 * ε * ∑ x ∈ T.leaves k a, w x := by
  have hc := T.survivors_count ht (latticeBound_nonneg _) hu (G.projections hr hv k a) hscale
  exact discarded_weight sdiff_subset he hp hc hw

end Grid

/-- A unit normal to the recorded span. -/
def NormalTo (vec : V → Vec) (S : Finset V) (e : Vec) : Prop :=
  IsUnitVec e ∧ ∀ v ∈ S, dotProduct (vec v) e = 0

theorem rounded_eligible {D : Finset V} {vec : V → Vec} {ρ δ η : ℝ} {S : Finset V}
    {e E w : Vec} {v : V} (hn : NormalTo vec S e)
    (hw : IsUnitVec w) (hround : ∀ i, |E i - e i| ≤ δ)
    (htag : ∀ i, |w i - vec v i| ≤ η)
    (htrans : ρ + 4*δ + 4*η ≤ |dotProduct w E|) :
    (normalNet D vec ρ).eligible S v := by
  refine ⟨e,hn.1,hn.2,?_⟩
  have he := dot_round hw hround
  have ht := dot_round hn.1 htag
  rw [dotProduct_comm e w,dotProduct_comm e (vec v)] at ht
  linarith

namespace Tree
variable {β : Type*} (T : Tree α V β) [DecidableEq α] [DecidableEq β] [DecidableEq V]

theorem choose_normal {D : Net V} {vec : V → Vec} {k : ℕ} {a x : α} {U : ℝ}
    (hx : x ∈ T.survivors D k a U) :
    ∃ e, NormalTo vec (T.record D k a x U) e :=
  normal_exists vec (T.record_spec hx).2.1

theorem heavy_normal {D : Finset V} {vec : V → Vec} {ρ δ : ℝ} {k : ℕ}
    {a x : α} {U : ℝ} {v : V} {e E : Vec}
    (hx : x ∈ T.survivors (normalNet D vec ρ) k a U)
    (hn : NormalTo vec (T.record (normalNet D vec ρ) k a x U) e)
    (hround : ∀ i, |E i - e i| ≤ δ) (hv : v ∈ D) (hu : IsUnitVec (vec v))
    (hh : T.cutoff k a U < T.score v k a x) :
    |dotProduct (vec v) E| < ρ + 4*δ := by
  have hd : |dotProduct (vec v) e| < ρ := by
    by_contra! h
    exact hh.not_ge ((T.record_spec hx).2.2.2 v hv ⟨e,hn.1,hn.2,h⟩)
  exact (dot_round hu hround).trans_lt (by linarith)

end Tree
end PinnedFourier.Records
