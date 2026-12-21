import IrregularPins.RankTilt

/-! Persistence for a single length chosen after the tilt. The mean loss is a conclusion. -/

noncomputable section
open Finset SpreadProjections PinnedProfiles PairedEntropy Real
open scoped Classical

namespace IrregularPins.Persist


namespace Schedule

variable {Ω O V : Type*} [Fintype Ω] [Fintype O]
    {d J H L : ℕ} {B K u : ℝ} {T : Tilt Ω O H}
    (h : 0 < T.delta) {A : Tubes Ω V d} (S : Schedule T A J L B K u)

def near (i : ℕ) := inside A (T.law h) S.history i
def bad (i : ℕ) := flaw A (T.law h) S.history i (S.lost i) S.good S.Z
def charge (i j : ℕ) :=
  omissions (T.law h) (S.near h i j) (S.good j) (S.bad h i j)

theorem nonneg_charge (i j : ℕ) : 0 ≤ S.charge h i j :=
  add_nonneg (add_nonneg (Law.mass_nonneg _ _) (Law.mass_nonneg _ _))
    (mul_nonneg (by norm_num) (Law.mass_nonneg _ _))

theorem persists {i j : ℕ} {x : Ω} (hx : ¬S.bad h i j x) :
    let Q := T.law h
    let E := retained A Q S.history i (S.lost i) j
    rank A Q S.history i j x = raised A Q S.history i j x ∧
    rank A Q S.history i j x = rank A Q S.history i (A.step i+j) x ∧
    miss (posterior Q S.history j x) E < 2*A.β (i+1) ∧
    miss (posterior Q S.history (A.step i+j) x) E < A.β i ∧
    S.good j x ∧ ¬ S.Z x := by
  simpa only [bad,flaw,unequal,changed,parentFail,childFail,not_or,not_ne_iff,not_le,not_not]
    using hx

theorem persistence (hb : 0 < B) (ht : ∀ x, T.A H x ≤ B) (hc : log (B/T.delta) ≤ K) :
    ∃ i < L, ∑ j ∈ range J, S.charge h i j ≤ (22+6*(d:ℝ))*u := by
  obtain ⟨i,hi,ha⟩ := select A (T.law h) S.history S.length S.trial
  have hn := S.nested (k:=J+A.step i) (by have := S.end_time i hi; have := S.short_step i hi; omega)
  obtain ⟨hm,hz⟩ := S.rare h hb ht hc hi
  exact ⟨i,hi,count_omissions A (T.law h) S.history i (S.lost i) S.good S.Z
    S.nonneg hn (S.bounded i hi) ha (S.start i hi) (S.decay i hi)
    hm (S.unstable h ht hc) hz⟩

end Schedule

end IrregularPins.Persist
