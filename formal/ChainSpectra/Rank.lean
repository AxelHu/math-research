import ChainSpectra.Tower

/-! Exact rank below an ordinal at which a point has disappeared. -/

open Order Set Topology
namespace ChainSpectra

universe u

variable {X : Type*} [TopologicalSpace X] {K : Set X} {x : X} {a : Ordinal.{u}}

def AtRank (K : Set X) (x : X) (a : Ordinal.{u}) :=
  x ∈ tower K a ∧ x ∉ tower K (succ a)

theorem earlier (hx : x ∈ K) (h : x ∉ tower K a) : ∃ b < a, AtRank K x b := by
  induction a using Ordinal.limitRecOn with
  | zero => exact (h (by simpa only [tower_zero] using hx)).elim
  | succ a ih =>
    by_cases ha : x ∈ tower K a
    · exact ⟨a,lt_succ a,ha,h⟩
    obtain ⟨b,hb,hr⟩ := ih ha
    exact ⟨b,hb.trans (lt_succ _),hr⟩
  | limit a ha ih =>
    rw [tower_limit K ha,mem_iInter] at h
    obtain ⟨b,hb⟩ := not_forall.mp h
    obtain ⟨c,hc,hr⟩ := ih b.val b.property hb
    exact ⟨c,hc.trans b.property,hr⟩

theorem at_all_earlier (hx : x ∈ K) (h : ∀ b < a, x ∈ tower K (succ b)) :
    x ∈ tower K a := by
  by_contra hout
  obtain ⟨b,hb,_,hne⟩ := earlier hx hout
  exact hne (h b hb)

theorem AtRank.near [T1Space X] (hc : IsClosed K) (h : AtRank K x a) :
    ∃ U ∈ 𝓝 x, ∀ t ∈ U, t ∈ K → t ≠ x → ∃ b < a, AtRank K t b := by
  have hn := h.2
  rw [tower_succ hc,derived_near] at hn
  push Not at hn
  obtain ⟨U,hU,hne⟩ := hn
  exact ⟨U,hU,fun t ht hm htx => earlier hm (fun hh => htx (hne t ht hh))⟩

end ChainSpectra
