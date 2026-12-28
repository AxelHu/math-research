module
public import CommutingLifts.CumulantsDouble
public import CommutingLifts.CumulantsFibers

/-!
# Full compatibility with the product of prior edge constraints
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Stock
open Equiv Finset MvPolynomial Differences
open scoped Classical

variable {V L K : Type*} [LinearOrder V] [LinearOrder L] [CommRing K]
    (A : Stock V L) {E : V → V → Prop} {w : A.Word}
    {f : A.Word → MvPolynomial V K} {i j k : V}

variable {a b : V}

def residue (w : A.Word) (f : A.Word → MvPolynomial V K) (e : V × V) :=
  A.val w f (swap e.1 e.2)

theorem single_residue (hE : Interval E) (hf : A.Lower E w f)
    (he : active E (A.read w) (a,b)) {p : V × V}
    (ho : Older a b p) (hp : active E (A.read w) p)
    (hv : α K p ∣ A.residue w f p) :
    ρ a b (α K p) ∣ ρ a b (A.residue w f (a,b)) := by
  rcases p with ⟨c,d⟩
  have hab : a < b := hE.forward he.1
  have hcd : c < d := ho.1
  have hlt : d < b ∨ d = b ∧ c < a := ho.2
  by_cases hd : d = b
  · subst d
    exact A.common_end hE hf (by grind : c < a) hab he.1 hp.1 hp.2 he.2 hv
  by_cases hc : c = a
  · subst c
    exact A.common_start hE hf hcd (by grind : d < b) hp.1 he.1 hp.2 he.2 hv
  by_cases ha : d = a
  · subst d
    exact A.consecutive hf hcd hab hp.1 he.1 hp.2 he.2 hv
  exact A.apart hf hab hcd he.1 hp.1 he.2 hp.2 (by simp; grind) hv

variable [IsDomain K] [UniqueFactorizationMonoid K]

set_option maxHeartbeats 520000 in
theorem obstruction (hE : Interval E) (hf : A.Lower E w f)
    (he : active E (A.read w) (a,b)) (s : Finset (V × V))
    (ho : ∀ p ∈ s, Older a b p) (hp : ∀ p ∈ s, active E (A.read w) p)
    (hv : ∀ p ∈ s, α K p ∣ A.residue w f p) :
    ρ a b (∏ p ∈ s, α K p) ∣ ρ a b (A.residue w f (a,b)) := by
  rw [map_prod]
  apply two_per_fiber s (key a b)
  · exact fun p h => A.single_residue hE hf he (ho p h) (hp p h) (hv p h)
  · intro p h q k hn hk
    obtain ⟨c,hc,hc'⟩ := collision (ho p h) (ho q k) hn hk
    have aux (x : (c,a) ∈ s) (y : (c,b) ∈ s) :
        ρ a b (α K (c,a)) * ρ a b (α K (c,b)) ∣ ρ a b (A.residue w f (a,b)) :=
      by
        have hab : a < b := hE.forward he.1
        have hca := hp (c,a) x
        have hcb := hp (c,b) y
        exact A.double (i := c) (j := a) (k := b) hf hc hab hca.1 he.1 hcb.1 hca.2 he.2
          (hv (c,a) x) (hv (c,b) y)
    rcases hc' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact aux h k
    · rw [mul_comm]; exact aux k h
  · exact fun p h q k hn => distinct_keys (ho p h) (ho q k) hn
  · intro p h q k r j hq hr
    by_cases e : p = q
    · exact .inl e
    by_cases e' : p = r
    · exact .inr (.inl e')
    obtain ⟨u,_,h₁⟩ := collision (ho p h) (ho q k) e hq
    obtain ⟨v,_,h₂⟩ := collision (ho p h) (ho r j) e' hr
    have hab : a < b := hE.forward he.1
    grind

omit [IsDomain K] [UniqueFactorizationMonoid K] in
theorem idempotent (a b : V) (r : MvPolynomial V K) :
    ρ a b (ρ a b r) = ρ a b r := by
  have h := (criterion b a _).mp (remainder b a r)
  rw [map_sub,sub_eq_zero] at h
  exact h.symm

/-- Take the last edge in increasing right endpoint order, breaking
ties by the left endpoint. This keeps all contracted roots oriented. -/
theorem last_pair (s : Finset (V × V)) (hs : s.Nonempty)
    (h : ∀ p ∈ s, p.1 < p.2) :
    ∃ e ∈ s, ∀ p ∈ s.erase e, Older e.1 e.2 p := by
  obtain ⟨e,he,hem⟩ := s.exists_max_image Prod.snd hs
  let t := s.filter (fun p => p.2 = e.2)
  obtain ⟨q,hq,hqm⟩ := t.exists_max_image Prod.fst ⟨e,mem_filter.mpr ⟨he,rfl⟩⟩
  obtain ⟨hq',hr⟩ := mem_filter.mp hq
  refine ⟨q,hq',?_⟩
  intro p hp
  obtain ⟨hn,hp⟩ := mem_erase.mp hp
  refine ⟨h _ hp,?_⟩
  rcases (hem p hp).lt_or_eq with hl|hl
  · exact .inl (hl.trans_eq hr.symm)
  have ht := hqm p (mem_filter.mpr ⟨hp,hl⟩)
  exact .inr ⟨hl.trans hr.symm,lt_of_le_of_ne ht fun heq =>
    hn (Prod.ext heq (hl.trans hr.symm))⟩

end Stock

end Cumulants

end
end CommutingLifts
