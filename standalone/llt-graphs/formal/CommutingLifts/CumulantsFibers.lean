module
public import CommutingLifts.CumulantsLocal

/-!
# Contracting edges in order leaves fibers of size at most two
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

variable [IsDomain K] [UniqueFactorizationMonoid K]

theorem two_per_fiber {I J R : Type*} [CommMonoid R] [DecompositionMonoid R]
    (s : Finset I) (key : I → J) (φ : I → R) (x : R)
    (single : ∀ p ∈ s, φ p ∣ x)
    (pair : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → key p = key q → φ p * φ q ∣ x)
    (cop : ∀ p ∈ s, ∀ q ∈ s, key p ≠ key q → IsRelPrime (φ p) (φ q))
    (two : ∀ p ∈ s, ∀ q ∈ s, ∀ r ∈ s, key p = key q → key p = key r →
      p = q ∨ p = r ∨ q = r) :
    ∏ p ∈ s, φ p ∣ x := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have aux (t : Finset I) (h : t ⊂ s) : ∏ p ∈ t, φ p ∣ x :=
      ih t h (fun p hp => single p (h.1 hp))
        (fun p hp q hq => pair p (h.1 hp) q (h.1 hq))
        (fun p hp q hq => cop p (h.1 hp) q (h.1 hq))
        (fun p hp q hq r hr => two p (h.1 hp) q (h.1 hq) r (h.1 hr))
    rcases s.eq_empty_or_nonempty with he|⟨p,hp⟩
    · simp [he]
    rw [← Finset.mul_prod_erase s φ hp]
    by_cases hs : ∃ q ∈ s.erase p, key p = key q
    · obtain ⟨q,hq,hk⟩ := hs
      rw [← Finset.mul_prod_erase _ φ hq, ← mul_assoc]
      obtain ⟨hn,hq'⟩ := Finset.mem_erase.mp hq
      refine IsRelPrime.mul_dvd ?_ (pair _ hp _ hq' hn.symm hk)
        (aux _ (ssubset_trans (erase_ssubset hq) (erase_ssubset hp)))
      apply IsRelPrime.prod_right
      intro r hr
      obtain ⟨hrq,hr⟩ := mem_erase.mp hr
      obtain ⟨hrp,hr⟩ := mem_erase.mp hr
      have hne : key p ≠ key r := by
        intro he
        rcases two _ hp _ hq' _ hr hk he with h|h|h
        · exact hn h.symm
        · exact hrp h.symm
        · exact hrq h.symm
      exact (cop _ hp _ hr hne).mul_left (cop _ hq' _ hr (hk ▸ hne))
    · refine IsRelPrime.mul_dvd ?_ (single _ hp) (aux _ (erase_ssubset hp))
      apply IsRelPrime.prod_right
      exact fun q hq => cop _ hp _ (mem_erase.mp hq).2 (fun h => hs ⟨q,hq,h⟩)

def Older (a b : V) (p : V × V) :=
  p.1 < p.2 ∧ (p.2 < b ∨ p.2 = b ∧ p.1 < a)

def key (a b : V) (p : V × V) : V × V := (p.1, if p.2 = b then a else p.2)

variable {a b : V} {p q : V × V}

omit [IsDomain K] [UniqueFactorizationMonoid K] in
theorem contracted (h : Older a b p) :
    ρ a b (α K p) = α K (key a b p) := by
  have hne : p.1 ≠ b := by unfold Older at h; grind
  by_cases he : p.2 = b <;> simp [ρ, α, key, he, hne]

theorem ordered_key (h : Older a b p) : (key a b p).1 < (key a b p).2 := by
  simp only [key]
  unfold Older at h
  split <;> grind

theorem collision (hp : Older a b p) (hq : Older a b q) (hn : p ≠ q)
    (hk : key a b p = key a b q) :
    ∃ i, i < a ∧ ((p = (i,a) ∧ q = (i,b)) ∨ (p = (i,b) ∧ q = (i,a))) := by
  refine ⟨p.1,?_⟩
  unfold Older at hp hq
  simp only [key, Prod.mk.injEq] at hk
  grind

omit [UniqueFactorizationMonoid K] in
theorem distinct_keys (hp : Older a b p) (hq : Older a b q)
    (hne : key a b p ≠ key a b q) :
    IsRelPrime (ρ a b (α K p)) (ρ a b (α K q)) := by
  rw [contracted hp,contracted hq]
  have h₁ := ordered_key hp
  have h₂ := ordered_key hq
  apply separate _ _ _ _ h₁.ne h₂.ne hne
  intro he
  have hh := congrArg Prod.fst he
  have ht := congrArg Prod.snd he
  simp only at hh ht
  grind

end Stock

end Cumulants

end
end CommutingLifts
