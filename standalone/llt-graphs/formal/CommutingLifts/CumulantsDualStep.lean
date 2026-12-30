module
public import CommutingLifts.CumulantsResolution

/-!
# The dual connecting isomorphism, directly on representatives
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Cochains
open LinearMap
open scoped Classical

variable {R : Type*} [CommRing R] {s i k : ℕ}
    {V : ℕ → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
    {C : Cochains R V}

/-- Dual of the term in cohomological degree i. -/
abbrev Covector (R : Type*) [CommRing R] (V : ℕ → Type*)
    [∀ j, AddCommGroup (V j)] [∀ j, Module R (V j)] (i : ℕ) :=
  V (i+1) →ₗ[R] R

namespace Parameters

variable (P : Parameters R s) (C : Cochains R V)

def Closed (k i : ℕ) (f : Covector R V i) := ∀ v, f (C.d i v) ∈ P.J k

def Boundary (k i : ℕ) (f : Covector R V i) :=
  ∃ g : Covector R V (i+1), ∀ v, f v - g (C.d (i+1) v) ∈ P.J k

def Link (k i : ℕ) (f : Covector R V i) (g : Covector R V (i+1)) :=
  ∀ v, g (C.d (i+1) v) - P.x k * f v ∈ P.J k

variable {P C} {f : Covector R V i} {g : Covector R V (i+1)}

theorem Link.closed (h : P.Link C k i f g) (hk : k < s) :
    P.Closed C (k+1) (i+1) g := fun v => (P.step _ hk _).mpr ⟨f v,h v⟩

theorem Link.prev (h : P.Link C k i f g) (hk : k < s) : P.Closed C k i f := by
  intro v
  have he := h (C.d i v)
  rw [C.dd,map_zero,zero_sub,Submodule.neg_mem_iff] at he
  exact P.cancel k hk _ he

theorem Closed.down [Module.Projective R (V (i+1))] (hk : k < s)
    (h : P.Closed C (k+1) (i+1) g) :
    ∃ f, P.Link C k i f g := factor_mod hk (g.comp (C.d (i+1))) h

theorem Link.descend [Module.Projective R (V (i+2))] (h : P.Link C k i f g)
    (hk : k < s) (hg : P.Boundary C (k+1) (i+1) g) : P.Boundary C k i f := by
  obtain ⟨b,hb⟩ := hg
  obtain ⟨a,ha⟩ := factor_mod (P := P) hk (g - b.comp (C.d (i+2))) hb
  refine ⟨a,fun v => P.cancel k hk _ ?_⟩
  have he := ha (C.d (i+1) v)
  rw [LinearMap.sub_apply,comp_apply,C.dd,map_zero,sub_zero] at he
  have hs := (P.J k).sub_mem he (h v)
  rwa [sub_sub_sub_cancel_left,← mul_sub] at hs

end Parameters

namespace Resolution

variable {P : Parameters R s} (H : C.Resolution P)
    [∀ j, Module.Projective R (V j)]

include H

theorem up (hk : k < s) (hi : i ≤ s) {f : Covector R V i}
    (hf : P.Closed C k i f) : ∃ g, P.Link C k i f g := by
  obtain ⟨a,b,h⟩ := H.homotopy hk hi
  refine ⟨f.comp b,fun v => ?_⟩
  change f (b _) - P.x k • f v ∈ P.J k
  rw [← map_smul,h,map_add,sub_add_cancel_right]
  exact (P.J k).neg_mem (hf _)

/-- For the kth quotient the dual homology vanishes in all positions i > k. -/
theorem dual_zero (hki : k < i) (hi : i ≤ s)
    {f : Covector R V i} (hf : P.Closed C k i f) : P.Boundary C k i f := by
  induction hi using Nat.decreasingInduction generalizing k with
  | self =>
    obtain ⟨g,hg⟩ := H.up hki le_rfl hf
    refine ⟨0,fun v => ?_⟩
    have hz := hg v
    rw [H.trunc,map_zero,zero_sub,Submodule.neg_mem_iff] at hz
    rw [LinearMap.zero_apply,sub_zero]
    exact P.cancel _ hki _ hz
  | of_succ i hi ih =>
    have hk := hki.trans hi
    obtain ⟨g,hg⟩ := H.up hk hi.le hf
    exact hg.descend hk (ih (Nat.succ_lt_succ hki) (hg.closed hk))

theorem connecting (hk : k < s) {f : Covector R V k} {g : Covector R V (k+1)}
    (h : P.Link C k k f g) :
    P.Boundary C k k f ↔ P.Boundary C (k+1) (k+1) g := by
  refine ⟨?_,h.descend hk⟩
  rintro ⟨b,hb⟩
  have hc : P.Closed C k (k+1) (g - P.x k • b) := by
    intro v
    have he := (P.J k).add_mem (h v) ((P.J k).mul_mem_left (P.x k) (hb v))
    rw [mul_sub,sub_add_sub_cancel] at he
    exact he
  obtain ⟨a,ha⟩ := H.dual_zero (Nat.lt_succ_self k) hk hc
  refine ⟨a,fun v => (P.step k hk _).mpr ⟨b v,?_⟩⟩
  rw [sub_right_comm]
  exact ha v

end Resolution
end Cochains

end Cumulants

end
end CommutingLifts
