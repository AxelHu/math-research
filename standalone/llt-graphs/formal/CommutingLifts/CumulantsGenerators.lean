module
public import CommutingLifts.CumulantsLift

/-!
# Actual bad-word generators, vanishing on every row, and exact good values
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants
namespace Grid
open ColorTable

variable {V C T : Type*} [LinearOrder V] [LinearOrder C] [LinearOrder T] (g : Grid V C T)

open Equiv Finset MvPolynomial
open scoped Classical

variable {L K : Type*} [CommRing K] (A : Stock V L)

variable [Fintype V] [Fintype C]

variable [LinearOrder L] [IsDomain K] [UniqueFactorizationMonoid K]

omit [Fintype V] [Fintype C] [IsDomain K] [UniqueFactorizationMonoid K] in
theorem root_back (e : V × V) : g.root K e ∣ Stock.α K e := by
  unfold root Stock.α
  split
  · rw [← neg_sub,neg_dvd]
  · exact dvd_rfl

omit [Fintype V] [Fintype C] [LinearOrder L] [IsDomain K] [UniqueFactorizationMonoid K] in
theorem restore {E : V → V → Prop} {u v : V} {f : A.Word → MvPolynomial V K}
    (hf : A.Spl (fun a b => E a b ∧ ¬(a = u ∧ b = v)) f) :
    A.Spl E (g.root K (u,v) • f) := by
  intro a b he w
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub]
  by_cases hab : a = u ∧ b = v
  · obtain ⟨rfl,rfl⟩ := hab
    exact dvd_mul_of_dvd_left (g.root_dvd _ _) _
  · exact dvd_mul_of_dvd_right (hf _ _ ⟨he,hab⟩ w) _

omit [Fintype C] in
theorem necessary {B : Setoid T} (w : A.Word) {f : A.Word → MvPolynomial V K}
    (hf : A.Spl (g.graph B) f) (he : ∀ y, y < w → f y = 0) :
    Stock.pivot (g.root K) (g.graph B) (A.read w) ∣ f w :=
  A.lead (g.ordinary B) hf w he (g.root K) g.root_back

variable [Fintype L]

/-- A simultaneous choice specification. An invalid generator is
annihilated on the entire stock, not only on valid rows. -/
structure Generator (B : Setoid T) (w : A.Word) (f : A.Word → MvPolynomial V K) :
    Prop where
  spline : A.Spl (g.graph B) f
  early : ∀ y, y < w → f y = 0
  lead : f w = Stock.pivot (g.root K) (g.graph B) (A.read w)
  bad : ¬g.Valid (A.read w) → ∀ y, g.project A f y = 0

theorem generators (B : Setoid T) (w : A.Word) :
    ∃ f : A.Word → MvPolynomial V K, g.Generator A B w f := by
  have lift {E : V → V → Prop} (he : Stock.Interval E) :=
    A.lift he w (g.root K) (fun p => g.root_dvd p.1 p.2)
  by_cases hv : ∀ u v, g.Vert u v → A.read w v < A.read w u
  · by_cases hh : ∀ u v, g.Horiz u v → A.read w u ≤ A.read w v
    · obtain ⟨f,hf,he,hl⟩ := lift (g.ordinary B)
      exact ⟨f,hf,he,hl,fun h => (h ⟨hv,hh⟩).elim⟩
    push Not at hh
    obtain ⟨u,v,h,hi⟩ := hh
    have hg : g.graph B u v := ⟨g.horizontal h, by rw [h.1]⟩
    obtain ⟨f,hf,he,hl⟩ := lift (g.horizontal_less B h)
    refine ⟨g.root K (u,v) • f,g.restore A hf,?_,?_,?_⟩
    · intro y hy
      rw [Pi.smul_apply,he y hy,smul_zero]
    · rw [Pi.smul_apply, smul_eq_mul, hl]
      exact Stock.remove _ _ _ hg hi
    · intro _ y
      exact g.killed A h
        (fun _ _ hs hd => ⟨g.graph_mono bot_le hs,hd⟩) hf y
  push Not at hv
  obtain ⟨u,v,h,hi⟩ := hv
  obtain ⟨f,hf,he,hl⟩ := lift (g.vertical_more B h)
  refine ⟨f,fun _ _ hs => hf _ _ (.inl hs),he,?_,?_⟩
  · exact hl.trans (Stock.extra _ _ _ hi)
  · intro _ y
    exact g.all_zero A (g.vanish A h (hf u v (.inr ⟨rfl,rfl⟩)) y)

variable [Fintype T]

omit [Fintype L] [UniqueFactorizationMonoid K] in
theorem evaluated {B : Setoid T} {w : A.Word} {f : A.Word → MvPolynomial V K}
    (hf : g.Generator A B w f) (hw : g.Valid (A.read w)) :
    g.project A f w = blocks K B (g.inv (A.read w)) := by
  rw [project,g.pivot A hw hf.early,hf.lead,g.good_value B hw,g.cancel,g.regroup]
  rfl

omit [Fintype T] [Fintype L] [UniqueFactorizationMonoid K] in
theorem initial {w : A.Word} {f : A.Word → MvPolynomial V K}
    (hw : g.Valid (A.read w)) (he : ∀ y, y ≤ w → f y = 0) :
    g.project A f w = 0 := by
  apply g.all_zero A
  rw [g.pivot A hw (fun y h => he y h.le),he _ le_rfl,map_zero]

end Grid

end Cumulants

end
end CommutingLifts
