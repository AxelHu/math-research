module
public import CommutingLifts.CumulantsShiftAction

/-!
# Commutation of independent increases and vanishing of loops
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Grid.Setting
open ColorTable Equiv Matrix Restrictions Coordinate Stock MvPolynomial Cochains
open scoped Classical

variable {V C T L K : Type*} [LinearOrder V] [LinearOrder C] [LinearOrder T]
    [Fintype V] [Fintype C] [Fintype T] [LinearOrder L] [Fintype L]
    {g : Grid V C T} {s : ℕ} {D B : g.Setting s} {e : Pairs T}
    (A : Stock V L) [CommRing K] [IsDomain K] [UniqueFactorizationMonoid K]

namespace Rise

variable {E F : g.Setting s} {a : Pairs T} (h : Rise D B e) (k : Rise E F e)
    (p : Rise D E a) (q : Rise B F a)
    (K : Type*) [CommRing K] [IsDomain K] [UniqueFactorizationMonoid K]

theorem square (n : ℕ) (x : (D.F A K).diagram.Vec n) :
    (k.inclusion A K).apply n ((p.inclusion A K).apply n x) =
    (q.inclusion A K).apply n ((h.inclusion A K).apply n x) := by
  funext u
  rcases u with ⟨l,i⟩
  have he : ∀ π, E.multiplier e π K = D.multiplier e π K := by
    intro π
    simp only [multiplier,joined,p.col]
    exact if_congr Iff.rfl rfl rfl
  have ha : ∀ π, B.multiplier a π K = D.multiplier a π K := by
    intro π
    simp only [multiplier,joined,h.col]
    exact if_congr Iff.rfl rfl rfl
  refine (k.at_cell A K _ l i).trans (Eq.trans ?_ (q.at_cell A K _ l i).symm)
  rw [he,ha]
  have hx := p.at_cell A K x l i
  have hy := h.at_cell A K x l i
  exact (congrArg (_ * ·) hx).trans ((mul_left_comm _ _ _).trans (congrArg (_ * ·) hy.symm))

theorem graded_square (d n : ℕ) (x : System.Term (D.w A) d K n) :
    (k.morph A K d).app n ((p.morph A K d).app n x) =
      (q.morph A K d).app n ((h.morph A K d).app n x) := by
  apply (F.F A K).push_inj (F.w A) d n
  change (F.F A K).push _ _ _ ((k.inclusion A K).grade _ _ _ _ _
      ((p.inclusion A K).grade _ _ _ _ _ x)) =
    (F.F A K).push _ _ _ ((q.inclusion A K).grade _ _ _ _ _
      ((h.inclusion A K).grade _ _ _ _ _ x))
  rw [System.Transport.pushed _ (k.preserves A K d),
    System.Transport.pushed _ (p.preserves A K d),
    System.Transport.pushed _ (q.preserves A K d),
    System.Transport.pushed _ (h.preserves A K d),square A h k p q]

theorem commute (d : ℕ) (x : D.H A K d) :
    k.shift A K d (p.shift A K d x) = q.shift A K d (h.shift A K d x) := by
  obtain ⟨u,rfl⟩ := D.surj d A K x
  rw [p.on_class,k.on_class,h.on_class,q.on_class,graded_square A h k p q]

theorem loop_vanish (he : D.c e.val.1 = D.c e.val.2) (d : ℕ) (x : D.H A K d) :
    h.shift A K d x = 0 := by
  obtain ⟨v,rfl⟩ := D.surj d A K x
  have hz : (h.morph A K d).app (s+1) v = 0 := by
    apply (B.F A K).push_inj (B.w A) d _
    change (B.F A K).push _ _ _ ((h.inclusion A K).grade _ _ _ _ _ v) = _
    rw [System.Transport.pushed _ (h.preserves A K d),map_zero]
    funext u
    rcases u with ⟨l,i⟩
    refine (h.at_cell A K _ l i).trans ?_
    simp [multiplier,joined,he]
  rw [h.on_class,hz,map_zero]

end Rise
end Grid.Setting

end Cumulants

end
end CommutingLifts
