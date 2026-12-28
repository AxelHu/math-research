module
public import CommutingLifts.CumulantsRiseMap
public import CommutingLifts.CumulantsFuseMap

/-!
# The hyperplane quotient on each relative term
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

variable (h : Rise D B e) (K : Type*) [CommRing K] [IsDomain K] [UniqueFactorizationMonoid K]
    {n : ℕ}

theorem at_cell (v : (D.F A K).diagram.Vec n)
    (l : Chains.Cell (Restrictions.Part s) n) (i : g.Tableau A) :
    (h.inclusion A K).apply n v ⟨l,i⟩ =
      D.multiplier e (l.val.headD ⊤) K * v ⟨l,i⟩ := by
  have he : (Subposet.same s).cell l = l := Subtype.ext (List.map_id _)
  change _ * v ⟨(Subposet.same s).cell l,i⟩ = _
  rw [he]

omit [Fintype T] [UniqueFactorizationMonoid K] in
theorem regular (he : D.c e.val.1 ≠ D.c e.val.2) (π : Part s) :
    D.multiplier e π K ≠ 0 := by
  rw [multiplier]
  split
  · exact sub_ne_zero.mpr (fun hh => he (color_inj hh))
  · exact one_ne_zero

theorem one_to_one (he : D.c e.val.1 ≠ D.c e.val.2) :
    Function.Injective ((h.inclusion A K).apply n) := by
  intro x y hxy
  funext a
  rcases a with ⟨l,i⟩
  have h' := congrFun hxy ⟨l,i⟩
  exact mul_left_cancel₀ (regular K he (l.val.headD ⊤))
    ((h.at_cell A K x l i).symm.trans (h'.trans (h.at_cell A K y l i)))

end Rise
end Grid.Setting


namespace Grid.Setting
open ColorTable Equiv Matrix Restrictions Coordinate Stock MvPolynomial Cochains
open scoped Classical

variable {V C T L K : Type*} [LinearOrder V] [LinearOrder C] [LinearOrder T]
    [Fintype V] [Fintype C] [Fintype T] [LinearOrder L] [Fintype L]
    {g : Grid V C T} {s : ℕ} {D B : g.Setting (s+1)} {e : Pairs T}
    (A : Stock V L) [CommRing K] [IsDomain K] [UniqueFactorizationMonoid K]

namespace Rise
variable (h : Rise D B e) (K : Type*) [CommRing K] [IsDomain K] [UniqueFactorizationMonoid K]
    (H : Fusion (D.c e.val.1) (D.c e.val.2))

include H in
theorem middle (n : ℕ) :
    Function.Exact ((h.inclusion A K).apply n) ((B.restriction A H K).apply n) := by
  intro v
  constructor
  · intro hv
    have hd (l : Chains.Cell (Restrictions.Part (s+1)) n) (i : g.Tableau A) :
        D.multiplier e (l.val.headD ⊤) K ∣ v ⟨l,i⟩ := by
      by_cases hj : D.joined e (l.val.headD ⊤)
      · rw [multiplier,ite_eq_left hj,← H.kernel]
        obtain ⟨a,rfl⟩ := (H.cells l).mpr hj
        exact congrFun hv ⟨a,i⟩
      · rw [multiplier,ite_eq_right hj]
        exact one_dvd _
    choose x hx using hd
    refine ⟨fun a => x a.1 a.2,?_⟩
    funext a
    rcases a with ⟨l,i⟩
    exact (h.at_cell A K (fun a => x a.1 a.2) l i).trans (hx l i).symm
  · rintro ⟨x,rfl⟩
    funext a
    rcases a with ⟨l,i⟩
    change H.reduce K ((h.inclusion A K).apply n x ⟨H.region.cell l,i⟩) = 0
    have hj : D.joined e ((H.region.cell l).val.headD ⊤) :=
      (H.cells _).mp ⟨l,rfl⟩
    apply (H.kernel K _).mpr
    refine ⟨x ⟨H.region.cell l,i⟩,?_⟩
    have ht := h.at_cell A K x (H.region.cell l) i
    rw [multiplier,ite_eq_left hj] at ht
    exact ht

end Rise
end Grid.Setting

end Cumulants

end
end CommutingLifts
