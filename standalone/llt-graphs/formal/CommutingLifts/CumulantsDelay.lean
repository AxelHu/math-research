module
public import CommutingLifts.CumulantsShiftNaturality

/-!
# When colors agree only the internal grading changes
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

/-- A simultaneous change on loops. The old generators have exactly m
additional units of internal degree in every fiber. -/
structure Delay (D B : g.Setting s) (m : ℕ) : Prop where
  col : B.c = D.c
  off : ∀ t : Pairs T, D.c t.val.1 ≠ D.c t.val.2 → B.b t = D.b t
  weight : ∀ π a, D.w A π a = m + B.w A π a

namespace Delay
variable {m : ℕ} (u : Delay A D B m)

omit [Fintype L] in
theorem refl (D : g.Setting s) : Delay A D D 0 :=
  ⟨rfl,fun _ _ => rfl,fun _ _ => (zero_add _).symm⟩

omit [Fintype L] in
theorem trans {l : ℕ} {E : g.Setting s} (v : Delay A B E l) (u : Delay A D B m) :
    Delay A D E (m+l) where
  col := v.col.trans u.col
  off a ha := (v.off a (by rw [u.col]; exact ha)).trans (u.off a ha)
  weight π a := by rw [u.weight,v.weight,add_assoc]

omit [Fintype L] in
theorem from_loop (h : Rise D B e) (he : D.c e.val.1 = D.c e.val.2) :
    Delay A D B 1 where
  col := h.col
  off t ht := by
    have hn : t ≠ e := by rintro rfl; contradiction
    rw [h.amount,ite_eq_right hn,add_zero]
  weight π a := by rw [h.weights A,ite_eq_left (show D.joined e π by simp [joined,he]),add_comm]

include u
omit [Fintype L] [IsDomain K] [UniqueFactorizationMonoid K] in
theorem factor (π σ : Part s) : offset D.c D.b π σ K = offset B.c B.b π σ K := by
  rw [u.col]
  apply Finset.prod_congr rfl
  intro t _
  by_cases ht : D.c t.val.1 = D.c t.val.2
  · simp [Split,ht]
  · rw [u.off t ht]

variable (K : Type*) [CommRing K] [IsDomain K] [UniqueFactorizationMonoid K]
theorem same_T (π σ : Part s) (k : σ ≤ π) :
    (D.F A K).T π σ k = (B.F A K).T π σ k := by
  have same (ρ : Part s) : Setoid.comap D.c ρ = Setoid.comap B.c ρ := by rw [u.col]
  have hr : offset D.c D.b π σ K * 1 = offset B.c B.b π σ K * 1 := by
    rw [u.factor A]
  have hs := compare_step (D := D) (B := B) A (same π) (same σ) k k hr
  rw [one_smul,one_smul] at hs
  change ((D.R A K).display.step π σ k).map (D.identify K) =
    ((B.R A K).display.step π σ k).map (B.identify K)
  have he : B.identify K = D.identify K := by rw [identify,identify,u.col]
  rw [hs,he]

theorem left_small {d : ℕ} (hd : d < m) :
    Subsingleton (D.H A K d) := by
  have hz (x : D.H A K d) : x = 0 := by
    obtain ⟨v,rfl⟩ := D.surj d A K x
    have he : v = 0 := by
      funext i
      have hh := i.2.2.property
      have := u.weight (i.1.val.headD ⊤) i.2.1
      omega
    rw [he,map_zero]
  exact ⟨fun a b => (hz a).trans (hz b).symm⟩

end Delay
end Grid.Setting

end Cumulants

end
end CommutingLifts
