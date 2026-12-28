module
public import CommutingLifts.CumulantsShiftSquare

/-!
# Naturality under an additional shift, even if it becomes a loop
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
    {g : Grid V C T} {s : ℕ} {D B : g.Setting (s+1)} {e : Pairs T}
    (A : Stock V L) [CommRing K] [IsDomain K] [UniqueFactorizationMonoid K]

namespace Rise
variable (h : Rise D B e) (K : Type*) [CommRing K] [IsDomain K] [UniqueFactorizationMonoid K]
    (H : Fusion (D.c e.val.1) (D.c e.val.2))

variable {E F : g.Setting (s+1)} {a : Pairs T}
    (k : Rise E F e) (I : Fusion (E.c e.val.1) (E.c e.val.2))
    (hq : I.q = H.q) (p : Rise D E a) (q : Rise B F a)
    (r : Rise (B.fuse H) (F.fuse I) a)

omit [Fintype T] [IsDomain K] [UniqueFactorizationMonoid K] in
theorem specialize_multiplier (π : Part s) :
    H.reduce K (B.multiplier a (H.region.inc π) K) =
      (B.fuse H).multiplier a π K := by
  rw [multiplier,multiplier]
  have he : B.joined a (H.region.inc π) ↔ (B.fuse H).joined a π := Iff.rfl
  by_cases hj : (B.fuse H).joined a π
  · rw [ite_eq_left hj,ite_eq_left (he.mpr hj),map_sub,H.reduce_color,H.reduce_color]
    rfl
  · rw [ite_eq_right hj,ite_eq_right (mt he.mp hj),map_one]

include hq
theorem quotient_square (n : ℕ) (x : (B.F A K).diagram.Vec n) :
    (F.restriction A I K).apply n ((q.inclusion A K).apply n x) =
      (r.inclusion A K).apply n ((B.restriction A H K).apply n x) := by
  have hi : I.region.inc = H.region.inc := by
    change Setoid.comap I.q = Setoid.comap H.q
    rw [hq]
  have hr : I.reduce K = H.reduce K := by rw [Fusion.reduce,Fusion.reduce,hq]
  funext u
  rcases u with ⟨l,i⟩
  have hl : I.region.cell l = H.region.cell l :=
    Subtype.ext (congrArg (fun f => l.val.map f) hi)
  refine Eq.trans ?_ (r.at_cell A K _ l i).symm
  change I.reduce K ((q.inclusion A K).apply n x ⟨I.region.cell l,i⟩) =
    _ * H.reduce K (x ⟨H.region.cell l,i⟩)
  rw [hr,hl]
  refine (congrArg (H.reduce K) (q.at_cell A K x (H.region.cell l) i)).trans ?_
  have hh : (H.region.cell l).val.headD ⊤ = H.region.inc (l.val.headD ⊤) := H.region.head _
  rw [map_mul,hh,specialize_multiplier]

theorem graded_quotient_square (d n : ℕ) (x : System.Term (B.w A) d K n) :
    (k.seq A K I d).p.app n ((q.morph A K d).app n x) =
      (r.morph A K d).app n ((h.seq A K H d).p.app n x) := by
  apply ((F.fuse I).F A K).push_inj ((F.fuse I).w A) d n
  change ((F.fuse I).F A K).push _ _ _ ((F.restriction A I K).grade _ _ _ _ _
      ((q.inclusion A K).grade _ _ _ _ _ x)) =
    ((F.fuse I).F A K).push _ _ _ ((r.inclusion A K).grade _ _ _ _ _
      ((B.restriction A H K).grade _ _ _ _ _ x))
  rw [System.Transport.pushed _ (F.restriction_grade A I K d),
    System.Transport.pushed _ (q.preserves A K d),
    System.Transport.pushed _ (r.preserves A K d),
    System.Transport.pushed _ (B.restriction_grade A H K d),quotient_square A K H I hq q r]

include q in
/-- Naturality along the other directions. If a direction becomes a
loop after fusion, the map on the left of the equality is zero. -/
theorem natural_link (d : ℕ) (x : (B.fuse H).H A K d) :
    k.link A K I d (r.shift A K d x) = p.shift A K d (h.link A K H d x) :=
  (h.seq A K H d).natural s _ (k.seq A K I d) _ (p.morph A K d) (q.morph A K d)
    (r.morph A K d) (graded_square A h k p q K d _)
    (graded_quotient_square A h K H k I hq q r d _) x

end Rise
end Grid.Setting

end Cumulants

end
end CommutingLifts
