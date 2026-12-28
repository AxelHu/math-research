module
public import CommutingLifts.CumulantsDelay

/-!
# Canonical regrading of identical tableau diagrams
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

/-- Two presentations with the same specialization and coordinates,
possibly in different internal degrees. -/
structure Aligned (D B : g.Setting s) (K : Type*) [CommRing K] [IsDomain K]
    [UniqueFactorizationMonoid K] (d f : ℕ) : Prop where
  same : B.c = D.c
  bottom : ∀ π, (D.F A K).T π ⊥ bot_le = (B.F A K).T π ⊥ bot_le
  match_degree : ∀ π i, Degree.slice (V := Fin s) (K := K) (D.w A π i) d =
    Degree.slice (B.w A π i) f

namespace Aligned

variable {A} {d f : ℕ} (q : Aligned A D B K d f)

include q in
theorem flip : Aligned A B D K f d :=
  ⟨q.same.symm, fun π => (q.bottom π).symm, fun π i => (q.match_degree π i).symm⟩

def copy : System.Transport (D.F A K) (B.F A K) (Subposet.same s) where
  atPart _ := LinearMap.id
  respect π x := by
    change (B.F A K).T π ⊥ bot_le *ᵥ x = (D.F A K).T π ⊥ bot_le *ᵥ x
    rw [q.bottom]

theorem aligned : q.copy.Preserves (D.w A) d (B.w A) f := by
  intro π x i
  exact DFunLike.congr_fun (q.match_degree π i).symm (x i)

def morph : Morph (D.complex A K d) (B.complex A K f) :=
  q.copy.morph (g.grade _ _ _ D.ok) (g.grade _ _ _ B.ok) q.aligned

theorem realize (n : ℕ) (x : System.Term (D.w A) d K n)
    (l : Chains.Cell (Restrictions.Part s) n) (i : g.Tableau A) :
    (B.F A K).push (B.w A) f n (q.morph.app n x) ⟨l,i⟩ =
    (D.F A K).push (D.w A) d n x ⟨l,i⟩ := by
  have h := q.copy.pushed q.aligned x
  have he : (Subposet.same s).cell l = l := Subtype.ext (List.map_id _)
  refine (congrFun h ⟨l,i⟩).trans ?_
  change (D.F A K).push (D.w A) d n x ⟨(Subposet.same s).cell l,i⟩ = _
  rw [he]

theorem inverse (x : D.H A K d) : q.flip.morph.top s (q.morph.top s x) = x := by
  obtain ⟨v,rfl⟩ := D.surj d A K x
  change D.quotient d A K (q.flip.morph.app _ (q.morph.app _ v)) = D.quotient d A K v
  apply congrArg
  apply (D.F A K).push_inj (D.w A) d _
  funext i
  exact (q.flip.realize _ _ i.1 i.2).trans (q.realize _ v i.1 i.2)

def equiv : D.H A K d ≃ₗ[K] B.H A K f :=
  LinearEquiv.ofLinearMap (q.morph.top s) (q.flip.morph.top s)
    (LinearMap.ext q.flip.inverse) (LinearMap.ext q.inverse)

theorem natural {P : Matrix A.Word A.Word K} (hP : A.Natural A P)
    (x : D.H A K d) : q.equiv (D.onTop d hP x) = B.onTop f hP (q.equiv x) := by
  have hc (π : Part s) : D.choose hP π = B.choose hP π := by
    have he : Setoid.comap D.c π = Setoid.comap B.c π := by rw [q.same]
    have hid : D.identify K = B.identify K := by rw [identify,identify,q.same]
    rw [choose,choose,same_choice (D := D) (B := B) A he hP,hid]
  obtain ⟨v,rfl⟩ := D.surj d A K x
  rw [D.on_class]
  change B.quotient f A K (q.morph.app (s+1) (D.gradedMap d hP (s+1) v)) = B.onTop f hP (B.quotient f A K (q.morph.app _ v))
  rw [B.on_class]
  apply congrArg
  apply (B.F A K).push_inj (B.w A) f _
  funext i
  refine (q.realize _ _ i.1 i.2).trans ?_
  rw [D.realizes,B.realizes]
  let π := i.1.val.headD ⊤
  let u := (D.F A K).push (D.w A) d (s+1) v
  let z := (B.F A K).push (B.w A) f (s+1) (q.morph.app _ v)
  have hz : (fun j : g.Tableau A => z ⟨i.1,j⟩) = (fun j => u ⟨i.1,j⟩) :=
    funext (q.realize (s+1) v i.1)
  change (D.choose hP π *ᵥ (fun j => u ⟨i.1,j⟩)) i.2 =
    (B.choose hP π *ᵥ (fun j => z ⟨i.1,j⟩)) i.2
  rw [hc,hz]
  rfl

end Aligned

namespace Delay

variable {A} {m d f : ℕ} (u : Delay A D B m)

include u in
theorem regrade (K : Type*) [CommRing K] [IsDomain K] [UniqueFactorizationMonoid K]
    (he : d = m+f) : Aligned A D B K d f where
  same := u.col
  bottom π := u.same_T A K π ⊥ bot_le
  match_degree π i := by rw [u.weight,he,Degree.offset]

end Delay
end Grid.Setting

end Cumulants

end
end CommutingLifts
