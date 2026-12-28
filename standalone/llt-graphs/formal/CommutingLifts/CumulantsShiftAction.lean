module
public import CommutingLifts.CumulantsShiftSequence

/-!
# Equivariance of the connecting map, including repeated-letter transfers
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

variable {M : Type*} [LinearOrder M] [Fintype M] (U : Stock V M)
    {P : Matrix U.Word A.Word K} (hP : A.Natural U P)
    (h : Rise D B e) (n d : ℕ)

theorem act_inclusion (x : (D.F A K).diagram.Vec n) :
    (h.inclusion U K).apply n (D.cochain hP n x) =
    B.cochain hP n ((h.inclusion A K).apply n x) := by
  funext a
  rcases a with ⟨l,i⟩
  let π := l.val.headD ⊤
  let v : g.Tableau A → Pol K s := fun j => x ⟨l,j⟩
  have he : (fun j : g.Tableau A => (h.inclusion A K).apply n x ⟨l,j⟩) =
      D.multiplier e π K • v := funext fun j => h.at_cell A K x l j
  refine (h.at_cell U K (D.cochain hP n x) l i).trans ?_
  change D.multiplier e π K * (D.choose hP π *ᵥ v) i =
    (B.choose hP π *ᵥ (fun j => (h.inclusion A K).apply n x ⟨l,j⟩)) i
  rw [he,mulVec_smul,h.change_act A K hP]
  rfl

theorem act_morphism (x : System.Term (D.w A) d K n) :
    (h.morph U K d).app n (D.gradedMap d hP n x) =
    B.gradedMap d hP n ((h.morph A K d).app n x) := by
  apply (B.F U K).push_inj (B.w U) d n
  change (B.F U K).push _ _ _ ((h.inclusion U K).grade _ _ _ _ _ _) =
    (B.F U K).push _ _ _ (B.gradedMap d hP n ((h.inclusion A K).grade _ _ _ _ _ _))
  rw [System.Transport.pushed _ (h.preserves U K d),D.realizes,B.realizes,
    System.Transport.pushed _ (h.preserves A K d),act_inclusion]

theorem act_shift (x : D.H A K d) :
    h.shift U K d (D.onTop d hP x) = B.onTop d hP (h.shift A K d x) := by
  obtain ⟨v,rfl⟩ := D.surj d A K x
  rw [D.on_class,h.on_class,h.on_class,B.on_class,act_morphism]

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

variable {M : Type*} [LinearOrder M] [Fintype M] (U : Stock V M)
    {P : Matrix U.Word A.Word K} (hP : A.Natural U P)
    (n d : ℕ)

theorem act_restrict (x : (B.F A K).diagram.Vec n) :
    (B.restriction U H K).apply n (B.cochain hP n x) =
    (B.fuse H).cochain hP n ((B.restriction A H K).apply n x) := by
  funext a
  rcases a with ⟨l,i⟩
  let y : g.Tableau A → Pol K (s+1) := fun j => x ⟨H.region.cell l,j⟩
  change H.reduce K ((B.choose hP ((H.region.cell l).val.headD ⊤) *ᵥ y) i) =
    ((B.fuse H).choose hP (l.val.headD ⊤) *ᵥ (fun j => H.reduce K (y j))) i
  have hl : (H.region.cell l).val.headD ⊤ = H.region.inc (l.val.headD ⊤) := H.region.head _
  rw [hl,← B.fuse_choice A H K hP]
  simp only [mulVec,dotProduct,map_sum,map_mul]
  rfl

theorem act_quotient (x : System.Term (B.w A) d K n) :
    (h.seq U K H d).p.app n (B.gradedMap d hP n x) =
    (B.fuse H).gradedMap d hP n ((h.seq A K H d).p.app n x) := by
  let G := B.fuse H
  apply (G.F U K).push_inj (G.w U) d n
  change (G.F U K).push _ _ _ ((B.restriction U H K).grade _ _ _ _ _ _) =
    (G.F U K).push _ _ _ (G.gradedMap d hP n ((B.restriction A H K).grade _ _ _ _ _ _))
  rw [System.Transport.pushed _ (B.restriction_grade U H K d),B.realizes,G.realizes,
    System.Transport.pushed _ (B.restriction_grade A H K d),act_restrict]

theorem act_link (x : (B.fuse H).H A K d) :
    h.link U K H d ((B.fuse H).onTop d hP x) = D.onTop d hP (h.link A K H d x) :=
  (h.seq A K H d).natural s _ (h.seq U K H d) _ (D.operator A K d hP)
    (B.operator A K d hP) ((B.fuse H).operator A K d hP)
    (act_morphism A U hP h _ _) (h.act_quotient A K H U hP _ _) x

/-- Equivariant deletion-contraction in each degree. It applies over
the integers, including when either endpoint is the distinguished zero. -/
theorem equivariant_shift :
    let a := h.link (standard V) K H d
    let b := h.shift (standard V) K d
    Function.Injective a ∧ Function.Exact a b ∧ Function.Surjective b ∧
      (∀ σ x, a ((B.fuse H).rep d K σ x) = D.rep d K σ (a x)) ∧
      (∀ σ y, b (D.rep d K σ y) = B.rep d K σ (b y)) := by
  obtain ⟨hi,hm,hs⟩ := h.shift_exact (standard V) K H d
  exact ⟨hi,hm,hs,fun σ => h.act_link _ K H _ (act_nat K σ) d,
    fun σ => act_shift _ _ (act_nat K σ) h d⟩

end Rise
end Grid.Setting

end Cumulants

end
end CommutingLifts
