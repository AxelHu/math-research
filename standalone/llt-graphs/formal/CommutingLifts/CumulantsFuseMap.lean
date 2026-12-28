module
public import CommutingLifts.CumulantsCompareStep

/-!
# Fusion is the full quotient on actual cochains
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
    {g : Grid V C T} {s t : ℕ} {D : g.Setting s} {B : g.Setting t}
    (A : Stock V L) [CommRing K] [IsDomain K] [UniqueFactorizationMonoid K]

variable (D : g.Setting (s+1)) {i j : Clr (s+1)} (H : Fusion i j)

def fuse : g.Setting s := ⟨H.q ∘ D.c,D.b,D.ok⟩

omit [Fintype T] in
theorem fuse_index (π : Part s) :
    Setoid.comap D.c (H.region.inc π) = Setoid.comap (D.fuse H).c π := rfl

omit [Fintype L] in
theorem fuse_w (π : Part s) :
    D.w A (H.region.inc π) = (D.fuse H).w A π := by
  funext a
  unfold w exponent
  apply Finset.sum_congr rfl
  intro b _
  apply if_congr Iff.rfl rfl rfl

variable (K : Type*) [CommRing K] [IsDomain K] [UniqueFactorizationMonoid K]

theorem fuse_T (π σ : Part s) (h : σ ≤ π) :
    ((D.F A K).T (H.region.inc π) (H.region.inc σ) ((H.region.order _ _).mpr h)).map
      (H.reduce K) = ((D.fuse H).F A K).T π σ h := by
  let k := (H.region.order _ _).mpr h
  change (((D.R A K).display.step (H.region.inc π) (H.region.inc σ) k).map
    (D.identify K)).map (H.reduce K) =
      (((D.fuse H).R A K).display.step π σ h).map ((D.fuse H).identify K)
  rw [same_step (D := D) (B := D.fuse H) A (D.fuse_index H π) (D.fuse_index H σ) k h rfl]
  exact Matrix.ext fun _ _ => H.specialize_identify K D.c _

theorem fuse_choice {M : Type*} [LinearOrder M] [Fintype M] {U : Stock V M}
    {P : Matrix U.Word A.Word K} (hP : A.Natural U P) (π : Part s) :
    (D.choose hP (H.region.inc π)).map (H.reduce K) = (D.fuse H).choose hP π := by
  rw [choose,choose,same_choice (D := D) (B := D.fuse H) A (D.fuse_index H π) hP]
  exact Matrix.ext fun _ _ => H.specialize_identify K D.c _

def restriction :
    System.Transport (D.F A K) ((D.fuse H).F A K) H.region where
  atPart _ := LinearMap.pi fun a => (H.reduce K).toLinearMap.comp (LinearMap.proj a)
  respect π x := by
    rw [← D.fuse_T A H K π ⊥ bot_le]
    funext b
    simp only [mulVec,dotProduct,Matrix.map_apply,LinearMap.pi_apply,LinearMap.comp_apply,
      LinearMap.proj_apply,AlgHom.toLinearMap_apply,map_sum,map_mul]

theorem restriction_grade (d : ℕ) :
    (D.restriction A H K).Preserves (D.w A) d ((D.fuse H).w A) d := by
  intro π x a
  rw [D.fuse_w A H]
  exact (H.homogeneous K _ _ (x a)).symm

theorem restriction_surj (n : ℕ) :
    Function.Surjective ((D.restriction A H K).apply n) := by
  intro v
  let val (l : Chains.Cell (Restrictions.Part (s+1)) n) (a : g.Tableau A) : Pol K (s+1) :=
    if h : ∃ k, H.region.cell k = l then H.expand K (v ⟨h.choose,a⟩) else 0
  refine ⟨fun e => val e.1 e.2,?_⟩
  funext e
  change H.reduce K (val (H.region.cell e.1) e.2) = v e
  have h : ∃ k, H.region.cell k = H.region.cell e.1 := ⟨e.1,rfl⟩
  dsimp only [val]
  rw [dite_eq_left h,H.region.cell_inj h.choose_spec,H.retract]

end Grid.Setting

end Cumulants

end
end CommutingLifts
