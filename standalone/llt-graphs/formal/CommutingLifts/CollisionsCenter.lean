module
public import CommutingLifts.CollisionsEmbedded

/-!
# Translation of the original splines and the divided projection
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Restrictions MvPolynomial Matrix
open scoped Classical
namespace Bridge

variable {K T V C L : Type*} [LinearOrder T]
    [LinearOrder V] [LinearOrder C] [LinearOrder L]
    [Fintype T] [Fintype V] [Fintype C] [Fintype L]
    [CommRing K] [IsDomain K] [UniqueFactorizationMonoid K]
    {g : Grid V C T} {s : ℕ} (D : g.Setting s) (A : Stock V L)


/-- Subtract one variable from each variable. The chosen reference is
the same throughout a block. This works even for singular substitutions. -/
def center {U : Type*} (K : Type*) [CommRing K] (r : U → U) :
    MvPolynomial U K →ₐ[K] MvPolynomial U K :=
  aeval fun u => X u - X (r u)

section
variable {U W : Type*} {r : U → U} {t : W → W} (K : Type*) [CommRing K]

@[simp] theorem center_X (u : U) : center K r (X u) = X u - X (r u) := aeval_X _ _

theorem center_difference {u v : U} (h : r u = r v) :
    center K r (X u - X v) = X u - X v := by
  rw [map_sub,center_X,center_X,h,sub_sub_sub_cancel_right]

theorem center_map (f : U → W) (hf : ∀ i, f (r i) = t (f i)) (p : MvPolynomial U K) :
    center K t (aeval (fun u => (X (f u) : MvPolynomial W K)) p) =
      aeval (fun u => X (f u)) (center K r p) := by
  let F : MvPolynomial U K →ₐ[K] MvPolynomial W K := aeval (fun u => (X (f u) : MvPolynomial W K))
  have h : (center K t).comp F = F.comp (center K r) := by
    ext u
    simp [F,hf]
  exact DFunLike.congr_fun h p

end

omit [LinearOrder L] [Fintype V] [Fintype C] [Fintype L] [Fintype T]
  [IsDomain K] [UniqueFactorizationMonoid K] in
theorem center_spl {B : Setoid T} {r : T → V}
    (hr : ∀ i j, B i j → r i = r j)
    {f : A.Word → MvPolynomial V K} (hf : A.Spl (g.graph B) f) :
    A.Spl (g.graph B) (fun w => center K (r ∘ g.tag) (f w)) := by
  intro i j hij w
  obtain ⟨u,hu⟩ := hf i j hij w
  exact ⟨center K (r ∘ g.tag) u, by
    rw [← map_sub,hu,map_mul,center_difference K (r := r ∘ g.tag) (hr _ _ hij.2)]⟩

omit [LinearOrder L] [Fintype L] [Fintype C] [Fintype T] [IsDomain K]
  [UniqueFactorizationMonoid K] in
theorem center_alt (r : T → V) (f : A.Word → MvPolynomial V K) (w : A.Word) :
    center K (g.col ∘ r ∘ g.diag) (g.alt A f w) =
      g.alt A (fun y => center K (r ∘ g.tag) (f y)) w := by
  rw [g.expand,g.expand,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul]
  congr 1
  · simp [center]
  · exact center_map K g.col (fun _ => rfl) _

omit [Fintype T] [IsDomain K] [UniqueFactorizationMonoid K] in
theorem center_denominator (r : T → V) :
    center K (g.col ∘ r ∘ g.diag) (g.denominator K) = g.denominator K := by
  rw [Grid.denominator,map_prod]
  apply Finset.prod_congr rfl
  intro e _
  split
  · next he =>
    rw [map_pow]
    exact congrArg (· ^ g.base e) (center_difference K
      (r := g.col ∘ r ∘ g.diag) (congrArg (g.col ∘ r) he))
  · rw [pow_zero,map_one]

omit [LinearOrder L] [Fintype L] [Fintype T] in
theorem center_project (r : T → V) {f : A.Word → MvPolynomial V K}
    (hf : A.Spl (g.graph ⊥) f) (w : A.Word) :
    center K (g.tag ∘ r) (g.project A f w) =
      g.project A (fun y => center K (r ∘ g.tag) (f y)) w := by
  rw [Grid.project,Grid.project,← center_alt,g.recover _ (g.internal_dvd A hf w),map_mul,
    center_denominator,g.cancel,g.cancel]
  exact center_map K g.diag (fun _ => rfl) _

end Bridge

end Collisions

end
end CommutingLifts
