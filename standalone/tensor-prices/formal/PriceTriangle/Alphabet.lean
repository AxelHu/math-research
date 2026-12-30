module
public import PriceTriangle.Increment

/-!
# The four unseen alphabets

The old map keeps x, y, x+y, or no original letter. The mixed readings
become b, a, a-b, or the full pairs (a,b) on its kernel. Every side
keeping two original letters is injective and costs no increment.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Triangle
open Module

variable {K V I : Type*} [Field K] [AddCommGroup V] [Module K V]
  [DecidableEq I] (a b : I → Dual K V) (s : Finset I)

def mixed : (V × V) →ₗ[K] (I → K) := readout (fun i => (a i).coprod (b i)) s

theorem mixed_apply (x y : V) (i : I) :
    mixed a b s (x,y) i = if i ∈ s then a i x + b i y else 0 := by
  rw [mixed,readout_apply,LinearMap.coprod_apply]

variable [FiniteDimensional K V]

theorem increment_a :
    let M := LinearMap.fst K V V
    logSize (M.prod (mixed a b s)) - logSize M =
      (Set.finrank K (b '' ↑s) : ℝ) * Real.log (Nat.card K : ℝ) := by
  apply log_increment _ _ (LinearMap.inr K V V) (LinearMap.range_inr K V V)
  apply LinearMap.ext
  intro x
  funext i
  rw [LinearMap.comp_apply,LinearMap.inr_apply,mixed_apply,readout_apply,map_zero,zero_add]

theorem increment_b :
    let M := LinearMap.snd K V V
    logSize (M.prod (mixed a b s)) - logSize M =
      (Set.finrank K (a '' ↑s) : ℝ) * Real.log (Nat.card K : ℝ) := by
  apply log_increment _ _ (LinearMap.inl K V V) (LinearMap.range_inl K V V)
  apply LinearMap.ext
  intro x
  funext i
  rw [LinearMap.comp_apply,LinearMap.inl_apply,mixed_apply,readout_apply,map_zero,add_zero]

def sumLetter (K V : Type*) [Field K] [AddCommGroup V] [Module K V] : (V × V) →ₗ[K] V :=
  LinearMap.fst K V V + LinearMap.snd K V V

theorem increment_c :
    let M := sumLetter K V
    logSize (M.prod (mixed a b s)) - logSize M =
      (Set.finrank K ((a-b) '' ↑s) : ℝ) * Real.log (Nat.card K : ℝ) := by
  let e : V →ₗ[K] V × V := LinearMap.id.prod (-LinearMap.id)
  have he : e.range = (sumLetter K V).ker := by
    ext p
    constructor
    · rintro ⟨x,rfl⟩
      change x + -x = 0
      simp
    intro hp
    change p.1 + p.2 = 0 at hp
    exact ⟨p.1,Prod.ext rfl (eq_neg_of_add_eq_zero_right hp).symm⟩
  apply log_increment _ _ e he
  apply LinearMap.ext
  intro x
  funext i
  change mixed a b s (x,-x) i = _
  rw [mixed_apply,readout_apply,map_neg,Pi.sub_apply,LinearMap.sub_apply,sub_eq_add_neg]

theorem increment_empty :
    let M := (0 : (V × V) →ₗ[K] V)
    logSize (M.prod (mixed a b s)) - logSize M =
      (Set.finrank K ((fun i => (a i,b i)) '' ↑s) : ℝ) * Real.log (Nat.card K : ℝ) := by
  let e : (Dual K V × Dual K V) ≃ₗ[K] Dual K (V × V) := LinearMap.coprodEquiv K
  have h₁ : Set.finrank K ((fun i => (a i).coprod (b i)) '' ↑s) =
      Set.finrank K ((fun i => (a i,b i)) '' ↑s) := by
    have h := e.finrank_map_eq (Submodule.span K ((fun i => (a i,b i)) '' ↑s))
    rw [Submodule.map_span,Set.image_image] at h
    exact h
  rw [← h₁]
  apply log_increment _ _ LinearMap.id
  · rw [LinearMap.range_id,LinearMap.ker_zero]
  exact rfl

omit [FiniteDimensional K V] in
theorem pairs_injective :
    Function.Injective ((LinearMap.fst K V V).prod (LinearMap.snd K V V)) ∧
    Function.Injective ((LinearMap.fst K V V).prod (sumLetter K V)) ∧
    Function.Injective ((LinearMap.snd K V V).prod (sumLetter K V)) := by
  refine ⟨fun _ _ h => h,?_,?_⟩
  · rintro ⟨x,y⟩ ⟨x',y'⟩ h
    change (x,x+y) = (x',x'+y') at h
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨h.1,add_left_cancel (by rw [h.2,h.1])⟩
  rintro ⟨x,y⟩ ⟨x',y'⟩ h
  change (y,x+y) = (y',x'+y') at h
  simp only [Prod.mk.injEq] at h ⊢
  exact ⟨add_right_cancel (by rw [h.2,h.1]),h.1⟩

end PhasePrices.Triangle
