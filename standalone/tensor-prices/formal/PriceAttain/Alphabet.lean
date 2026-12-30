module

public import PriceAttain.Product
public import PriceDescent.Joint

/-! Adding unused alphabet coordinates preserves both degree obstructions. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Attain

open PhasePrices.Polar PhasePrices.Witt.Path Finset
open scoped Classical

variable {K : Type*} [Field K] {X : Type*} [Fintype X] {m d n r p a : ℕ}

/-- A coefficient row as an actual K-linear readout. -/
def row (v : X → K) : (X → K) →ₗ[K] K :=
  { formOf v with
    map_smul' := fun z x => by
      change (∑ i, v i * (z * x i)) = z * ∑ i, v i * x i
      rw [mul_sum]
      exact sum_congr rfl fun i _ => mul_left_comm _ _ _ }

def readings (m : ℕ) (S : Finset (X → K)) (j : S) :
    (Fin m → X → K) →+ (Fin m → K) :=
  axes m (row j.val).toAddMonoidHom

def first (m : ℕ) [NeZero m] (T : Type*) [AddCommGroup T] : (Fin m → T) →+ T :=
  Pi.evalAddMonoidHom (fun _ => T) 0

def constant (m : ℕ) (T : Type*) [AddCommGroup T] : T →+ (Fin m → T) :=
  AddMonoidHom.mk' (fun x _ => x) (fun _ _ => rfl)

def both (hm : 2 ≤ m) (T : Type*) [AddCommGroup T] : (Fin m → T) →+ T × T :=
  AddMonoidHom.mk' (fun x => (x ⟨0,by omega⟩, x ⟨1,hm⟩)) (fun _ _ => rfl)

def repeatSecond (m : ℕ) (T : Type*) [AddCommGroup T] : T × T →+ (Fin m → T) :=
  AddMonoidHom.mk' (fun x i => if i.val = 0 then x.1 else x.2) (by
    intro x y
    funext i
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
    split <;> rfl)

theorem gap_first [NeZero m] {S : Finset (X → K)} {f : (X → K) → UnitAddCircle}
    (h : Gap (fun j : S => formOf j.val) f d n) :
    Gap (readings m S) (f ∘ first m (X → K)) d n := by
  refine gap_pull _ (constant m _) ?_ ?_ (fun _ => rfl) h
  · exact fun j => ⟨j, first m K, fun _ => rfl⟩
  exact fun j => ⟨j, constant m K, fun _ => rfl⟩

theorem gap_both (hm : 2 ≤ m) {S : Finset (X → K)}
    {f : (X → K) × (X → K) → UnitAddCircle}
    (h : Gap (fun j : S => twoReadout j.val) f d n) :
    Gap (readings m S) (f ∘ both hm (X → K)) d n := by
  refine gap_pull _ (repeatSecond m _) ?_ ?_ (fun _ => rfl) h
  · exact fun j => ⟨j, both hm K, fun _ => rfl⟩
  intro j
  refine ⟨j, repeatSecond m K, ?_⟩
  intro y
  funext i
  change formOf j.val (if i.val = 0 then y.1 else y.2) =
    if i.val = 0 then formOf j.val y.1 else formOf j.val y.2
  split <;> rfl

/-- A seed on arbitrary finite coordinates. All singleton directions are
present as part of the stronger two-coordinate coverage. -/
def Prepared (K : Type*) [Field K] (p m r n : ℕ) : Prop :=
  ∃ (X : Type) (_ : Fintype X) (_ : Nonempty X) (S : Finset (X → K))
    (g : (Fin m → X → K) → UnitAddCircle),
    AllPairs S ∧ (∀ x, p • g x = 0) ∧ Seed (readings m S) g r n

theorem prepared_dummy : Prepared K p m r r := by
  refine ⟨Unit, inferInstance, inferInstance, {fun _ => 1}, 0, ?_, by simp, seed_zero _⟩
  intro _ _ x _ _
  exact ⟨_,mem_singleton_self _,x (),funext fun i => by simp⟩

variable [hp : Fact p.Prime] [CharP K p]

include hp in
theorem phase_character : ∃ ψ : K →+ UnitAddCircle, ψ 1 ≠ 0 := by
  obtain ⟨ψ,hψ⟩ := separating_character (p := p) (1 : K) one_ne_zero
  exact ⟨ψ,by rw [hψ,ne_eq,ZMod.toAddCircle_eq_zero]; exact one_ne_zero⟩

omit hp in
theorem p_torsion (ψ : K →+ UnitAddCircle) (x : K) : p • ψ x = 0 := by
  rw [← map_nsmul, nsmul_eq_mul, CharP.cast_eq_zero K p, zero_mul, map_zero]

open PhasePrices.Spectrum

variable [Fintype K] [NeZero a]

theorem prepared_scalar [NeZero m] (ha : Fintype.card K = p^a)
    (hd : 2 ≤ d) (hl : d < n) (hr : d ≤ r)
    (hm : n ≡ d [MOD p-1]) (hu : n ≤ upper p a d) : Prepared K p m r n := by
  obtain ⟨S,f,_,hc,ht,hf⟩ := scalar_projective ha hd hl hm hu
  have : NeZero n := ⟨by omega⟩
  exact ⟨Fin a × Fin n,inferInstance,inferInstance,S,_,hc,
    fun _ => ht _,seed_of_gap (gap_first hf) hr⟩

theorem prepared_color (hm : 2 ≤ m) (ha : Fintype.card K = p^a)
    (hd : 2 ≤ d) (hl : d < n) (hr : d ≤ r)
    (he : n ≡ d [MOD p-1]) (hu : n ≤ d + p^a - 1) : Prepared K p m r n := by
  let S : Finset (Fin n → K) := univ
  obtain ⟨ψ,hψ⟩ := phase_character (p := p) (K := K)
  have hn : ψ ≠ 0 := fun h => hψ (by rw [h]; rfl)
  obtain ⟨w,hw⟩ := color_attain ha hd hl he hu (fun j : S => j.val)
    (fun v => ⟨⟨v,mem_univ _⟩,1,(one_smul K _).symm⟩) ψ hn
  have hg : Gap (fun j : S => twoReadout j.val) (ψ ∘ colorValue p w) d n := hw
  have : NeZero n := ⟨by omega⟩
  refine ⟨Fin n,inferInstance,inferInstance,S,_,?_,fun _ => p_torsion ψ _,seed_of_gap
    (gap_both hm hg) hr⟩
  exact fun _ _ x _ _ => ⟨x,mem_univ _,1,(one_smul K _).symm⟩

end PhasePrices.Attain
