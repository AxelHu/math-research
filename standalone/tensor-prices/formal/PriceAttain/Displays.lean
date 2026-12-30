module

public import PriceAttain.Spectrum

/-! Transport both obstructions along a split change of registers. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Attain

open PhasePrices.Polar PhasePrices.Witt.Path Finset
open scoped Classical

variable {K : Type*} [Field K] {X : Type*} [Fintype X] {m d n r p a : ℕ}

variable {Y : Type*} [Fintype Y]

def Displays (S : Finset (X → K)) (p m r n : ℕ) : Prop :=
  ∃ f : (Fin m → X → K) → UnitAddCircle,
    (∀ x, p • f x = 0) ∧ Exact (readings m S) f r n

variable {S : Finset (X → K)} {T : Finset (Y → K)}

theorem Displays.pull {b : ℕ} (hf : Displays S p m r n)
    (U : (Fin b → Y → K) →+ (Fin m → X → K)) (V : (Fin m → X → K) →+ (Fin b → Y → K))
    (hu : Reads (readings b T) U (readings m S)) (hv : Reads (readings m S) V (readings b T))
    (h : ∀ x, U (V x) = x) : Displays T p b r n := by
  obtain ⟨f,ht,hg,hn⟩ := hf
  refine ⟨f ∘ U, fun _ => ht _, gap_pull U V hu hv h hg, ?_⟩
  intro hl
  have he : (f ∘ U) ∘ V = f := by funext x; simp [h]
  exact hn (he ▸ Joint.pull hv hl)

def reindex {b m : ℕ} (u : Fin m → Fin b) {A : Type*} [AddCommGroup A] :
    (Fin b → A) →+ (Fin m → A) :=
  AddMonoidHom.mk' (fun x => x ∘ u) (fun _ _ => rfl)

theorem reindex_reads {b : ℕ} (u : Fin m → Fin b) :
    Reads (readings b S) (reindex u) (readings m S) :=
  fun j => ⟨j,reindex u,fun _ => rfl⟩

/-- Extra alphabet coordinates can be ignored. Restricting back to the
old alphabet also prevents any new local phase from lowering the degree. -/
theorem Displays.increase [NeZero m] {b : ℕ} (hf : Displays S p m r n)
    (hm : m ≤ b) : Displays S p b r n := by
  let u := Fin.castLE hm
  let v := Function.invFun u
  have hu : Function.Injective u := fun i j he => Fin.ext (congrArg (@Fin.val b) he)
  apply hf.pull (reindex u) (reindex v) (reindex_reads _) (reindex_reads _)
  intro x
  funext j
  exact congrArg x (Function.leftInverse_invFun hu j)

end PhasePrices.Attain
