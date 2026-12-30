module

public import PriceProfile.Corners
public import PriceProfile.Transfer

/-!
# Inversion on a cyclic configuration

The upper endpoint for coordinate i is the original lower endpoint
at its successor, plus a period on the chosen wrap indices. The corner
calculation works with every wrapping convention. Mixed choices cause
a collision and vanish. The two remaining corners agree by cyclic
invariance and have equal signs exactly in even dimension.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Profile

open Finset Function

variable {ι : Type*} [DecidableEq ι]

def shift (τ : ℝ) (A : Finset ι) (x : Point ι) : Point ι :=
  fun i => if i ∈ A then x i + τ else x i

/-- Fix all upper endpoints before beginning the integrations. -/
def upper (next : ι → ι) (τ : ℝ) (wrap : Finset ι) (x : Point ι) : Point ι :=
  shift τ wrap (x ∘ next)

def PeriodicIn (τ : ℝ) (F : FieldOn ι) : Prop :=
  ∀ x i, F (update x i (x i + τ)) = F x

/-- Only the values on collisions are needed for the inversion. -/
def Vanishes (F : FieldOn ι) : Prop :=
  ∀ y i j, i ≠ j → y i = y j → F y = 0

variable {τ : ℝ} {F G : FieldOn ι} {next : ι → ι}

theorem PeriodicIn.shift_eq (hp : PeriodicIn τ F) (A : Finset ι) (x : Point ι) :
    F (shift τ A x) = F x := by
  induction A using Finset.induction_on with
  | empty =>
    have he : shift τ ∅ x = x := by
      funext i
      simp [shift]
    rw [he]
  | @insert i A hi ih =>
    have he : shift τ (insert i A) x =
        update (shift τ A x) i (shift τ A x i + τ) := by
      funext j
      by_cases h : j = i
      · subst j
        simp [shift,hi]
      simp [shift,h]
    rw [he,hp _ _,ih]

/-- This identity also explains why updates must be simultaneous. -/
theorem PeriodicIn.select_eq (hp : PeriodicIn τ F) (wrap : Finset ι)
    (x : Point ι) (A : Finset ι) :
    F (select x (upper next τ wrap x) A) = F (x ∘ transfer next A) := by
  have he : select x (upper next τ wrap x) A =
      shift τ (A ∩ wrap) (x ∘ transfer next A) := by
    funext i
    by_cases hi : i ∈ A <;> simp [select,upper,shift,transfer,hi]
  rw [he,hp.shift_eq]

variable [Fintype ι] [Nonempty ι]

theorem Cycle.corner_sum (hc : Cycle next) (hp : PeriodicIn τ F) (hz : Vanishes F)
    (x : Point ι) (hr : F (x ∘ next) = F x) (wrap : Finset ι) :
    alternating univ (fun A => F (select x (upper next τ wrap x) A)) =
      F x + (-1 : ℝ)^(Fintype.card ι) * F x := by
  simp only [hp.select_eq]
  rw [alternating_ends]
  · rw [transfer_empty,transfer_full,comp_id,hr]
  intro A h₀ h₁
  obtain ⟨i,hi,hn⟩ := hc.exit h₀ h₁
  have hne : i ≠ next i := fun h => hn (h ▸ hi)
  exact hz _ i (next i) hne (congrArg x (transfer_collision hi hn))

/-- This signed version also gives zero in odd dimension. -/
theorem Mixed.cyclic {L : List ι} (h : Mixed L F G) (hn : L.Nodup) (ha : L.toFinset = univ)
    (hc : Cycle next) (hp : PeriodicIn τ F) (hz : Vanishes F)
    (x : Point ι) (hr : F (x ∘ next) = F x) (wrap : Finset ι) (base : Point ι) :
    rectangle x (upper next τ wrap x) L G base =
      (1 + (-1 : ℝ)^(Fintype.card ι)) * F x := by
  rw [h.corners _ _ hn ha,hc.corner_sum hp hz x hr]
  rcases neg_one_pow_eq_or ℝ (Fintype.card ι) with he | he <;> rw [he] <;> ring

/-- The iterated integral is twice the prescribed value in even dimension.
The base point is arbitrary since all coordinates have been integrated. -/
theorem Mixed.invert {L : List ι} (h : Mixed L F G) (hn : L.Nodup) (ha : L.toFinset = univ)
    (hc : Cycle next) (hm : Even (Fintype.card ι)) (hp : PeriodicIn τ F) (hz : Vanishes F)
    (x : Point ι) (hr : F (x ∘ next) = F x) (wrap : Finset ι) (base : Point ι) :
    rectangle x (upper next τ wrap x) L G base = 2 * F x := by
  rw [h.cyclic hn ha hc hp hz x hr,hm.neg_one_pow,one_add_one_eq_two]

end PhasePrices.Profile
