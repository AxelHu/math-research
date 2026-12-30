module

public import OrderedSquarefree.Reduction
public import OrderedTransfer.Limits

@[expose] public section

/-!
# Ordered lifting, exact tests and scalar powers

Only the actual image orders matter. The groups need not commute.
A common alphabet can be obtained by tagging a symbol by its column,
or by any encoding preserving equality within columns.
-/

namespace OrderedPhases.Squarefree

section Algebra

variable {I G : Type*} [Group G] [Fintype G] [Fintype I] [Nonempty I]

theorem lift_word {K : I → Type*} [∀ i, Group (K i)] [DecidableEq G]
    [∀ i, DecidableEq (K i)] (L : ∀ i, G →* K i) (h : SmallImages L)
    (z : G → ℤ) (hz : ∀ i y, (∑ x, if L i x = y then z x else 0) = 0) :
    ∃ w : Word G, (∀ i, readWord (fun x => FreeGroup.of (L i x)) w = 1) ∧ count w = z := by
  have hb : Balanced (fun i => L i) Finset.univ z :=
    balanced_of_fibers (fun i _ => hz i)
  have ht : (∑ x, z x) = 0 := by
    obtain ⟨i⟩ := ‹Nonempty I›
    simpa [eval_int] using hb i (Finset.mem_univ _) (fun _ => 1)
  obtain ⟨w, hw, hc⟩ := complete L h _ z ht hb
  exact ⟨w, fun i => hw i (Finset.mem_univ _), hc.count_eq⟩

theorem lifts {K : Type*} [Group K] [DecidableEq G] [DecidableEq K] (L : I → G →* K)
    (h : ∀ i, _root_.Squarefree (Nat.card (L i).range)) : Lifts (fun i => L i) :=
  (complete L h).lifts

theorem lattice_eq {K : Type*} [Group K] [DecidableEq G] [DecidableEq K] (L : I → G →* K)
    (h : ∀ i, _root_.Squarefree (Nat.card (L i).range)) :
    (attainable (fun i => L i)).toIntSubmodule = relations (fun i => L i) :=
  le_antisymm (attainable_le _) (lifts L h)

theorem lifts_of_order {K : Type*} [Group K] [DecidableEq G] [DecidableEq K] (L : I → G →* K)
    (h : _root_.Squarefree (Nat.card K)) : Lifts (fun i => L i) :=
  lifts L (fun i => h.squarefree_of_dvd (L i).range.card_subgroup_dvd_card)

variable {K : I → Type*} [∀ i, Group (K i)] (L : ∀ i, G →* K i)

def tagged (i : I) (x : G) : Σ i, K i := ⟨i, L i x⟩

theorem relabel [DecidableEq G] {D : Type*} [DecidableEq D] (h : SmallImages L)
    (R : I → G → D) (he : ∀ i x y, R i x = R i y ↔ L i x = L i y) : Lifts R :=
  ((complete L h).pullback id Function.surjective_id he).lifts

theorem tagged_lifts [DecidableEq G] [DecidableEq (Σ i, K i)] (h : SmallImages L) :
    Lifts (tagged L) := by
  apply relabel L h
  intro i x y
  exact ⟨fun he => eq_of_heq (Sigma.mk.inj he).2, fun he => congrArg (Sigma.mk i) he⟩

theorem exact_tests [DecidableEq G] {D : Type*} [Fintype D] [DecidableEq D]
    (h : SmallImages L) (R : I → G → D) (he : ∀ i x y, R i x = R i y ↔ L i x = L i y)
    (d : ℕ) : (∀ q : G → Circle, Tests R q d ↔ Factors R q) ↔ depth R ≤ d :=
  shortest_criterion R (relabel L h R he) d

end Algebra

section Powers

variable {I G D : Type} [Group G] [Fintype G] [Fintype I] [Nonempty I]

theorem powers {K : I → Type} [∀ i, Group (K i)] (L : ∀ i, G →* K i) (h : SmallImages L)
    (R : I → G → D) (he : ∀ i x y, R i x = R i y ↔ L i x = L i y) :
    Power.Transfer.Scales R ∧ ∀ τ : ℝ, 0 < τ → Power.Uniform R τ := by
  classical
  have hl := relabel L h R he
  exact ⟨Power.Transfer.scales_of_lifts R hl, fun _ => Power.Fibers.uniform_any hl⟩

theorem tagged_powers {K : I → Type} [∀ i, Group (K i)] (L : ∀ i, G →* K i)
    (h : SmallImages L) :
    Power.Transfer.Scales (tagged L) ∧ ∀ τ : ℝ, 0 < τ → Power.Uniform (tagged L) τ := by
  classical
  have hl := tagged_lifts L h
  exact ⟨Power.Transfer.scales_of_lifts _ hl, fun _ => Power.Fibers.uniform_any hl⟩

theorem uniform {K : Type} [Group K] (L : I → G →* K)
    (h : ∀ i, _root_.Squarefree (Nat.card (L i).range))
    {τ : ℝ} (ht : 0 < τ) : Power.Uniform (fun i => L i) τ :=
  (powers L h _ (fun _ _ _ => Iff.rfl)).2 τ ht

end Powers

end OrderedPhases.Squarefree
