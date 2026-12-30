module

public import PhaseRigidity.Choose
public import PhaseRigidity.Compare

@[expose] public section

/-!
# Replacing an arbitrary relabeling by the chosen linear matrices

For an isolated one-dimensional component every internal function is
local. All other slices are controlled by the centered change on that
component. This removes the exceptional nonlinear freedom.
-/

noncomputable section

namespace PhaseRigidity

theorem factors_single {K Y D A : Type*} [Fintype K] [Nonempty Y] [AddCommGroup A]
    (R : K → Y → D) (j : K) (hj : Function.Injective (R j)) (f : Y → A) : Factors R f := by
  classical
  refine ⟨fun k t => if k = j then f (Function.invFun (R j) t) else 0,fun y => ?_⟩
  simp [Function.leftInverse_invFun hj y]



variable {p : ℕ} [Fact p.Prime]
variable {V I : Type*} {J X : V → Type*}
variable [∀ v, AddCommGroup (X v)] [∀ v, Module (ZMod p) (X v)]
variable (L : ∀ v, J v → X v →ₗ[ZMod p] ZMod p)


variable {A : Type*} [AddCommGroup A] {ι : ZMod p →+ A}
variable (q r : Phase ι (∀ v, X v))
variable [DecidableEq V] [Fintype I] [DecidableEq I]
variable (U : V → Matrix I I (ZMod p))

omit [DecidableEq V] [DecidableEq I] in
theorem polar_residual (x y : I → ∀ v, X v) :
    polar (residual q r U).value x y =
      polar (q.copies I).value x y - polar (r.copies I).value (act X U x) (act X U y) := by
  rw [Phase.eval,Phase.eval,Phase.eval,← map_sub]
  rfl

omit [DecidableEq I] in
theorem act_piece (v : V) (x : I → X v) :
    ∃ y, act X U (piece X v x) = piece X v y := by
  refine ⟨fun i => ∑ j, U v i j • x j,?_⟩
  funext i w
  by_cases he : w = v
  · subst w
    simp [piece,act]
  simp [piece,act,Pi.single_eq_of_ne he]

omit [DecidableEq I] in
theorem uncoupled_form (hi : Function.Injective ι) {v w : V} (hne : v ≠ w)
    (h : ¬ Coupled r v ∨ ¬ Coupled r w) (x : I → X v) (y : I → X w) :
    (r.copies I).form (piece X v x) (piece X w y) = 0 := by
  rw [Phase.copies_form]
  apply Finset.sum_eq_zero
  intro i _
  change block r v w (x i) (y i) = 0
  by_contra hn
  rcases h with h | h
  · exact h ⟨w,hne,x i,y i,hn⟩
  exact h ⟨v,hne.symm,y i,x i,by rwa [block_symm r hi]⟩

variable [Fintype V] [∀ v, Fintype (J v)]
variable {L q r U} {T : (I → ∀ v, X v) → I → ∀ v, X v}
  {e : Sigma J → (I → ZMod p) → I → ZMod p}

omit [DecidableEq I] in
theorem Compatible.chosen_cross (h : Compatible L q r T e) (hi : Function.Injective ι)
    (hs : Separates L)
    (he : ∀ v, ¬ Isolated L r v → ∀ x, T (piece X v x) = act X U (piece X v x))
    {v w : V} (hne : v ≠ w) (x : I → X v) (y : I → X w) :
    polar (residual q r U).value (piece X v x) (piece X w y) = 0 := by
  rw [polar_residual,Phase.eval,Phase.eval,h.cross hi hs hne,sub_eq_zero]
  apply congrArg ι
  by_cases hk : ¬ Coupled r v ∨ ¬ Coupled r w
  · obtain ⟨a,ha⟩ := act_piece U v x
    obtain ⟨b,hb⟩ := act_piece U w y
    rw [h.image hs,h.image hs,ha,hb,uncoupled_form r hi hne hk,uncoupled_form r hi hne hk]
  push Not at hk
  rw [he v (fun hv => hv.2 hk.1),he w (fun hw => hw.2 hk.2)]

theorem Compatible.chosen_internal (h : Compatible L q r T e)
    (he : ∀ v, ¬ Isolated L r v → ∀ x, T (piece X v x) = act X U (piece X v x))
    (v : V) (i j : I) :
    Factors (pairs (readout (L v))) (fun t =>
      polar (residual q r U).value (slot X v i t.1) (slot X v j t.2)) := by
  by_cases ht : Thin L v
  · obtain ⟨k,hk⟩ := ht
    apply factors_single _ k
    exact fun _ _ he => Prod.ext (hk (congrArg Prod.fst he)) (hk (congrArg Prod.snd he))
  have hp := he v (fun hv => ht hv.1)
  have hs (a : I) (x : X v) : T (slot X v a x) = act X U (slot X v a x) := by
    rw [slot_piece,hp]
  obtain ⟨a,ha⟩ := h.patch
  refine ⟨fun k t => mixed (a ⟨v,k⟩) (Pi.single i t.1) (Pi.single j t.2),fun t => ?_⟩
  have hadd : T (slot X v i t.1 + slot X v j t.2) =
      T (slot X v i t.1) + T (slot X v j t.2) := by
    rw [hs,hs,← map_add,slot_piece,slot_piece,← piece_add,hp]
  dsimp only
  rw [polar_residual,← hs,← hs,ha _ _ hadd,Fintype.sum_sigma,Finset.sum_eq_single v]
  · simp only [columns_slot,pairs,readout]
  · intro w _ hw
    simp only [columns_slot_ne L hw,mixed_zero_left,Finset.sum_const_zero]
  · simp

theorem Compatible.compares [IsDivisibleBy A ℕ] [∀ v, Fintype (X v)]
    (h : Compatible L q r T e) (hi : Function.Injective ι) (hc : Configuration L) :
    Compares L q r I := by
  obtain ⟨U,hu,he⟩ := h.choose_matrices hi hc
  refine ⟨U,hu,Slices.factors ?_ hi hc.sep⟩
  refine ⟨h.chosen_internal he,fun v w hne i j x y => ?_⟩
  rw [slot_piece,slot_piece]
  exact h.chosen_cross hi hc.sep he hne _ _

end PhaseRigidity
