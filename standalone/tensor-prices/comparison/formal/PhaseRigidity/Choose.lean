module

public import PhaseRigidity.Thin

@[expose] public section

/-!
# Choosing a component matrix

For a component of rank at least two, use circuit addition. For a
one-dimensional component with a cross term, use the mixed difference
against a neighboring component. Only an isolated one-dimensional
component may retain nonlinear freedom.
-/

noncomputable section

namespace PhaseRigidity

open Matrix

variable {p : ℕ} [Fact p.Prime]
variable {V I : Type*} {J X : V → Type*}
variable [∀ v, AddCommGroup (X v)] [∀ v, Module (ZMod p) (X v)]
variable (L : ∀ v, J v → X v →ₗ[ZMod p] ZMod p)


open PhaseDetection

/-- The columns have been partitioned into their connected components.
Single columns and distinct labels for parallel readouts are allowed. -/
structure Configuration : Prop where
  sep : Separates L
  connected : ∀ v, Connected (L v)
  nonzero : ∀ v j, L v j ≠ 0
  labels : ∀ v, Nonempty (J v)

variable {A : Type*} [AddCommGroup A] {ι : ZMod p →+ A}
variable {q r : Phase ι (∀ v, X v)}
variable [DecidableEq V] [Fintype I] [DecidableEq I] [Fintype V]
variable [∀ v, Fintype (X v)] [∀ v, Fintype (J v)]
variable {L} {T : (I → ∀ v, X v) → I → ∀ v, X v}
  {e : Sigma J → (I → ZMod p) → I → ZMod p}

omit [DecidableEq V] [Fintype V] [∀ v, Fintype (X v)] in
theorem Configuration.wiring (hc : Configuration L) {v : V} (h : ¬ Thin L v) :
    Glue.Wiring (L v) := by
  apply (hc.connected v).wiring_of_separation
  intro j
  by_contra hn
  apply h
  refine ⟨j,fun x y he => hc.sep v ?_⟩
  funext k
  by_contra hk
  apply hn
  exact ⟨k,x-y,by rw [map_sub,he,sub_self],by rw [map_sub]; exact sub_ne_zero.mpr hk⟩

theorem Compatible.alphabet_add (h : Compatible L q r T e) (hi : Function.Injective ι)
    (hc : Configuration L) {v : V} (hv : ¬ Isolated L r v) :
    ∀ j : J v, ∀ x y, e ⟨v,j⟩ (x+y) = e ⟨v,j⟩ x + e ⟨v,j⟩ y := by
  by_cases ht : Thin L v
  · have hk : Coupled r v := Classical.byContradiction fun hn => hv ⟨ht,hn⟩
    exact (h.restrict v).add_of_map (h.thin_add hi hc.sep ht hk) (hc.nonzero v)
  exact fun j => (h.restrict v).add_of_circuit ((hc.wiring ht).1 j)

theorem Compatible.choose_matrices (h : Compatible L q r T e) (hi : Function.Injective ι)
    (hc : Configuration L) :
    ∃ U : V → Matrix I I (ZMod p), (∀ v, IsUnit (U v)) ∧
      ∀ v, ¬ Isolated L r v → ∀ x, T (piece X v x) = act X U (piece X v x) := by
  classical
  have hm (v : V) : ∃ M : Matrix I I (ZMod p), IsUnit M ∧
      (¬ Isolated L r v → ∀ j : J v, e ⟨v,j⟩ = M.mulVec) := by
    by_cases hv : Isolated L r v
    · exact ⟨1,isUnit_one,fun hn => (hn hv).elim⟩
    let : Nonempty (J v) := hc.labels v
    obtain ⟨M,hu,he⟩ := (h.restrict v).matrix (hc.connected v) (h.alphabet_add hi hc hv)
    exact ⟨M,hu,fun _ => he⟩
  choose U hu he using hm
  refine ⟨U,hu,fun v hv x => ?_⟩
  apply columns_injective L hc.sep
  funext ⟨w,j⟩
  dsimp only
  rw [h.law,columns_act]
  by_cases hw : w = v
  · subst w
    rw [he v hv j]
  rw [columns_piece_ne L hw,h.origin,Matrix.mulVec_zero]

end PhaseRigidity
