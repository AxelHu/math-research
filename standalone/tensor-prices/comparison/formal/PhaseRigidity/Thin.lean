module

public import PhaseRigidity.Compatible

@[expose] public section

/-!
# Rank-one components and cross terms

A nonzero polar block incident to a one-dimensional component forces its
centered input bijection to be additive. Only surjectivity, not linearity,
is needed from the other component. Isolated one-dimensional components
will be handled separately.
-/

noncomputable section

namespace PhaseRigidity

open Matrix

variable {p : ℕ} [Fact p.Prime]
variable {V I : Type*} {J X : V → Type*}
variable [∀ v, AddCommGroup (X v)] [∀ v, Module (ZMod p) (X v)]
variable (L : ∀ v, J v → X v →ₗ[ZMod p] ZMod p)


variable {A : Type*} [AddCommGroup A] {ι : ZMod p →+ A}
variable (q r : Phase ι (∀ v, X v))
variable [DecidableEq V]

def Coupled (v : V) : Prop :=
  ∃ w, v ≠ w ∧ ∃ (x : X v) (y : X w), block r v w x y ≠ 0

def Thin (v : V) : Prop := ∃ j, Function.Injective (L v j)

def Isolated (v : V) : Prop := Thin L v ∧ ¬ Coupled r v

theorem block_symm (hi : Function.Injective ι) (v w : V) (x : X v) (y : X w) :
    block r v w x y = block r w v y x := r.law.symm hi _ _

theorem block_linear (v w : V) (y : X w) :
    ∃ g : X v →ₗ[ZMod p] ZMod p, ∀ x, g x = block r v w x y :=
  ⟨(r.form.flip (Pi.single w y)).comp (LinearMap.single (ZMod p) X v),fun _ => rfl⟩

omit [DecidableEq V] in
theorem Thin.injective {L : ∀ v, J v → X v →ₗ[ZMod p] ZMod p} {v : V}
    (h : Thin L v) (g : X v →ₗ[ZMod p] ZMod p) {a : X v} (ha : g a ≠ 0) :
    Function.Injective g := by
  obtain ⟨j,hj⟩ := h
  have hx (x : X v) : g x * L v j a = L v j x * g a := by
    have he : L v j a • x = L v j x • a := hj (by simp [mul_comm])
    have hh := congrArg g he
    rwa [map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm (L v j a)] at hh
  intro x y he
  apply hj
  apply mul_right_cancel₀ ha
  rw [← hx,← hx,he]

variable [Fintype I] [DecidableEq I]

theorem piece_slot_form (v w : V) (x : I → X v) (i : I) (y : X w) :
    (r.copies I).form (piece X v x) (slot X w i y) = block r v w (x i) y := by
  rw [Phase.copies_form,Finset.sum_eq_single i]
  · simp [slot,piece,block]
  · intro j _ hj
    simp [slot,Pi.single_eq_of_ne hj]
  · simp

variable [Fintype V] [∀ v, Fintype (X v)] [∀ v, Fintype (J v)]
variable {L q r} {T : (I → ∀ v, X v) → I → ∀ v, X v}
  {e : Sigma J → (I → ZMod p) → I → ZMod p}

theorem Compatible.paired_add (h : Compatible L q r T e) (hi : Function.Injective ι)
    (hs : Separates L) {v w : V} (hne : v ≠ w) (x z : I → X v) (i : I) (b : X w) :
    block r v w (part X T v (x+z) i) b =
      block r v w (part X T v x i) b + block r v w (part X T v z i) b := by
  obtain ⟨y,hy⟩ := h.part_surjective hs w (Pi.single i b)
  have he (u : I → X v) : (q.copies I).form (piece X v u) (piece X w y) =
      block r v w (part X T v u i) b := by
    rw [h.cross hi hs hne,h.image hs,h.image hs,hy,← slot_piece,piece_slot_form]
  rw [← he,← he,← he,piece_add,map_add,LinearMap.add_apply]

theorem Compatible.thin_add (h : Compatible L q r T e) (hi : Function.Injective ι)
    (hs : Separates L) {v : V} (ht : Thin L v) (hc : Coupled r v) (x z : I → X v) :
    part X T v (x+z) = part X T v x + part X T v z := by
  obtain ⟨w,hne,a,b,hab⟩ := hc
  obtain ⟨g,hg⟩ := block_linear r v w b
  funext i
  apply ht.injective g (a := a) (by rwa [hg])
  rw [Pi.add_apply,map_add,hg,hg,hg]
  exact h.paired_add hi hs hne x z i b

end PhaseRigidity
