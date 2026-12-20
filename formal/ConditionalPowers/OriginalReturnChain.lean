import ConditionalPowers.OriginalReturnMarked
import ConditionalPowers.ProjectionGrid
import ConditionalPowers.OriginalReturnRecovery

/-! A chain rule at arbitrary depth. Condition on the first actual
letter, use the resolution of the quotient after inverting that letter,
and charge only the fixed ambiguity in the sample observation. -/

noncomputable section
open Set Real MeasureTheory
namespace ConditionalPowers.OriginalReturnInformation
open OriginalSourceFamilies OriginalReturnClass OriginalReturnWeights EntropyObservations

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Base F}
  {n m : ℕ} {C t D : ℝ} {aux : Fin (n+1) → Block S}
  {x : Fin m → Space S} {w : Fin (n+m+1) → Block S}
  {V : Submodule ℝ (Space S)} {I J : Type} [DecidableEq J]

def Resolves (w : Fin (n+m+1) → Block S) (V : Submodule ℝ (Space S))
    (B D : ℝ) (L : ℕ) (g : (ℕ → Fin (n+m+1)) → I) : Prop :=
  ∀ z z', g z = g z' →
    Tube V (address w z) (address w z') (D * exp (-(L*B)))

def Ambiguity {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : Submodule ℝ E) (x : Fin m → E) (C t D : ℝ)
    (f : Fin m → J) (M : ℕ) : Prop :=
  ∀ b, ∃ W : Finset J, W.card ≤ M ∧
    ∀ a, Tube V (x a) (x b) ((2*C+D)*exp (-t)) → f a ∈ W

theorem windows (h : Dictionary S C t aux x w) (ht : 0 < t) (hc : 0 ≤ C)
    (hd : 0 ≤ D) (inv : Preserved S V) {f : Fin m → J} {M : ℕ}
    (amb : Ambiguity V x C t D f M)
    {L : ℕ} (g : (ℕ → Fin (n+m+1)) → I) (obs : Resolves w V (t+C) D (L+1) g) :
    ∃ W : I → Finset (Unit ⊕ J), (∀ i, (W i).card ≤ M+1) ∧
      ∀ z, mark n f (head z) ∈ W (g z) := by
  have local_window (i : I) : ∃ U : Finset (Unit ⊕ J), U.card ≤ M+1 ∧
      ∀ z, g z = i → mark n f (head z) ∈ U := by
    by_cases hit : ∃ z b, g z = i ∧ head z = tags n m (.inr b)
    · obtain ⟨z,b,hz,hb⟩ := hit
      obtain ⟨W,hw,hw'⟩ := amb b
      refine ⟨insert (.inl ()) (W.image Sum.inr),?_,?_⟩
      · exact (Finset.card_insert_le _ _).trans
          (Nat.add_le_add_right (Finset.card_image_le.trans hw) _)
      intro y hy
      obtain ⟨a|a,ha⟩ := (tags n m).surjective (head y)
      · rw [←ha,mark_left]
        exact Finset.mem_insert_self _ _
      rw [←ha,mark_right]
      apply Finset.mem_insert_of_mem
      apply Finset.mem_image_of_mem
      apply hw'
      exact recover h ht hc inv (Nat.succ_pos L) (fun j hj => (Nat.not_lt_zero j hj).elim)
        ha.symm hb hd (obs y z (hy.trans hz.symm))
    · refine ⟨{.inl ()},by simp,?_⟩
      intro z hz
      obtain ⟨a|a,ha⟩ := (tags n m).surjective (head z)
      · rw [←ha,mark_left]; exact Finset.mem_singleton_self _
      exact (hit ⟨z,a,hz,ha.symm⟩).elim
  choose W size ok using local_window
  exact ⟨W,size,fun z => ok _ z rfl⟩

theorem resolves_cons (h : Dictionary S C t aux x w)
    (hd : 0 ≤ D) (inv : Preserved S V) {L : ℕ}
    (g : (ℕ → Fin (n+m+1)) → I) (obs : Resolves w V (t+C) D (L+1) g)
    (a : Fin (n+m+1)) : Resolves w V (t+C) D L (g ∘ cons a) := by
  intro z z' hz
  have e := obs (cons a z) (cons a z') hz
  rw [address_step w (cons a z),address_step w (cons a z')] at e
  have hb := tube_back S (w a) (h.enough.1 (mem_range_self a)) inv e
  apply hb.mono
  rw [mul_left_comm,←exp_add,Nat.cast_succ]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith [h.time a])) hd

variable [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
  [Fintype J]

theorem chain (h : Dictionary S C t aux x w) (ht : 0 < t) (hc : 0 ≤ C)
    (hd : 0 ≤ D) (inv : Preserved S V) {f : Fin m → J} {M : ℕ}
    (amb : Ambiguity V x C t D f M)
    (q : Measure (Fin (n+m+1))) [IsProbabilityMeasure q]
    (L : ℕ) (g : (ℕ → Fin (n+m+1)) → I) (mg : Measurable g)
    (obs : Resolves w V (t+C) D L g) :
    L * (entropy q (mark n f) - log (M+1)) ≤ entropy (stream q) g := by
  induction L generalizing g with
  | zero => simpa using ProjectionGrid.nonneg (stream q) g
  | succ L ih =>
    obtain ⟨W,size,ok⟩ := windows h ht hc hd inv amb g obs
    letI : MeasurableSpace (Unit ⊕ J) := ⊤
    letI : MeasurableSingletonClass (Unit ⊕ J) := ⟨fun _ => trivial⟩
    have step := gain q g mg (mark n f) W (B := M+1) (by positivity)
      (fun i => by exact_mod_cast size i) ok
      (fun a => ih _ (mg.comp (measurable_cons a)) (resolves_cons h hd inv g obs a))
    rw [Nat.cast_succ]
    linarith

end ConditionalPowers.OriginalReturnInformation
