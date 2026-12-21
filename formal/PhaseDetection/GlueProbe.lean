import PhaseDetection.Refinement

/-!
# A normalized, reusable test block

A probe carries an actual pair of permutations. Its scalar parameter is
the difference of two input entries in one column. An anchored unit
witness and a single response identity for *all* quadratic forms make
it possible to join probes without changing the measurement being made.
-/

namespace PhaseDetection.Glue

open Refinement

variable {F V I J : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- Signed difference between two entries of one readout column. -/
def signal (L : J → V →ₗ[F] F) (j : J) (lo hi : I) (X : I → V) : F :=
  L j (X hi) - L j (X lo)

/-- Actual permutations with a common, normalized readout parameter.
There may be any number of free parameters that do not affect the defect. -/
structure Probe (L : J → V →ₗ[F] F) (I : Type*) [Fintype I]
    (a : QuadraticForm F V → F) where
  first : J → Equiv.Perm I
  second : J → Equiv.Perm I
  col : J
  lo : I
  hi : I
  X : I → V
  Y : I → V
  valid : Match L first second X Y
  zero : X lo = 0
  one : L col (X hi) = 1
  response : ∀ (Q : QuadraticForm F V) (U W : I → V), Match L first second U W →
    defect Q U W = a Q * signal L col lo hi U ^ 2

/-- Availability with an explicit upper bound on the number of copies. -/
def Available (L : J → V →ₗ[F] F) (n : ℕ) (a : QuadraticForm F V → F) : Prop :=
  ∃ k ≤ n, Nonempty (Probe L (Fin k) a)

variable [Fintype I] {L : J → V →ₗ[F] F} {a : QuadraticForm F V → F}

/-- The coefficient is precisely the signed evaluation on the unit pair. -/
theorem Probe.eval (P : Probe L I a) (Q : QuadraticForm F V) :
    defect Q P.X P.Y = a Q := by
  rw [P.response Q _ _ P.valid]
  simp [signal, P.zero, P.one]

/-- Reindexing is only a change of row names. -/
def Probe.reindex {H : Type*} [Fintype H] (P : Probe L I a) (e : H ≃ I) :
    Probe L H a where
  first j := (e.trans (P.first j)).trans e.symm
  second j := (e.trans (P.second j)).trans e.symm
  col := P.col
  lo := e.symm P.lo
  hi := e.symm P.hi
  X := P.X ∘ e
  Y := P.Y ∘ e
  valid := by
    intro j i
    simpa only [Function.comp_apply, Equiv.trans_apply, Equiv.apply_symm_apply] using
      P.valid j (e i)
  zero := by simpa using P.zero
  one := by simpa using P.one
  response := by
    intro Q U W hm
    have h : Match L P.first P.second (U ∘ e.symm) (W ∘ e.symm) := by
      intro j i
      simpa only [Function.comp_apply, Equiv.trans_apply, Equiv.apply_symm_apply] using
        hm j (e.symm i)
    have hd := P.response Q _ _ h
    unfold defect at hd ⊢
    simp only [Function.comp_apply, signal] at hd ⊢
    rw [e.symm.sum_comp (fun i => Q (U i)), e.symm.sum_comp (fun i => Q (W i))] at hd
    exact hd

theorem Probe.available (P : Probe L I a) {n : ℕ} (hn : Fintype.card I ≤ n) :
    Available L n a :=
  ⟨Fintype.card I, hn, ⟨P.reindex (Fintype.equivFin I).symm⟩⟩

/-- The row difference restricted to the actual solution space. -/
def Probe.parameter (P : Probe L I a) :
    matchingSpace L P.first P.second →ₗ[F] F :=
  (entry L (P.col,P.hi) - entry L (P.col,P.lo)).comp
    (matchingSpace L P.first P.second).subtype

theorem Probe.parameter_apply (P : Probe L I a) (z : matchingSpace L P.first P.second) :
    P.parameter z = signal L P.col P.lo P.hi z.val.1 := rfl

theorem Probe.parameter_surjective (P : Probe L I a) : Function.Surjective P.parameter := by
  intro t
  refine ⟨⟨(t • P.X, t • P.Y), P.valid.scale_rows t⟩, ?_⟩
  rw [Probe.parameter_apply]
  simp [signal, P.one, P.zero]

/-- Every quadratic form uses the same actual linear parameter. -/
theorem Probe.defect_eq (P : Probe L I a) (Q : QuadraticForm F V)
    (z : matchingSpace L P.first P.second) :
    defect Q z.val.1 z.val.2 = a Q * (P.parameter z)^2 :=
  P.response Q _ _ z.property

/-- An exact normalized probe from any detectable test. Its functional
is nonzero on the chosen form. The identity for arbitrary T follows
from translation invariance, not from a hidden-phase assumption on T. -/
theorem probe_of_detection [Fintype J] (L : J → V →ₗ[F] F) (Q : QuadraticForm F V)
    (π τ : J → Equiv.Perm I)
    (hinj : ∀ x y, (∀ j, L j x = L j y) → x = y)
    (hsep : ∀ u v, (∀ j, L j u * L j v = 0) → Q (u + v) = Q u + Q v)
    (hdet : ∃ X Y, Match L π τ X Y ∧ defect Q X Y ≠ 0) :
    ∃ (a : QuadraticForm F V → F) (P : Probe L I a),
      P.first = π ∧ a Q ≠ 0 ∧
      ∀ U W, Match L P.first P.second U W → Match L π τ U W := by
  have ni : Nonempty I := by
    by_contra hi
    letI : IsEmpty I := not_nonempty_iff.mp hi
    obtain ⟨X, Y, _, hq⟩ := hdet
    exact hq (by simp [defect])
  obtain ⟨lo⟩ := ni
  obtain ⟨ρ, X, Y, hm, hlo, hq, old, all⟩ :=
    rank_one_classification L Q π τ lo hinj hsep hdet
  have some : ∃ j i, L j (X i) ≠ 0 := by
    by_contra! he
    have h0 := entry_separates hinj hm (fun b => he b.1 b.2)
    have hx : X = 0 := congrArg Prod.fst h0
    have hy : Y = 0 := congrArg Prod.snd h0
    exact hq (by rw [hx, hy, defect, sub_self])
  obtain ⟨j, hi, hj⟩ := some
  let c := L j (X hi)
  let a := fun T : QuadraticForm F V => defect T X Y / c^2
  have resp : ∀ (T : QuadraticForm F V) (U W : I → V), Match L π ρ U W →
      defect T U W = a T * signal L j lo hi U ^ 2 := by
    intro T U W hv
    obtain ⟨w, t, rfl, rfl⟩ := (all U W).mp hv
    rw [(hm.scale_rows t).defect_translate hinj, defect_scale]
    have hs : signal L j lo hi (translate w (t • X)) = t * c := by
      simp [signal, translate, hlo, c]
    rw [hs, mul_pow, mul_comm (t^2), ← mul_assoc]
    exact (congrArg (· * t^2) (div_mul_cancel₀ (defect T X Y) (pow_ne_zero 2 hj))).symm
  let P : Probe L I a :=
    { first := π, second := ρ, col := j, lo := lo, hi := hi
      X := c⁻¹ • X, Y := c⁻¹ • Y, valid := hm.scale_rows _
      zero := by simp [hlo]
      one := by rw [Pi.smul_apply, map_smul, smul_eq_mul, inv_mul_cancel₀ hj]
      response := resp }
  exact ⟨a, P, rfl, div_ne_zero hq (pow_ne_zero 2 hj), old⟩

end PhaseDetection.Glue
