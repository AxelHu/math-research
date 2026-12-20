import ConditionalPowers.OriginalReturnQuotient

/-! Uniform deterministic recovery at every step of the chain rule in
the marginal construction. The past and the test subspace do not enter
the constant. All samples, including repetitions, are allowed. -/

noncomputable section
open Set Real
namespace ConditionalPowers.OriginalReturnClass
open OriginalSourceFamilies OriginalReturnWeights OriginalCanonicalCodes

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Base F}
variable {A : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]

def address (w : A → Block S) := code (blockLinear w) (blockShift w)

theorem address_step (w : A → Block S) (z : ℕ → A) :
    address w z = applyWord S (w (z 0)).letters (address w (tail z)) := by
  letI : ∀ i, CompleteSpace (S.T i) := fun _ => FiniteDimensional.complete ℝ _
  obtain ⟨q,hq,hq',h⟩ := uniform w
  exact (system _ (blockShift w) hq hq' h).2 z

theorem unwind (w : A → Block S) (ok : range w ⊆ neutral S (componentLabel S))
    {B : ℝ} (hu : ∀ a, (w a).time ≤ B)
    {V : Submodule ℝ (Space S)} (inv : Preserved S V)
    (k : ℕ) {z z' : ℕ → A} (past : ∀ j < k, z j = z' j)
    {r : ℝ} (hr : 0 ≤ r) (obs : Tube V (address w z) (address w z') r) :
    Tube V (address w (fun j => z (j+k))) (address w (fun j => z' (j+k)))
      (exp (k*B) * r) := by
  induction k generalizing z z' r with
  | zero => simpa using obs
  | succ k ih =>
    rw [address_step w z,address_step w z',past 0 (Nat.succ_pos k)] at obs
    have next := tube_back S _ (ok (mem_range_self _)) inv obs
    have hp : ∀ j < k, tail z j = tail z' j := fun j hj => past _ (Nat.succ_lt_succ hj)
    have hn := ih hp (mul_nonneg (exp_pos _).le hr) next
    apply hn.mono
    rw [←mul_assoc,←exp_add,Nat.cast_succ,add_mul,one_mul]
    exact mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (add_le_add_right (hu _) _)) hr

theorem remaining {t C D : ℝ} (ht : 0 < t) (hc : 0 ≤ C) (hd : 0 ≤ D)
    {k L : ℕ} (hk : k < L) :
    exp (k*(t+C)) * (D * exp (-(L*(t+C)))) ≤ D * exp (-t) := by
  rw [mul_left_comm,←exp_add]
  apply mul_le_mul_of_nonneg_left _ hd
  apply exp_le_exp.mpr
  have h : (k : ℝ) + 1 ≤ L := by exact_mod_cast hk
  linarith [mul_le_mul_of_nonneg_right h (add_nonneg ht.le hc)]

theorem recover {n m : ℕ} {C t : ℝ} {aux : Fin (n+1) → Block S}
    {x : Fin m → Space S} {w : Fin (n+m+1) → Block S}
    (h : Dictionary S C t aux x w) (ht : 0 < t) (hc : 0 ≤ C)
    {V : Submodule ℝ (Space S)} (inv : Preserved S V)
    {k L : ℕ} (hk : k < L) {z z' : ℕ → Fin (n+m+1)}
    (past : ∀ j < k, z j = z' j) {b b' : Fin m}
    (tag : z k = tags n m (.inr b)) (tag' : z' k = tags n m (.inr b'))
    {D : ℝ} (hd : 0 ≤ D)
    (obs : Tube V (address w z) (address w z') (D * exp (-(L*(t+C))))) :
    Tube V (x b) (x b') ((2*C+D) * exp (-t)) := by
  have next := (unwind w h.enough.1 h.time inv k past (mul_nonneg hd (exp_pos _).le) obs).mono
    (remaining ht hc hd hk)
  rw [address_step w (fun j => z (j+k)),address_step w (fun j => z' (j+k))] at next
  simp only [Nat.zero_add,tag,tag'] at next
  have mem (a : ℕ → Fin (n+m+1)) : address w (tail a) ∈ carrier S :=
    block_inside w (mem_range_self _)
  exact (next.perturb (h.image b _ (mem _)) (h.image b' _ (mem _))).mono (by linarith)

end ConditionalPowers.OriginalReturnClass
