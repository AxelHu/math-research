module
public import CommutingLifts.CumulantsVariables

/-!
# A comparison detected on the first fiber
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MatroidTests

open Finset Module Cumulants
open scoped Classical

/-- We number the slots by chain length. Slot one has cohomological degree zero. -/
structure Comparison {R : Type*} [CommRing R] {V W : ℕ → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)]
    (C : Cochains R V) (D : Cochains R W) where
  f : ∀ i, V i →ₗ[R] W i
  chain : ∀ i v, f (i+1) (C.d i v) = D.d i (f i v)

namespace Comparison

variable {R : Type*} [CommRing R] {V W : ℕ → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
  [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)]
  {C : Cochains R V} {D : Cochains R W} (A : Comparison C D)
  {s : ℕ} (F : C.Regular s) (G : D.Regular s)

def Detects (k i : ℕ) : Prop :=
  ∀ v : V (i+1), C.d (i+1) v ∈ F.J k (i+2) →
    ∀ y, A.f (i+1) v - D.d i y ∈ G.J k (i+1) →
      ∃ b, v - C.d i b ∈ F.J k (i+1)

/-- Detect boundaries one degree later, going back across a hyperplane.
Only the target needs exactness in the preceding degree. -/
theorem drop {k i : ℕ} (hk : k < s) (hx : F.x k = G.x k)
    (pres : ∀ j v, v ∈ F.J k j → A.f j v ∈ G.J k j)
    (prior : G.ExactAt k i) (detect : A.Detects F G (k+1) i)
    (v : V (i+2)) (y : W (i+1))
    (hy : A.f (i+2) v - D.d (i+1) y ∈ G.J k (i+2))
    (u : V (i+1)) (hu : F.x k • v - C.d (i+1) u ∈ F.J k (i+2)) :
    ∃ b, v - C.d (i+1) b ∈ F.J k (i+2) := by
  have cycle : D.d (i+1) (A.f (i+1) u - G.x k • y) ∈ G.J k (i+2) := by
    have h₁ := pres _ _ hu
    rw [map_sub, map_smul, A.chain, hx] at h₁
    have h₂ := (G.J k _).smul_mem (G.x k) hy
    rw [smul_sub] at h₂
    rw [map_sub, map_smul, ← sub_add_sub_cancel _ (G.x k • A.f (i+2) v)]
    exact (G.J k _).add_mem (by rw [← neg_sub]; exact (G.J k _).neg_mem h₁) h₂
  obtain ⟨w, hw⟩ := prior _ cycle
  have hu' : C.d (i+1) u ∈ F.J (k+1) (i+2) :=
    (F.step k hk _ _).mpr ⟨v, by rw [← neg_sub]; exact (F.J k _).neg_mem hu⟩
  obtain ⟨a, ha⟩ := detect u hu' w ((G.step k hk _ _).mpr
    ⟨y, by rw [sub_right_comm]; exact hw⟩)
  obtain ⟨b, hb⟩ := (F.step k hk _ _).mp ha
  have hd := F.stable k (i+1) _ hb
  rw [map_sub, map_sub, C.dd, sub_zero, map_smul] at hd
  refine ⟨b, F.cancel k hk _ _ ?_⟩
  rw [smul_sub, ← sub_add_sub_cancel _ (C.d (i+1) u)]
  exact (F.J k _).add_mem hu hd

theorem diagonal (hx : ∀ k, k < s → F.x k = G.x k)
    (pres : ∀ k j v, v ∈ F.J k j → A.f j v ∈ G.J k j)
    (kill : ∀ k, k < s → ∃ n : ℕ, C.Killed (F.x k ^ n))
    (kill' : ∀ k, k < s → ∃ n : ℕ, D.Killed (G.x k ^ n))
    (bottom : ∀ v, A.f 1 v ∈ G.J s 1 → v ∈ F.J s 1)
    (i k : ℕ) (h : i + k = s) : A.Detects F G k i := by
  induction i generalizing k with
  | zero =>
    have he : k = s := by omega
    subst k
    intro v _ y hy
    rw [D.zero, LinearMap.zero_apply, sub_zero] at hy
    exact ⟨0, by rw [map_zero, sub_zero]; exact bottom v hy⟩
  | succ i ih =>
    have hk : k < s := by omega
    have next := ih (k+1) (by omega)
    have prior := G.exact_mod kill' i k (by omega)
    intro v hv y hy
    obtain ⟨n, hn⟩ := F.some_power (kill k hk) k hk.le
    have hz := hn _ v hv
    clear hn hv
    induction n with
    | zero => rwa [pow_zero, one_smul] at hz
    | succ n recurse =>
      obtain ⟨u, hu⟩ := hz
      rw [pow_succ', mul_smul] at hu
      have hpow : A.f (i+2) (F.x k ^ n • v) -
          D.d (i+1) (F.x k ^ n • y) ∈ G.J k (i+2) := by
        rw [map_smul, map_smul, ← smul_sub]
        exact (G.J k _).smul_mem _ hy
      exact recurse (A.drop F G hk (hx k hk) (pres k) prior next _ _ hpow _ hu)

/-- A chain map injective on slot one after killing every parameter
induces an injection in cohomological degree equal to the parameter count. -/
theorem reflects (hx : ∀ k, k < s → F.x k = G.x k)
    (pres : ∀ k j v, v ∈ F.J k j → A.f j v ∈ G.J k j)
    (kill : ∀ k, k < s → ∃ n : ℕ, C.Killed (F.x k ^ n))
    (kill' : ∀ k, k < s → ∃ n : ℕ, D.Killed (G.x k ^ n))
    (bottom : ∀ v, A.f 1 v ∈ G.J s 1 → v ∈ F.J s 1)
    (v : V (s+1)) (hv : C.d (s+1) v = 0) (y : W s) (hy : A.f (s+1) v = D.d s y) :
    ∃ u, v = C.d s u := by
  obtain ⟨u, hu⟩ := A.diagonal F G hx pres kill kill' bottom s 0 rfl v
    (by rw [hv]; exact (F.J 0 _).zero_mem) y
    (by rw [hy, sub_self]; exact (G.J 0 _).zero_mem)
  rw [F.start, Submodule.mem_bot, sub_eq_zero] at hu
  exact ⟨u, hu⟩

end Comparison

end MatroidTests

end
end CommutingLifts
