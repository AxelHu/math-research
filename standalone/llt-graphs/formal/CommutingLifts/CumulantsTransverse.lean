module
public import CommutingLifts.CumulantsVariables

/-!
# Saturation at the top by a transverse parameter
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Cochains.Regular
variable {R : Type*} [CommRing R] {V : ℕ → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
    {C : Cochains R V} {s : ℕ} (F : Regular C s)

/-- A scalar remains regular on each term after all initial segments. -/
def Transverse (a : R) : Prop :=
  ∀ k, k ≤ s → ∀ i v, a • v ∈ F.J k i → v ∈ F.J k i

def plus (a : R) (k i : ℕ) : Submodule R (V i) where
  carrier := {v | ∃ u, v - a • u ∈ F.J k i}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨u,hu⟩ ⟨v,hv⟩
    exact ⟨u+v,by rw [smul_add,add_sub_add_comm]; exact (F.J _ _).add_mem hu hv⟩
  smul_mem' := by
    rintro r x ⟨u,hu⟩
    exact ⟨r • u,by rw [smul_comm a r,← smul_sub]; exact (F.J _ _).smul_mem r hu⟩

variable {a : R}

theorem next_cancel (ha : F.Transverse a) (k : ℕ) (hk : k < s)
    (i : ℕ) (v : V i) (hv : F.x k • v ∈ F.plus a k i) : v ∈ F.plus a k i := by
  obtain ⟨u,hu⟩ := hv
  have h : u ∈ F.J (k+1) i := by
    apply ha _ hk _ u
    exact (F.step k hk i _).mpr ⟨v,by rw [← neg_sub]; exact (F.J _ _).neg_mem hu⟩
  obtain ⟨w,hw⟩ := (F.step k hk i _).mp h
  refine ⟨w,F.cancel k hk _ _ ?_⟩
  have H := (F.J k i).add_mem hu ((F.J k i).smul_mem a hw)
  rwa [smul_sub,smul_comm a (F.x k), sub_add_sub_cancel,← smul_sub] at H

/-- Move a transverse parameter to the front of the regular sequence. -/
def prepend (ha : F.Transverse a) : C.Regular (s+1) where
  x k := Nat.casesOn k a F.x
  J k := Nat.casesOn k (F.J 0) (F.plus a)
  start := F.start
  stable k := by
    cases k with
    | zero => exact F.stable 0
    | succ k =>
      rintro i v ⟨u,hu⟩
      exact ⟨C.d i u,by simpa only [map_sub,map_smul] using F.stable k i _ hu⟩
  step k hk i v := by
    cases k with
    | zero => rfl
    | succ k =>
      change (∃ u, v - a • u ∈ F.J (k+1) i) ↔
        ∃ w u, v - F.x k • w - a • u ∈ F.J k i
      simp_rw [F.step k (by omega) i,sub_right_comm v (a • _) (F.x k • _)]
      exact exists_comm
  cancel k hk := by
    cases k with
    | zero => exact ha 0 (Nat.zero_le _)
    | succ k => exact F.next_cancel ha k (by omega)

theorem exact_tail
    (kill : ∀ k, 0 < k → k < s → ∃ n : ℕ, C.Killed (F.x k ^ n))
    (i k : ℕ) (hk₀ : 0 < k) (h : i + k < s) : F.ExactAt k i := by
  induction i using Nat.strong_induction_on generalizing k with
  | ind i ih =>
    have hk : k < s := by omega
    have prev : ∀ j, i = j+1 → F.ExactAt (k+1) j := by
      intro j hj
      exact ih j (by omega) (k+1) (by omega) (by omega)
    intro v hv
    obtain ⟨n, hn⟩ := F.some_power (kill k hk₀ hk) k hk.le
    have hz := hn _ v hv
    clear hn hv
    induction n with
    | zero =>
      rwa [pow_zero, one_smul] at hz
    | succ n recurse =>
      obtain ⟨u, hu⟩ := hz
      rw [pow_succ', mul_smul] at hu
      exact recurse (F.inject hk prev _ u hu)


theorem saturated (ha : F.Transverse a)
    (kill : ∀ k, k < s → ∃ n : ℕ, C.Killed (F.x k ^ n))
    (v : V (s+1)) (u : V s) (h : a • v = C.d s u) :
    ∃ w, v = C.d s w := by
  let G := F.prepend ha
  have ht : ∀ k, 0 < k → k < s+1 → ∃ n : ℕ, C.Killed (G.x k ^ n) := by
    rintro (_|k) hk hs
    · omega
    · exact kill k (by omega)
  have prev : ∀ j, s = j+1 → G.ExactAt 1 j :=
    fun j h' => G.exact_tail ht j 1 (by omega) (by omega)
  obtain ⟨w,hw⟩ := G.inject (Nat.succ_pos s) prev v u
    (by change a • v - C.d s u ∈ _; rw [h, sub_self]; exact (G.J _ _).zero_mem)
  exact ⟨w,by rwa [G.start,Submodule.mem_bot,sub_eq_zero] at hw⟩

end Cochains.Regular

end Cumulants

end
end CommutingLifts
