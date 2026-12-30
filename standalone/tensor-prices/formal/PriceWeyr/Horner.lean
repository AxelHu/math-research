module

public import PriceWeyr.Binary

/-!
# The polynomial evaluated by a chain of paired rows

Every binary polynomial of degree at most n and value one at one can
be encoded in n steps. This covers every positive power of an allowed
irreducible. A single wire in each step chooses one of two values.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Weyr.Probe

open Polynomial

abbrev Bit := ZMod 2

theorem bit_cases (x : Bit) : x = 0 ∨ x = 1 := by
  have h : x.val = 0 ∨ x.val = 1 := by have := x.val_lt; omega
  rcases h with h|h
  · exact Or.inl (by simpa [h] using (ZMod.natCast_zmod_val x).symm)
  · exact Or.inr (by simpa [h] using (ZMod.natCast_zmod_val x).symm)

def chain (c : ℕ → Bit) : ℕ → Bit[X]
  | 0 => 1
  | n+1 => X * chain c n + C (c n) * (1-X)

private theorem congr_chain {c c' : ℕ → Bit} {n : ℕ}
    (h : ∀ k < n, c k = c' k) : chain c n = chain c' n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [chain, chain, ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h k (Nat.lt_succ_self k)]

/-- Remove the last wire by stripping the constant term of the polynomial. -/
theorem encode {n : ℕ} (P : Bit[X]) (hd : P.natDegree ≤ n) (h : P.eval 1 = 1) :
    ∃ c, chain c n = P := by
  induction n generalizing P with
  | zero =>
    have he := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hd)
    have hc : P.coeff 0 = 1 := by
      have hx := congrArg (eval (1 : Bit)) he
      rwa [eval_C, h, eq_comm] at hx
    exact ⟨0, by rw [chain, he, hc, map_one]⟩
  | succ n ih =>
    let a := P.coeff 0
    let Q := P.divX + C a
    have he : X * Q + C a * (1-X) = P := by
      unfold Q a
      exact (show _ = X * P.divX + C (P.coeff 0) by ring).trans (X_mul_divX_add P)
    have hQ : Q.eval 1 = 1 := by
      rw [← he] at h
      simpa using h
    have hn : Q ≠ 0 := by
      intro hz
      simp [hz] at hQ
    have hdQ : Q.natDegree ≤ n := by
      have hle : (C a * (1-X)).natDegree ≤ 1 :=
        (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans
          (by rw [natDegree_one, natDegree_X]; decide))
      have hx := (natDegree_sub_le P (C a * (1-X))).trans
        (max_le hd (hle.trans (Nat.succ_pos n)))
      rw [← he, add_sub_cancel_right, natDegree_X_mul hn] at hx
      omega
    obtain ⟨c,hc⟩ := ih Q hdQ hQ
    let c' (k : ℕ) := if k = n then a else c k
    have hc' : chain c' n = chain c n :=
      congr_chain fun k hk => ite_eq_right hk.ne
    refine ⟨c', ?_⟩
    rw [chain, hc', hc, show c' n = a by simp [c'], he]

theorem label_eval (q : Binary.Label) (j : ℕ) : (q.val ^ j).eval 1 = 1 := by
  have h : q.val.eval 1 = 1 := by
    rcases bit_cases (q.val.eval 1) with hz|ho
    · have hd := (irreducible_X_sub_C (1 : Bit)).dvd_symm q.property.2.1
        (dvd_iff_isRoot.mpr hz)
      have hn := natDegree_le_of_dvd hd (X_sub_C_ne_zero _)
      rw [natDegree_X_sub_C] at hn
      exact False.elim ((show 1 < q.val.natDegree from q.property.2.2).not_ge hn)
    · exact ho
  rw [eval_pow, h, one_pow]

variable {V : Type*} [AddCommGroup V] [Module Bit V]

def state (A : Module.End Bit V) (c : ℕ → Bit) (u : V) (k : ℕ) : V :=
  aeval A (chain c k) u

@[simp] theorem state_zero (A : Module.End Bit V) (c : ℕ → Bit) (u : V) :
    state A c u 0 = u := by simp [state, chain]

theorem state_step (A : Module.End Bit V) (c : ℕ → Bit) (u : V) (k : ℕ) :
    state A c u (k+1) = c k • u + A (state A c u k - c k • u) := by
  simp only [state,chain,map_add,map_mul,map_sub,map_one,aeval_X,aeval_C,
    Algebra.algebraMap_eq_smul_one, LinearMap.add_apply, mul_apply_eq_comp,
    LinearMap.smul_apply,LinearMap.sub_apply, one_apply_eq_self,map_smul]
  abel

end PhasePrices.Weyr.Probe
