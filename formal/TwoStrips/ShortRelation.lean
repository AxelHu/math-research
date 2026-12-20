import TwoStrips.Minimal
import Mathlib.RingTheory.UniqueFactorizationDomain.Finite
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Finding a short relation by finite counting

We minimize over the finite set of divisors of a single short relation.
Every subsequent use of minimality involves only a divisor.
-/

open Polynomial Real
open scoped Polynomial

namespace TwoStrips
noncomputable section

variable {r a b : ℕ} {U : ℤ} {p : ℤ[X]}

theorem least_divisor (hp : p ≠ 0) (hb : (b : ℤ) ∣ p.eval U) (a : ℕ) :
    ∃ f : ℤ[X], LeastRelation a b U f ∧ weight a f ≤ weight a p := by
  classical
  letI : Fintype ℤ[X]ˣ :=
    Fintype.ofSurjective (Units.map (C : ℤ →+* ℤ[X]).toMonoidHom) (by
      intro u
      obtain ⟨z, hz, he⟩ := Polynomial.isUnit_iff.mp u.isUnit
      exact ⟨hz.unit, Units.ext he⟩)
  letI := UniqueFactorizationMonoid.fintypeSubtypeDvd p hp
  let S := {g : {f : ℤ[X] // f ∣ p} // (b : ℤ) ∣ g.val.eval U}
  let i : S := ⟨⟨p,dvd_refl p⟩,hb⟩
  letI : Nonempty S := ⟨i⟩
  obtain ⟨g, hg⟩ := Finite.exists_min (fun h : S => weight a h.val.val)
  refine ⟨g.val.val, ⟨ne_zero_of_dvd_ne_zero hp g.val.property, g.property, ?_⟩, hg i⟩
  intro f hf hd
  exact hg ⟨⟨f,hf.trans g.val.property⟩,hd⟩

def digitsPoly {N : ℕ} (v : Fin r → Fin N) : ℤ[X] :=
  nullPoly fun i => (v i).val

theorem digits_coeff {N : ℕ} (v : Fin r → Fin N) (i : Fin r) :
    (digitsPoly v).coeff i.val = ((v i).val : ℤ) := nullPoly_coeff _ _

theorem digits_degree {N : ℕ} (hr : 0 < r) (v : Fin r → Fin N) :
    (digitsPoly v).natDegree < r := by
  have hle : (digitsPoly v).natDegree ≤ r-1 := by
    unfold digitsPoly nullPoly
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  omega

theorem integer_collision {M : ℕ} (hr : 0 < r) (hb : 0 < b)
    (hcard : b < (M+1)^r) (U : ℤ) :
    ∃ p : ℤ[X], p ≠ 0 ∧ (b : ℤ) ∣ p.eval U ∧ p.natDegree < r ∧
      ∀ i < r, |(p.coeff i : ℝ)| ≤ M := by
  letI : NeZero b := ⟨hb.ne'⟩
  let F := fun v : Fin r → Fin (M+1) => ((digitsPoly v).eval U : ℤ)
  obtain ⟨v,u,hne,heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun v : Fin r → Fin (M+1) => (F v : ZMod b)) (by
      simpa only [ZMod.card, Fintype.card_fun, Fintype.card_fin] using hcard)
  refine ⟨digitsPoly v - digitsPoly u, ?_, ?_, ?_, ?_⟩
  · intro hz
    apply hne
    funext i
    apply Fin.ext
    have h := congrArg (fun p : ℤ[X] => p.coeff i.val) (sub_eq_zero.mp hz)
    dsimp only at h
    rw [digits_coeff, digits_coeff] at h
    exact_mod_cast h
  · rw [eval_sub, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub]
    exact sub_eq_zero.mpr heq
  · exact (natDegree_sub_le _ _).trans_lt (max_lt (digits_degree hr v) (digits_degree hr u))
  · intro i hi
    let j : Fin r := ⟨i,hi⟩
    change |((digitsPoly v - digitsPoly u).coeff j.val : ℝ)| ≤ M
    rw [coeff_sub, digits_coeff, digits_coeff, Int.cast_sub]
    have h₁ : ((v j).val : ℤ) ≤ M := by exact_mod_cast (show (v j).val ≤ M by omega)
    have h₂ : ((u j).val : ℤ) ≤ M := by exact_mod_cast (show (u j).val ≤ M by omega)
    exact_mod_cast (show |((v j).val : ℤ) - (u j).val| ≤ M from abs_le.mpr (by omega))

theorem bounded_coeff_mahler {M : ℕ} (hdeg : p.natDegree < r)
    (hc : ∀ i < r, |(p.coeff i : ℝ)| ≤ M) :
    (complexPoly p).mahlerMeasure ≤ (r : ℝ)*M := by
  have hr : (complexPoly p).natDegree < r := by rwa [complex_degree]
  have h := (complexPoly p).mahlerMeasure_le_sum_norm_coeff
  rw [Polynomial.sum_over_range' _ (fun _ => norm_zero) r hr] at h
  apply h.trans
  calc
    _ ≤ ∑ _i ∈ Finset.range r, (M : ℝ) := by
      refine Finset.sum_le_sum fun i hi => ?_
      simpa [complexPoly, Complex.norm_intCast] using hc i (Finset.mem_range.mp hi)
    _ = _ := by simp

end
end TwoStrips
