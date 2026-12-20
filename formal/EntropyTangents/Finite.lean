import EntropyTangents.Suffix

/-!
Feed the law of a finite word into the rectangular second moment.
The suffix records all later innovations. D is an upper bound on
each row's sum of conditional entropy deficits.
-/

noncomputable section

namespace EntropyTangents

open Finset
open scoped InnerProductSpace

variable {Ω S : Type*} [Fintype Ω] [Fintype S] [DecidableEq S]
variable {q J : ℕ} {w : Ω → ℝ}

def Later (a : ℕ → Suffix q w S) (J : ℕ) : Prop :=
  ∀ j ∈ range J, ∀ k ∈ range J, j < k →
    ∃ v : S → ℂ, ∀ x, (a k).value x - (a k).avg ((a k).tail x) = v ((a j).tail x)

theorem Later.orthogonal {a : ℕ → Suffix q w S} (ha : Later a J) (hw : ∀ x, 0 ≤ w x)
    {j k : ℕ} (hj : j ∈ range J) (hk : k ∈ range J) (hne : j ≠ k) :
    ⟪(a j).z - (a j).m, (a k).z - (a k).m⟫_ℂ = 0 := by
  have aux {r s : ℕ} (hr : r ∈ range J) (hs : s ∈ range J) (hlt : r < s) :
      ⟪(a s).z - (a s).m, (a r).z - (a r).m⟫_ℂ = 0 := by
    obtain ⟨v, hv⟩ := ha r hr s hs hlt
    have he : (a s).z - (a s).m = weighted w (v ∘ (a r).tail) := by
      rw [Suffix.z, Suffix.m, weighted_sub]
      exact congrArg (weighted w) (funext hv)
    rw [he]
    exact (a r).conditional_zero hw v
  rcases lt_or_gt_of_ne hne with h | h
  · exact inner_eq_zero_symm.mp (aux hj hk h)
  · exact aux hk hj h

/-- A finite law needs no lower bound on its nonzero weights. -/
theorem Window.finite_word {p ℓ h d : ℕ} {ζ : ℂ} (u : Window p q ℓ h d)
    (hr : IsPrimitiveRoot ζ (p ^ depth q d)) (hζ : ‖ζ‖ = 1)
    (a : ℕ → ℕ → Suffix q w S) (hw : ∀ x, 0 ≤ w x) (hn : ∑ x, w x = 1)
    (hl : ∀ i ∈ range d, Later (a i) J) {D : ℝ}
    (hd : ∀ i ∈ range d, ∑ j ∈ range J, (a i j).cost ≤ D) :
    (∑ x : Ω, w x * ∑ r ∈ range (p ^ depth q d),
      ‖spectrum p q h d J ζ (fun i j => (a i j).value x) r‖^2) ≤
    (p ^ depth q d : ℕ) * ((d:ℝ) *
      (2*(J:ℝ) + 8*((J / d + 1 : ℕ) : ℝ)*D)) := by
  have hq : 0 < q := lt_of_lt_of_le (by decide : 0 < 2) u.qmin
  have hcost (i : ℕ) (hi : i ∈ range d) :
      ∑ j ∈ range J, ‖(a i j).m‖^2 ≤ 4 * D := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hd i hi) (by norm_num : (0:ℝ) ≤ 4))
    rw [mul_sum]
    exact sum_le_sum fun j _ => (a i j).drift_cost hq hw
  refine Eq.trans_le ?_ (u.block_bound hr hζ (fun i j => (a i j).z)
    (fun i j => (a i j).m)
    (fun i hi _ hj _ hk hne => (hl i hi).orthogonal hw hj hk hne)
    (fun i _ j _ => (a i j).variance hw hn) hcost)
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun r _ => ?_
  have he : spectrum p q h d J ζ (fun i j => (a i j).z.ofLp x) r =
      (Real.sqrt (w x):ℂ) * spectrum p q h d J ζ (fun i j => (a i j).value x) r := by
    simp only [spectrum, Suffix.z, weighted, WithLp.ofLp_toLp, mul_sum, mul_assoc]
  rw [he, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (hw x)]

end EntropyTangents
