module

public import OrderedTranslation.Projected
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Homogeneous projection without a monomial basis

The rotation sum of a monomial has an explicit multiplier. Multiplying
the exponent of a positive variable by the missing powers does not
change this sum. This argument also applies when the multiplier
vanishes, and avoids dividing by an unknown character sum.
-/

namespace OrderedPhases.Translation

variable {X : Type*} [AddGroup X] {p : ℕ} [Fact p.Prime]

def scalarWeight (r d : ℕ) (s : (ZMod p)ˣ) : ℕ :=
  (↑s⁻¹ : ZMod p).val^(r+1) * (s : ZMod p).val^d

noncomputable def scalarSum (p r d : ℕ) [Fact p.Prime] :=
  ((units p).map (scalarWeight r d)).sum

private theorem scalar_mul (r d : ℕ) (s t : (ZMod p)ˣ) :
    (scalarWeight r d (t*s) : ZMod p) * (s : ZMod p)^(r+1) =
      (scalarWeight r d t : ZMod p) * (s : ZMod p)^d := by
  simp only [scalarWeight,Nat.cast_mul,Nat.cast_pow,ZMod.natCast_zmod_val,
    mul_inv_rev,Units.val_mul,mul_pow]
  have h : (↑s⁻¹ : ZMod p)^(r+1) * (s : ZMod p)^(r+1) = 1 := by
    rw [← mul_pow,Units.inv_mul,one_pow]
  calc
    _ = ((↑s⁻¹ : ZMod p)^(r+1) * (s : ZMod p)^(r+1)) *
        ((↑t⁻¹ : ZMod p)^(r+1) * (t : ZMod p)^d * (s : ZMod p)^d) := by ring
    _ = _ := by rw [h,one_mul]

theorem scalar_balance (r d : ℕ) (s : (ZMod p)ˣ) :
    (scalarSum p r d : ZMod p) * (s : ZMod p)^(r+1) =
      (scalarSum p r d : ZMod p) * (s : ZMod p)^d := by
  have h (ts : List (ZMod p)ˣ) :
      (((ts.map fun t => t*s).map (scalarWeight r d)).sum : ZMod p) *
        (s : ZMod p)^(r+1) =
      ((ts.map (scalarWeight r d)).sum : ZMod p) * (s : ZMod p)^d := by
    induction ts with
    | nil => simp
    | cons t ts ih =>
      simp only [List.map_cons,List.sum_cons,Nat.cast_add,add_mul,ih,scalar_mul]
  have he := h (units p)
  rw [((units_perm s).map (scalarWeight r d)).sum_eq] at he
  exact he

theorem pad_scalar {r d : ℕ} (h : d ≤ r) (z : ZMod p) :
    (scalarSum p r (d+1) : ZMod p) * z^(r-d) * z =
      (scalarSum p r (d+1) : ZMod p) * z := by
  by_cases hz : z = 0
  · simp [hz]
  apply mul_right_cancel₀ (pow_ne_zero d hz)
  rw [mul_assoc,← pow_succ',mul_assoc,← pow_add,show r-d+(d+1) = r+1 by omega,
    mul_assoc,← pow_succ']
  exact scalar_balance r (d+1) (Units.mk0 z hz)

variable {r : ℕ} {g : Ambient (ZMod p)}

theorem average_monomial (hg : g ∈ lowerCentralSeries _ r)
    (hn : g ∈ ⁅N (ZMod p),N (ZMod p)⁆) (xs : List X) (ℓ : Dual X p) :
    trunc _ (r+1) (average (fun k => g ^ monomial xs k) ℓ) =
      trunc _ (r+1) (g ^ (scalarSum p r xs.length * monomial xs ℓ)) := by
  let M : Functions X p := fun k => g ^ monomial xs k
  have he (t : (ZMod p)ˣ) : trunc _ (r+1) (rotate t M ℓ) =
      trunc _ (r+1) (g ^ (scalarWeight r xs.length t * monomial xs ℓ)) := by
    change trunc _ (r+1) (dilation (↑t⁻¹) (g ^ monomial xs (scale (↑t) ℓ))) = _
    rw [map_pow,map_pow,dilation_layer hg hn t⁻¹,← map_pow,← pow_mul]
    apply exponent_congr hg
    simp only [scalarWeight,Nat.cast_mul,Nat.cast_pow,ZMod.natCast_zmod_val,scale_monomial]
    rw [mul_assoc]
  change trunc _ (r+1) (average M ℓ) = _
  unfold average scalarSum
  generalize units p = ts
  induction ts with
  | nil => simp
  | cons t ts ih =>
    rw [List.map_cons,List.prod_cons,Pi.mul_apply,map_mul,he,ih,
      List.map_cons,List.sum_cons,add_mul,pow_add,map_mul]

theorem projected_monomial (hg : g ∈ lowerCentralSeries _ r)
    (hn : g ∈ ⁅N (ZMod p),N (ZMod p)⁆) {xs : List X} (hp : xs ≠ [])
    (hl : xs.length ≤ r+1) :
    (fun ℓ => g ^ monomial xs ℓ) ∈ Projected X p r := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    let a := scalarSum p r (xs.length+1)
    let ys := List.replicate (r-xs.length) x ++ (x::xs)
    have hd : xs.length ≤ r := by simpa using hl
    obtain ⟨C,hC,hc⟩ := realize (Subgroup.pow_mem _ hg a) (Subgroup.pow_mem _ hn a)
      (xs := ys) (by simp [ys]; omega)
    refine ⟨fun _ => Subgroup.pow_mem _ hg _,C,hC,fun ℓ => ?_⟩
    rw [average_monomial hg hn,hc,← pow_mul]
    apply exponent_congr hg
    simp only [monomial,ys,a,List.map_append,List.map_replicate,List.prod_append,
      List.prod_replicate,List.map_cons,List.prod_cons,List.length_cons,Nat.cast_mul,
      Nat.cast_pow,ZMod.natCast_zmod_val]
    rw [← mul_assoc,← mul_assoc,← mul_assoc,pad_scalar hd]

end OrderedPhases.Translation
