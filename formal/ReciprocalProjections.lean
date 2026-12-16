import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
The common rigidity step in both characteristics. The two spanning
arguments of the paper supply the product identities on a set of
generators; no finite-field assumption is needed from that point on.
-/

namespace ReciprocalProjections

variable {K L : Type*} [Field K] [Field L]

/-- A scalar on one additive spanning family works on the entire field. -/
theorem lift_tests (T : K →+ L) {Z : Set K}
    (span : AddSubgroup.closure Z = ⊤) (x : K) (c : L)
    (test : ∀ z ∈ Z, T (x*z) = c*T z) :
    ∀ t : K, T (x*t) = c*T t := by
  intro t
  have ht : t ∈ AddSubgroup.closure Z := by simp [span]
  induction ht using AddSubgroup.closure_induction with
  | mem _ h => exact test _ h
  | zero => simp
  | add a b _ _ ha hb => rw [mul_add,map_add,ha,hb,map_add,mul_add]
  | neg a _ ha => rw [mul_neg,map_neg,ha,map_neg,mul_neg]

/-- The set of scalars making T semi-linear is a subfield. This
argument includes inversion of a nonzero element even when injectivity
of T is not yet known. -/
theorem all_scalars (T : K →+ L) (nz : ∃ z : K, T z ≠ 0)
    {S : Set K} (gen : Subfield.closure S = ⊤)
    (test : ∀ x ∈ S, ∃ c : L, ∀ t : K, T (x*t) = c*T t) :
    ∀ x : K, ∃ c : L, ∀ t : K, T (x*t) = c*T t := by
  intro x
  have hx : x ∈ Subfield.closure S := by simp [gen]
  induction hx using Subfield.closure_induction with
  | mem _ h => exact test _ h
  | one => exact ⟨1, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨u,hu⟩ := ha
    obtain ⟨v,hv⟩ := hb
    exact ⟨u+v,fun t => by rw [add_mul,map_add,hu,hv,add_mul]⟩
  | neg a _ ha =>
    obtain ⟨u,hu⟩ := ha
    exact ⟨-u,fun t => by rw [neg_mul,map_neg,hu,neg_mul]⟩
  | inv a _ ha =>
    by_cases az : a = 0
    · exact ⟨0,by simp [az]⟩
    obtain ⟨u,hu⟩ := ha
    have id (t : K) : T t = u * T (a⁻¹ * t) := by
      rw [← hu, mul_inv_cancel_left₀ az]
    have uz : u ≠ 0 := by
      obtain ⟨t,ht⟩ := nz
      intro f
      exact ht ((id t).trans (by rw [f,zero_mul]))
    exact ⟨u⁻¹, fun t => by rw [id t, inv_mul_cancel_left₀ uz]⟩
  | mul a b _ _ ha hb =>
    obtain ⟨u,hu⟩ := ha
    obtain ⟨v,hv⟩ := hb
    exact ⟨u*v, fun t => by rw [mul_assoc,hu,hv,mul_assoc]⟩

/-- The terminal step, phrased so that the scalar witnesses and
additive spanning sets are allowed to depend on the generator.
The reciprocal data may be given on a different set H. -/
theorem rigidity (T : K →+ L) (nz : ∃ z : K, T z ≠ 0) (H S : Set K) (f : K → L)
    (gen : Subfield.closure S = ⊤)
    (test : ∀ x ∈ S, ∃ (c : L) (Z : Set K), AddSubgroup.closure Z = ⊤ ∧
      ∀ z ∈ Z, T (x*z) = c*T z)
    (agreement : ∀ x ∈ H, T x⁻¹ = (f x)⁻¹) :
    ∃ σ : K →+* L, T 1 ≠ 0 ∧ (∀ x : K, T x = T 1 * σ x) ∧
      ∀ x ∈ H, f x = σ x / T 1 := by
  have eigen := all_scalars T nz gen (by
    intro x hx
    obtain ⟨c,Z,hZ,t⟩ := test x hx
    exact ⟨c,lift_tests T hZ x c t⟩)
  have reg : T 1 ≠ 0 := by
    obtain ⟨x,hx⟩ := nz
    obtain ⟨c,hc⟩ := eigen x
    intro h
    apply hx
    simpa [h] using hc 1
  have mul (x y : K) : T (x*y) / T 1 = (T x / T 1) * (T y / T 1) := by
    obtain ⟨c,hc⟩ := eigen x
    have hx : T x = c * T 1 := by simpa using hc 1
    rw [hc,hx]
    field_simp
  let σ : K →+* L := {
    toFun := fun x => T x / T 1
    map_one' := div_self reg
    map_mul' := mul
    map_zero' := by simp
    map_add' := fun x y => by rw [map_add,add_div] }
  have res (x : K) : T x = T 1 * σ x := by
    change T x = T 1 * (T x / T 1)
    field_simp
  refine ⟨σ,reg,res,?_⟩
  intro x hx
  apply inv_injective
  rw [← agreement x hx,res,map_inv₀,inv_div,div_eq_mul_inv]

end ReciprocalProjections
