module

public import OrderedTranslation.Monomials

@[expose] public section

/-!
# Scalar action on the part of a layer used by the proof

Apply a realized monomial to a single dual coordinate and dilate it.
This avoids a separate induction on generators of the graded Lie algebra.
-/

namespace OrderedPhases.Translation

variable {X : Type*} [AddGroup X] {p : ℕ}

theorem scale_monomial [NeZero p] (xs : List X) (ℓ : Dual X p) (t : ZMod p) :
    (monomial xs (scale t ℓ) : ZMod p) = t^xs.length * monomial xs ℓ := by
  induction xs with
  | nil => simp [monomial]
  | cons x xs ih =>
    simp only [monomial_cons,Pi.mul_apply,coordinate,Nat.cast_mul,
      ZMod.natCast_zmod_val,List.length_cons,ih,pow_succ]
    change t*ℓ x * _ = _
    ac_rfl

variable {r : ℕ} {g : Ambient (ZMod p)}

theorem dilation_congr {x y : Ambient (ZMod p)}
    (he : trunc _ r x = trunc _ r y) (t : ZMod p) :
    trunc _ r (dilation t x) = trunc _ r (dilation t y) := by
  rw [← mul_inv_eq_one,← map_inv,← map_mul,← map_inv,← map_mul,trunc_one]
  apply lowerCentralSeries.map (dilation t) r
  refine ⟨x*y⁻¹,?_,rfl⟩
  apply (trunc_one _ _).mp
  rw [map_mul,map_inv,he,mul_inv_cancel]

theorem undilate {F : Functions X p} (h : F ∈ universal X p)
    (t : (ZMod p)ˣ) (ℓ : Dual X p) :
    dilation t (F ℓ) = F (scale t ℓ) := by
  have he := congrFun (fixed_word t h) ℓ
  rw [← he]
  change dilation (↑t) (dilation (↑t⁻¹) (F (scale t ℓ))) = _
  rw [dilation_comp,Units.mul_inv,dilation_one]

variable [NeZero p]

theorem layer_exponent (hg : g ∈ lowerCentralSeries _ r) :
    (trunc _ (r+1) g)^p = 1 := by
  rw [← map_pow,trunc_one]
  exact ambient_power _ _ _ hg

theorem exponent_congr (hg : g ∈ lowerCentralSeries _ r) {a b : ℕ}
    (h : (a : ZMod p) = b) :
    trunc _ (r+1) (g^a) = trunc _ (r+1) (g^b) := by
  have hmod (n : ℕ) : trunc _ (r+1) (g^(n%p)) = trunc _ (r+1) (g^n) := by
    rw [map_pow,map_pow]
    conv => rhs; arg 2; rw [← Nat.mod_add_div n p]
    rw [pow_add,pow_mul,layer_exponent hg,one_pow,mul_one]
  have he := congrArg ZMod.val h
  rw [ZMod.val_natCast,ZMod.val_natCast] at he
  exact (hmod a).symm.trans ((congrArg (fun n => trunc _ (r+1) (g^n)) he).trans (hmod b))

theorem dilation_layer (hg : g ∈ lowerCentralSeries _ r)
    (hn : g ∈ ⁅N (ZMod p),N (ZMod p)⁆) (t : (ZMod p)ˣ) :
    trunc _ (r+1) (dilation t g) = trunc _ (r+1) (g ^ ((t : ZMod p).val ^ (r+1))) := by
  let xs := List.replicate (r+1) (1 : ZMod p)
  let ℓ := AddMonoidHom.id (ZMod p)
  obtain ⟨C,hC,hc⟩ := realize hg hn (xs := xs) (by simp [xs])
  have h₁ : trunc _ (r+1) (C ℓ) = trunc _ (r+1) g := by
    rw [hc]
    simpa only [pow_one] using exponent_congr hg (a := monomial xs ℓ) (b := 1) (by
      simp [monomial,xs,ℓ,List.map_replicate])
  rw [← dilation_congr h₁ (↑t),undilate
    ((universal _ _).commutator_le_self hC),hc]
  apply exponent_congr hg
  rw [scale_monomial]
  simp [monomial,xs,ℓ,List.map_replicate]

end OrderedPhases.Translation
