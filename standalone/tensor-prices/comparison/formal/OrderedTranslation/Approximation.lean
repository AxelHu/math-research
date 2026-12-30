module

public import OrderedTranslation.Homogeneous
public import OrderedTranslation.Binomial
public import OrderedTranslation.Taylor
public import OrderedTranslation.Degrees
public import OrderedTranslation.BandWeight

@[expose] public section

/-!
# Unconditional approximation on the whole dual

The induction eliminates one of the evaluation parameters at a time.
A difference of order i raises the weight budget by i, exactly the
cost of multiplying by the corresponding binomial.  Every surviving
positive monomial is handled by homogeneous projection.
-/

namespace OrderedPhases.Translation

open Calculus

variable {X : Type*} [AddGroup X] {p : ℕ} [Fact p.Prime] {r b : ℕ}
    {F : Functions X p}

theorem projected_step (hd : Deep r F) (v : Dual X p) (x : X)
    (P : Dual X p → Dual X p) (xs : List X)
    (h : ∀ i < p, byChoose (del v i F ∘ P) x xs i ∈ Projected X p r) :
    byMonomial (fun ℓ => F (scale (ℓ x) v + P ℓ)) xs ∈ Projected X p r := by
  let seq (m : ℕ) : Functions X p :=
    fun ℓ => series F v (P ℓ) (ℓ x).val m
  have hs (m : ℕ) (hm : m ≤ p) : byMonomial (seq m) xs ∈ Projected X p r := by
    induction m with
    | zero =>
      rw [show byMonomial (seq 0) xs = 1 by funext; simp [byMonomial,seq,series]]
      exact Subgroup.one_mem _
    | succ m ih =>
      apply projected_congr ((Projected X p r).mul_mem (ih (by omega)) (h m hm))
      intro ℓ
      rw [Pi.mul_apply,map_mul]
      unfold byMonomial byChoose
      dsimp only [seq,Function.comp_apply]
      rw [series,map_pow,map_mul,
        (trunc_commute _ (series_deep hd _ _ _ _) _).mul_pow,← map_pow,← map_pow,pow_mul]
  apply projected_congr (hs p le_rfl)
  intro ℓ
  have he := series_eval hd v (P ℓ) (ℓ x).val p (ZMod.val_lt _)
  rw [← scale_nat,ZMod.natCast_zmod_val] at he
  unfold byMonomial
  rw [map_pow,map_pow,he]

theorem projected_bound_param (hd : Deep r F) (hn : Derived F)
    (hw : Bound r b F) (vs : List (X × Dual X p)) (xs : List X)
    (hl : xs.length ≤ b) (hz : xs = [] → F 0 = 1) :
    byMonomial (F ∘ Param vs) xs ∈ Projected X p r := by
  induction vs generalizing F b xs with
  | nil =>
    by_cases hs : xs = []
    · rw [show byMonomial (F ∘ Param []) xs = 1 by
        funext ℓ; simp [byMonomial,Param,hz hs]]
      exact Subgroup.one_mem _
    by_cases ht : b ≤ r+1
    · exact projected_monomial (hd 0) (hn 0) hs (hl.trans ht)
    apply projected_deeper
    intro ℓ
    exact Subgroup.pow_mem _ (hw [] (by simp; omega) 0) _
  | cons a vs ih =>
    obtain ⟨x,v⟩ := a
    apply projected_step hd v x (Param vs) xs
    intro i hi
    cases i with
    | zero =>
      have he : byChoose (del v 0 F ∘ Param vs) x xs 0 =
          byMonomial (F ∘ Param vs) xs := by
        funext ℓ
        simp [byChoose,byMonomial,del]
      rw [he]
      exact ih hd hn hw xs hl hz
    | succ i =>
      have hd' : Deep r (del v (i+1) F) := del_subgroup hd v _
      have hn' : Derived (del v (i+1) F) := del_subgroup hn v _
      apply projected_choose (fun ℓ => hd' (Param vs ℓ)) _ _ _ (by omega) hi
      intro ys hy hlen
      exact ih hd' hn' (bound_del hw _ _) ys (by omega) (fun h => (hy h).elim)

theorem projected_param (hd : Deep r F) (hn : Derived F)
    (hw : Weight (addStep _) b F) (vs : List (X × Dual X p)) (xs : List X)
    (hl : xs.length ≤ b) (hz : xs = [] → F 0 = 1) :
    byMonomial (F ∘ Param vs) xs ∈ Projected X p r :=
  projected_bound_param hd hn (bound_weight r hw) vs xs hl hz

theorem projected_finite (hd : Deep r F) (hn : Derived F) (hw : Bound r 0 F)
    (hz : F 0 = 1) (hs : FiniteDependence r F) : F ∈ Projected X p r := by
  obtain ⟨S,hS⟩ := hs
  obtain ⟨vs,hvs⟩ := param_on (p := p) S
  apply projected_congr (projected_bound_param hd hn hw vs [] le_rfl (fun _ => hz))
  intro ℓ
  simpa [byMonomial,monomial] using (hS _ _ (hvs ℓ)).symm

theorem projected_weight [Fintype X] (hd : Deep r F) (hn : Derived F)
    (hw : Weight (addStep _) 0 F) (hz : F 0 = 1) :
    F ∈ Projected X p r := by
  obtain ⟨vs,hvs⟩ := param_identity (p := p) (X := X)
  have h := projected_param hd hn hw vs [] le_rfl (fun _ => hz)
  rw [show byMonomial (F ∘ Param vs) [] = F by
    funext ℓ; simp [byMonomial,monomial,hvs]] at h
  exact h

/-- The original interface is discharged at every index, including 0 and 1. -/
theorem approximation (X : Type*) [AddGroup X]
    (p : ℕ) [Fact p.Prime] (r : ℕ) : Approximation X p r := by
  intro F h hn hd hz hi
  exact projected_invariant (projected_finite hd hn (bound_weight _ (band_weight h)) hz
    (band_dependence _ h)) hi

theorem through (X : Type*) [AddGroup X]
    (p : ℕ) [Fact p.Prime] (n : ℕ) : Through X p n :=
  fun r _ _ => approximation X p r

end OrderedPhases.Translation
