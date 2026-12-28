import Balance

/-! Varying the target costs one more power of omega in the rank of
the closure. In a balanced test even the last point need not be attained. -/
noncomputable section
namespace LawComparison
open BiasSpectrum PolynomialSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal

variable {X A : Type} [AddCommGroup X] [AddCommGroup A] {d a b : ℕ}

lemma poly_sum {P : X → A} (h : Poly d P) (m : ℕ) :
    Poly d (sampleSum P m) := by
  have hs (s : Finset (Fin m)) : Poly d (fun u : Fin m → X => ∑ i ∈ s, P (u i)) := by
    induction s using Finset.induction_on with
    | empty => simpa using (poly_const (X:=Fin m → X) d (0 : A))
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (h.pull (packHom (fun u : Fin m → X => u i) (fun _ _ => rfl))).add ih
  exact hs Finset.univ

def varying (d a b : ℕ) : Set ℝ := {r | ∃ A : Alphabet, r ∈ values d a b A.obj}

lemma varying_sub (d a b : ℕ) : varying d a b ⊆ actualMass d := by
  rintro _ ⟨A,X,P,h,rfl⟩
  let U := Fin a → X.obj
  let V := Fin b → X.obj
  exact ⟨{obj:=U × V},A,_,
    ((poly_sum h a).pull (AddMonoidHom.fst U V)).sub
      ((poly_sum h b).pull (AddMonoidHom.snd U V)),by
        simp only [mass,sub_eq_zero,balance]
        rfl⟩

lemma test_groups (n : ℕ) :
    primeLength (Nat.card (ZMod (2^n))) = n ∧
    ((Fintype.card (ZMod (2^n)) : ℝ)⁻¹ = (2⁻¹ : ℝ)^n) := by
  rw [Nat.card_eq_fintype_card,ZMod.card]
  refine ⟨?_, by simp⟩
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',length_step Nat.prime_two (by positivity),ih]

lemma uniform_sample (d : ℕ) (hp : 0 < a+b) (n : ℕ) :
    (2⁻¹ : ℝ)^n ∈ varying (d+1) a b := by
  let A := ZMod (2^n)
  refine ⟨{obj:=A},{obj:=A},id,poly_additive d (AddMonoidHom.id _),?_⟩
  rw [←mixed_law,←(test_groups n).2]
  change mixed a b (independent (U:=A)) = _
  rw [mixed_eq,moment_independent hp]
  intro χ
  by_cases h : χ = 0 <;> simp [independent_apply,h]

theorem varying_last (d : ℕ) (hp : 0 < a+b) :
    stage (closure (varying (d+1) a b)) (ω^(d:Rank)) = {0} := by
  apply Subset.antisymm ((stage_mono (closure_mono (varying_sub _ _ _)) _).trans
    (zeros_last d).subset)
  apply singleton_subset_iff.mpr
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ (2⁻¹:ℝ) by norm_num) (by norm_num)
  cases d with
  | zero =>
    rw [Nat.cast_zero, Ordinal.opow_zero, show (1:Rank) = Order.succ 0 by simp,
      stage_succ isClosed_closure, stage_zero]
    apply accPt_iff_nhds.mpr
    intro U hU
    obtain ⟨n,hn⟩ := (hlim.eventually hU).exists
    exact ⟨(2⁻¹:ℝ)^n,⟨hn,subset_closure (uniform_sample 0 hp n)⟩,by positivity⟩
  | succ d =>
    rw [Ordinal.natCast_succ]
    have he (n : ℕ) : (2⁻¹:ℝ)^n ∈ stage (closure (varying (d+2) a b)) (ω^(d:Rank)*n) := by
      have hs : values (d+2) a b (ZMod (2^n)) ⊆ varying (d+2) a b :=
        fun _ h => ⟨{obj:=ZMod (2^n)},h⟩
      apply stage_mono (hs.trans subset_closure) _
      have h := values_last d (ZMod (2^n)) hp
      rw [(test_groups n).1,(test_groups n).2] at h
      rw [h]
      rfl
    refine mem_stage.mpr
      ⟨isClosed_closure.mem_of_tendsto hlim (Eventually.of_forall fun n =>
        stage_subset _ _ (he n)),?_⟩
    intro c hc
    obtain ⟨n,hn⟩ := Ordinal.lt_omega0_opow_succ.mp hc
    apply accPt_iff_nhds.mpr
    intro V hv
    obtain ⟨m,hv',hm⟩ := ((hlim.eventually hv).and (eventually_ge_atTop n)).exists
    have hle : ω^(d:Rank) * (n:Rank) ≤ ω^(d:Rank) * (m:Rank) :=
      mul_le_mul_right (show (n:Rank) ≤ m by exact_mod_cast hm) _
    exact ⟨(2⁻¹:ℝ)^m,⟨hv',stage_anti (hn.le.trans hle) (he m)⟩,by positivity⟩

lemma diagonal_pos (d a : ℕ) {r : ℝ} (hr : r ∈ varying d a a) : 0 < r := by
  obtain ⟨A,X,P,_,rfl⟩ := hr
  rw [balance,Fintype.expect_eq_sum_div_card]
  apply div_pos _ (by positivity)
  apply Finset.sum_pos'
  · intro z _
    split <;> norm_num
  · exact ⟨(0,0),Finset.mem_univ _,by simp⟩

theorem not_closed (d a : ℕ) (ha : 0 < a) : ¬ IsClosed (varying (d+1) a a) := by
  intro hc
  have h := varying_last (a:=a) (b:=a) d (by omega)
  rw [hc.closure_eq] at h
  have hz := stage_subset _ _ (show (0:ℝ) ∈ stage (varying (d+1) a a) (ω^(d:Rank))
    from by rw [h]; rfl)
  exact (lt_irrefl _) (diagonal_pos _ _ hz)

end LawComparison
