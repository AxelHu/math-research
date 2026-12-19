import PeakFlat.FrequentPeaks

/-! An extremizing orbit can be stopped in a fixed annulus, without changing
the relative transverse error for similarities preserving a splitting. -/
noncomputable section
namespace PeakFlat.PeakProjectionGeometry
open Filter Set Topology Metric FrequentPeaks

variable {V : Type*} [NormedAddCommGroup V]

theorem annulus_hit_preserving (s : V → V) (g : V → ℝ) (P : V → Prop)
    {a b R : ℝ} (ha : 0<a) (hb : 0≤b) (hb' : b<1) (hR : 0<R)
    (hLower : ∀ x,a*‖x‖≤‖s x‖) (hUpper : ∀ x,‖s x‖≤b*‖x‖)
    (hGood : ∀ x,g x≤g (s x)) (hPres : ∀ x,P x → P (s x))
    (x : V) (hx : R≤‖x‖) (hPx : P x) :
    ∃ y : V,a*R≤‖y‖ ∧ ‖y‖≤R ∧ g x≤g y ∧ P y := by
  have H := (tendsto_pow_atTop_nhds_zero_of_lt_one hb hb').mul_const ‖x‖
  rw [zero_mul] at H
  obtain ⟨n,hn⟩ := (H.eventually_lt_const hR).exists
  have hExists : ∃ n : ℕ,‖(s^[n]) x‖≤R :=
    ⟨n,(step_iter_norm s hb hUpper x n).trans hn.le⟩
  let k := Nat.find hExists
  have hk : ‖(s^[k]) x‖≤R := Nat.find_spec hExists
  have hIter (n : ℕ) : P ((s^[n]) x) := by
    induction n with
    | zero => exact hPx
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hPres _ ih
  refine ⟨(s^[k]) x,?_,hk,monotone_step_iter s g hGood x k,hIter k⟩
  by_cases h0 : k=0
  · have H₁ := (hLower x).trans (hUpper x)
    have hab : a≤b := le_of_mul_le_mul_right H₁ (hR.trans_le hx)
    rw [h0,Function.iterate_zero_apply]
    exact ((mul_le_mul_of_nonneg_right (hab.trans hb'.le) hR.le).trans_eq
      (one_mul _)).trans hx
  · have hpred : k-1<k := by omega
    have hB : R<‖(s^[k-1]) x‖ := lt_of_not_ge (Nat.find_min hExists hpred)
    have E : (s^[k]) x=s ((s^[k-1]) x) := by
      conv_lhs => rw [show k=k-1+1 by omega,Function.iterate_succ_apply']
    rw [E]
    exact (mul_le_mul_of_nonneg_left hB.le ha.le).trans (hLower _)

omit [NormedAddCommGroup V] in
theorem exists_positive_weight_branch {J : Type*}
    (B : Finset J) (p : J → ℝ) (hp : ∀ j∈B,0≤p j) (hm : ∑ j∈B,p j=1)
    (L : J → V → V) (χ : V → ℂ) (c : J → V → ℂ)
    (hc : ∀ j∈B,∀ x,‖c j x‖=1)
    (hEq : ∀ x,χ x=∑ j∈B,(p j:ℂ)*c j x*χ (L j x)) (x : V) :
    ∃ j∈B,0<p j ∧ ‖χ x‖≤‖χ (L j x)‖ := by
  let C := B.filter (fun j => 0<p j)
  have hpC : ∀ j∈C,0≤p j := fun j hj => (Finset.mem_filter.mp hj).2.le
  have hcC : ∀ j∈C,∀ x,‖c j x‖=1 := fun j hj => hc j (Finset.mem_filter.mp hj).1
  have hzero (j : J) (hj : j∈B) (hj' : j∉C) : p j=0 := by
    refine le_antisymm ?_ (hp j hj)
    by_contra! H
    exact hj' (Finset.mem_filter.mpr ⟨hj,H⟩)
  have hmC : ∑ j∈C,p j=1 := by
    rw [←hm]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    exact hzero
  have hEqC (x : V) : χ x=∑ j∈C,(p j:ℂ)*c j x*χ (L j x) := by
    rw [hEq x]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro j hj hj'
    simp [hzero j hj hj']
  obtain ⟨j,hj,hb⟩ := exists_fourier_non_decreasing_branch C p hpC hmC L χ c hcC hEqC x
  exact ⟨j,(Finset.mem_filter.mp hj).1,(Finset.mem_filter.mp hj).2,hb⟩

theorem stop_small_transverse {J : Type*}
    (B : Finset J) (p : J → ℝ) (hp : ∀ j∈B,0≤p j) (hm : ∑ j∈B,p j=1)
    (L : J → V → V) (χ : V → ℂ) (c : J → V → ℂ)
    (hc : ∀ j∈B,∀ x,‖c j x‖=1)
    (hEq : ∀ x,χ x=∑ j∈B,(p j:ℂ)*c j x*χ (L j x))
    (P : V → V) (r : J → ℝ) {a b R δ : ℝ}
    (ha : 0<a) (hb : 0≤b) (hb' : b<1) (hR : 0<R)
    (hr : ∀ j∈B,a≤r j ∧ r j≤b)
    (hNorm : ∀ j∈B,∀ x,‖L j x‖=r j*‖x‖)
    (hTrans : ∀ j∈B,∀ x,‖L j x-P (L j x)‖=r j*‖x-P x‖)
    (x : V) (hx : R≤‖x‖) (hδ : 0≤δ) (hPx : ‖x-P x‖≤δ*‖x‖) :
    ∃ y : V,a*R≤‖y‖ ∧ ‖y‖≤R ∧ ‖χ x‖≤‖χ y‖ ∧ ‖y-P y‖≤δ*R := by
  choose j hj hpos hgood using exists_positive_weight_branch B p hp hm L χ c hc hEq
  let s (x : V) := L (j x) x
  have hL (x : V) : a*‖x‖≤‖s x‖ := by
    rw [show s x=L (j x) x from rfl,hNorm _ (hj x)]
    exact mul_le_mul_of_nonneg_right (hr _ (hj x)).1 (norm_nonneg _)
  have hU (x : V) : ‖s x‖≤b*‖x‖ := by
    rw [show s x=L (j x) x from rfl,hNorm _ (hj x)]
    exact mul_le_mul_of_nonneg_right (hr _ (hj x)).2 (norm_nonneg _)
  let Q (x : V) := ‖x-P x‖≤δ*‖x‖
  have hQ (x : V) (Hx : Q x) : Q (s x) := by
    dsimp only [Q,s] at *
    rw [hTrans _ (hj x),hNorm _ (hj x),mul_left_comm δ]
    exact mul_le_mul_of_nonneg_left Hx (ha.le.trans (hr _ (hj x)).1)
  obtain ⟨y,hyL,hyU,hyG,hyδ⟩ :=
    annulus_hit_preserving s (fun z=>‖χ z‖) Q ha hb hb' hR hL hU hgood hQ x hx hPx
  exact ⟨y,hyL,hyU,hyG,hyδ.trans (mul_le_mul_of_nonneg_left hyU hδ)⟩

#print axioms stop_small_transverse
end PeakFlat.PeakProjectionGeometry
