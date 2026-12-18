import MultiplicativeConvolutions.SparseUnitIntervalCover
import MultiplicativeConvolutions.OriginalCalendarEmptyGroups
import MultiplicativeConvolutions.SparseAsymptoticBudget

/-! The large spectrum of the actual sparse Fourier factor on a single arm
has a subpower unit-interval cover, with a power probability of failure. -/
noncomputable section
namespace MultiplicativeConvolutions.SingleArmSparseExceptional
open Set Finset MeasureTheory MeasureTheory.Measure
open MultiplicativeConvolutions.FirstClockCut
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.InfiniteSparseFourier
open MultiplicativeConvolutions.ActualSparseSpectrum
open MultiplicativeConvolutions.SparseUnitIntervalCover
open MultiplicativeConvolutions.SparseCalendarGroups
open MultiplicativeConvolutions.OriginalCalendarEmptyGroups
open MultiplicativeConvolutions.OrderedSparseRepresentatives
open MultiplicativeConvolutions.SparseAsymptoticBudget
open MultiplicativeConvolutions.SparseCosineBudget
open MultiplicativeConvolutions.BernoulliPrefixLaw

theorem sparse_cover_at_good_calendar {r : ℕ} (s : Fin r→ℝ)
    (hs : ∀ j,0 < |s j|) {a b : ℝ} (ha : 0<a)
    (hA : ∀ j,a≤clockDuration s j) (hb : 0≤b)
    (hB : ∀ j,clockDuration s j≤b) (active : Set (Fin r))
    {Δ A γ θ τ : ℝ} (hΔ : Δ≠0)
    (hθ0 : 0<θ) (hθ1 : θ≤1) (hτ0 : 0<τ) (hτ1 : τ≤1/8)
    (hRate : τ*(2*b+Real.log 6-Real.log θ)+Real.log (1+θ)≤a*γ)
    {m : ℕ} (hm : 0<m) :
    ∃ δ C : ℝ,0<δ ∧ 0<C ∧ ∀ (x : ℕ→Fin r) (R : ℝ),1≤R →
      let n := ⌈Real.log R/((m:ℝ)*a)⌉₊
      16≤n → ((emptyGroups (fun i=>x i∈active) m n).card:ℝ)<(τ/4)*(n:ℝ) →
      ∃ starts : Finset ℝ,(starts.card:ℝ)≤C*R^γ ∧
        ∀ ξ, |ξ|≤A*R →
          R^(-δ)<‖infiniteFourier (sparseWeights s x Δ {i | x i∈active}) ξ‖ →
          ∃ y∈starts,ξ∈Set.Icc y (y+1) := by
  let G := Real.exp ((2*(m:ℝ))*b)
  let u := 1/(4*(1+G))
  let η := -Real.log (Real.cos (Real.pi*u))
  let δ := (τ/4)*η/((m:ℝ)*a)
  let H := ⌈(1+G)*(1/2)+1/2⌉₊
  let Q : ℝ := 2*(H:ℝ)+1
  let Nterm := ⌈A*|Δ|+1/2⌉₊
  let Nr := ⌈1/(2*|Δ|)⌉₊
  let W := (m:ℝ)*(2*b)+Real.log 6-Real.log θ
  let V := τ*W+Real.log (1+θ)
  let C := (2*(Nterm:ℝ)+1)*Real.exp (8*W+V)*(2*(Nr:ℝ)+1)
  have hm0 : 0<(m:ℝ) := by exact_mod_cast hm
  have hm1 : 1≤(m:ℝ) := by exact_mod_cast hm
  have hma : 0<(m:ℝ)*a := mul_pos hm0 ha
  have hG : 1≤G := Real.one_le_exp (by positivity)
  have hGu : 0<1+G := by linarith only [hG]
  have hu0 : 0<u := by dsimp [u]; positivity
  have hSmall : (1+G)*u<1/2 := by
    have H' : (1+G)*u=1/4 := by dsimp [u]; field_simp
    linarith only [H']
  have hu1 : u<1/2 := by
    have H' : u≤(1+G)*u := by nlinarith only [hu0,hG]
    exact H'.trans_lt hSmall
  have hη : 0<η := neg_pos.mpr (Real.log_neg (cosine_penalty_between_zero_one hu0 hu1).1
    (cosine_penalty_between_zero_one hu0 hu1).2)
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hQ1 : 1≤Q := by dsimp [Q]; linarith only [show 0≤(H:ℝ) by positivity]
  have hH : (1+G)*(1/2)+1/2≤(H:ℝ) := Nat.le_ceil _
  have hQ6 : Q≤6*G := by
    have h' := Nat.ceil_lt_add_one (show 0≤(1+G)*(1/2)+1/2 by positivity)
    change (H:ℝ)<(1+G)*(1/2)+1/2+1 at h'
    dsimp [Q]
    linarith only [h',hG]
  have hQL : Real.log Q≤(m:ℝ)*(2*b)+Real.log 6 := by
    have hh := Real.log_le_log (zero_lt_one.trans_le hQ1) hQ6
    rw [Real.log_mul (by norm_num : (6:ℝ)≠0) (by grind : G≠0)] at hh
    dsimp [G] at hh
    rw [Real.log_exp] at hh
    linarith only [hh]
  refine ⟨δ,C,hδ,by dsimp [C]; positivity,?_⟩
  intro x R hR
  let n := ⌈Real.log R/((m:ℝ)*a)⌉₊
  have hnα : 0≤Real.log R/((m:ℝ)*a) := div_nonneg (Real.log_nonneg hR) hma.le
  have hn1 : (n:ℝ)≤Real.log R/((m:ℝ)*a)+1 := (Nat.ceil_lt_add_one hnα).le
  have hnL : Real.log R≤(n:ℝ)*((m:ℝ)*a) := (div_le_iff₀ hma).mp (Nat.le_ceil _)
  change 16≤n → _
  intro hn16 hEmpty
  let f := ⌈(τ/4)*(n:ℝ)⌉₊
  let e := f+2
  let k := 2*(e+f)
  let Ninit := ⌈A*R*|Δ|+1/2⌉₊
  have hn16' : 16≤(n:ℝ) := by exact_mod_cast hn16
  have hf1 : (f:ℝ)≤(τ/4)*(n:ℝ)+1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hkT : (k:ℝ)≤τ*(n:ℝ)+8 := by dsimp [k,e]; push_cast; linarith only [hf1]
  have hkN : k≤n := by
    have h' := mul_le_mul_of_nonneg_right hτ1 (show 0≤(n:ℝ) by positivity)
    exact_mod_cast (show (k:ℝ)≤(n:ℝ) by linarith only [hkT,h',hn16'])
  have hF : δ*Real.log R/η≤(f:ℝ) := by
    apply (div_le_iff₀ hη).mpr
    calc
      δ*Real.log R ≤ δ*((n:ℝ)*((m:ℝ)*a)) := mul_le_mul_of_nonneg_left hnL hδ.le
      _ = ((τ/4)*(n:ℝ))*η := by dsimp [δ]; field_simp
      _ ≤ (f:ℝ)*η := mul_le_mul_of_nonneg_right (Nat.le_ceil _) hη.le
  let act := {i : ℕ | x i∈active}
  let rep := orderedRep (fun i=>x i∈active) m n
  let sel := useGroups (fun i=>x i∈active) m n
  have hE : selᶜ.card≤e := by
    have H' : (emptyGroups (fun i=>x i∈active) m n).card≤f := by
      have ht := hEmpty.le.trans (Nat.le_ceil ((τ/4)*(n:ℝ)))
      exact_mod_cast ht
    exact (count_nonselected (fun i=>x i∈active) m n).trans (Nat.add_le_add_right H' 2)
  obtain ⟨bins,hBins,hCover⟩ := actual_sparse_spectrum_cover s x hs ha hA hb hB hΔ
    (zero_lt_one.trans_le hR) hu0 hu1 hθ0 hθ1 act hkN rep
    (orderedRep_strict _ hm) (orderedRep_start _ m n)
    (by dsimp [rep]; rw [orderedRep_end,Nat.cast_mul]; linarith only [hnL])
    (2*m) (orderedRep_gap _ hm) sel (fun _ hj=>selected_representative_active _ m n hj)
    e f H Ninit Nterm hE hF (le_refl _)
    (by simpa only [Nat.cast_mul,Nat.cast_ofNat] using hSmall)
    (by simpa only [Nat.cast_mul,Nat.cast_ofNat] using hH)
    (Nat.le_ceil _) (Nat.le_ceil _)
  let U := {ξ : ℝ | |ξ|≤A*R ∧ R^(-δ)<‖infiniteFourier (sparseWeights s x Δ act) ξ‖}
  obtain ⟨starts,hStarts,hStartCover⟩ := fixed_radius_unit_intervals (U:=U)
    (bins.image (fun z : ℤ=>(z:ℝ)/Δ)) Nr (Nat.le_ceil _)
    (by
      rintro ξ ⟨hξ,hFξ⟩
      obtain ⟨z,hz,hRadius⟩ := hCover ξ hξ hFξ
      exact ⟨(z:ℝ)/Δ,Finset.mem_image.mpr ⟨z,hz,rfl⟩,hRadius⟩)
  have hIndex : (starts.card:ℝ)≤(bins.card:ℝ)*(2*(Nr:ℝ)+1) := by
    have h := hStarts.trans (Nat.mul_le_mul_right _ Finset.card_image_le)
    exact_mod_cast h
  have hPower := bound_cover_budget_by_power (n0:=1) (k0:=8) (m:=(m:ℝ))
    ha (show 0≤2*b by positivity) (Real.log_nonneg (by norm_num)) hθ0 hθ1
    hτ0.le hm1 hR hQ1 hQL hn1 hkT hRate
  refine ⟨starts,?_ ,fun ξ hξ hFξ=>hStartCover ξ ⟨hξ,hFξ⟩⟩
  calc
    _ ≤ (bins.card:ℝ)*(2*(Nr:ℝ)+1) := hIndex
    _ ≤ ((2*(Nterm:ℝ)+1)*(Q^k*((1+θ)^n/θ^k)))*(2*(Nr:ℝ)+1) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      simpa only [Q,mul_assoc] using hBins
    _ ≤ ((2*(Nterm:ℝ)+1)*(Real.exp (8*W+V)*R^γ))*(2*(Nr:ℝ)+1) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [W,V,one_mul] using hPower
    _ = _ := by dsimp [C]; ring

end MultiplicativeConvolutions.SingleArmSparseExceptional
