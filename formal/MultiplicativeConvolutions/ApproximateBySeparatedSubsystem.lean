import MultiplicativeConvolutions.UniformSubsystemLaw
import MultiplicativeConvolutions.SeparatedHausdorffNets

/-! Compact similarity attractors admit actual uniform self-similar
subsystem measures carried by the original set with dimension as high
as any prescribed exponent strictly below its Hausdorff dimension. -/
noncomputable section
namespace MultiplicativeConvolutions.ApproximateBySeparatedSubsystem
open MeasureTheory MeasureTheory.Measure Filter Topology Set Metric
open MultiplicativeConvolutions.SeparatedHausdorffNets MultiplicativeConvolutions.SeparatedSubsystemCylinders
open MultiplicativeConvolutions.CompactSubsystemCoding MultiplicativeConvolutions.CompactSubsystemDimension
open MultiplicativeConvolutions.PrefixFrostmanMass MultiplicativeConvolutions.UniformSubsystemLaw
open scoped ENNReal NNReal

theorem exists_scale_inequality {s t c : ℝ} (ht : s<t) (hc : 0<c)
    {δ : ℝ≥0} (hδ : 0<δ) :
    ∃ r : ℝ≥0,0<r ∧ r<δ ∧ (r:ℝ)<1 ∧ (2*(r:ℝ))^t≤(c*(r:ℝ))^s := by
  let q (n : ℕ) := 1/((n:ℝ)+1)
  have hQ (n : ℕ) : 0<q n := by dsimp [q]; positivity
  have hQ0 : Tendsto q atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hP := (Real.continuousAt_rpow_const 0 (t-s) (Or.inr (sub_nonneg.mpr ht.le))).tendsto.comp hQ0
  rw [Real.zero_rpow (sub_ne_zero.mpr ht.ne')] at hP
  have hδ' : 0<(δ:ℝ) := by exact_mod_cast hδ
  have hcP : 0<c^s/2^t := by positivity
  obtain ⟨n,hnδ,hn1,hnP⟩ := ((hQ0.eventually_lt_const hδ').and
    ((hQ0.eventually_lt_const one_pos).and (hP.eventually_lt_const hcP))).exists
  refine ⟨⟨q n,(hQ n).le⟩,hQ n,hnδ,hn1,?_⟩
  change (2*q n)^t≤(c*q n)^s
  rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) (hQ n).le,Real.mul_rpow hc.le (hQ n).le]
  have E : (q n)^t = (q n)^(t-s)*(q n)^s := by rw [←Real.rpow_add (hQ n)]; ring_nf
  rw [E,←mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (hQ n).le _)
  have hPos : 0<(2:ℝ)^t := by positivity
  exact (mul_le_mul_of_nonneg_left hnP.le hPos.le).trans_eq (by field_simp)

variable {V I : Type*} [MetricSpace V] [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]

theorem separated_subsystem_with_frostman (E : Set V) (hE : IsCompact E) (S : I→Similarity E)
    (x₀ : V) (hx₀ : x₀∈E) {a β D : ℝ} (ha : 0<a) (ha₁ : a≤1) (hβ : 0≤β) (hβ₁ : β<1)
    (hS : ∀ i,a≤(S i).ratio ∧ (S i).ratio≤β)
    (hCover : ∀ x∈E,∃ i y,y∈E ∧ (S i).map y=x)
    (hD : 0≤D) (hDiam : ∀ x∈E,∀ y∈E,dist x y≤D)
    (s : ℝ≥0) (hs : 0<s) (hDim : (s:ℝ≥0∞)<dimH E) :
    ∃ (m : ℕ) (hm : m≠0) (C : CodingData E m),
      letI : NeZero m := ⟨hm⟩
      (∀ j,0<(C.S j).ratio) ∧ ∃ (R : ℝ) (K : ℝ≥0∞), 0<R ∧ 0<K ∧ K≠⊤ ∧ (∀ x,codedLaw C {x}=0) ∧
        ∀ x r,0<r → r≤R → codedLaw C (closedBall x r)≤K*ENNReal.ofReal (r^(s:ℝ)) := by
  obtain ⟨d,hd,hd'⟩ := exists_between hDim
  have hdFin : d≠⊤ := hd'.ne_top
  lift d to ℝ≥0 using hdFin
  have hsd : (s:ℝ)<(d:ℝ) := by exact_mod_cast hd
  obtain ⟨δ,hδ,hN⟩ := abundant_compact_separated_nets E hE d hd'
  let k := 4*(D+1)
  have hk : 0<k := by positivity
  let c := a/k
  have hc : 0<c := div_pos ha hk
  obtain ⟨r,hr,hrδ,hr₁,hPrice⟩ := exists_scale_inequality hsd hc hδ
  obtain ⟨U,hU,hFin,hSep,hNet,hCount⟩ := hN r hr hrδ
  letI : Fintype U := hFin.fintype
  let m := Fintype.card U
  have hmC : m=U.ncard := by
    dsimp [m]
    rw [←Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
  have hm : m≠0 := by
    intro h
    change (1:ℝ≥0∞)≤(U.ncard:ℝ≥0∞)*(2*(r:ℝ≥0∞))^(d:ℝ) at hCount
    rw [←hmC,h,Nat.cast_zero,zero_mul] at hCount
    norm_num at hCount
  letI : NeZero m := ⟨hm⟩
  let e : Fin m≃U := (Fintype.equivFin U).symm
  let x (j : Fin m) : V := e j
  have hX (j : Fin m) : x j∈E := hU (e j).2
  have hXSep (i j : Fin m) (hij : i≠j) : (r:ℝ)≤dist (x i) (x j) := by
    have hne : x i≠x j := fun he=>hij (e.injective (Subtype.ext he))
    have H := hSep (e i).2 (e j).2 hne
    exact (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp (by simpa [edist_dist] using H.le)
  let ρ := (r:ℝ)/k
  have hρ : 0<ρ := div_pos (by exact_mod_cast hr) hk
  have hρ₁ : ρ<1 := (div_lt_one₀ hk).mpr (by dsimp [k]; linarith)
  have hSmall : ρ*D≤(r:ℝ)/4 := by
    have H : ρ*k=(r:ℝ) := div_mul_cancel₀ _ hk.ne'
    have hρD : ρ*D≤ρ*(D+1) := mul_le_mul_of_nonneg_left (by linarith) hρ.le
    dsimp [k] at H
    nlinarith only [H,hρD]
  obtain ⟨F,hF,hFSep⟩ := separated_subsystem_of_net S ha hβ hβ₁ hρ hρ₁ hS hCover hDiam hSmall
    x hX hXSep
  let C : CodingData E m :=
    ⟨F,x₀,hx₀,hE,ρ,hρ.le,hρ₁,fun j=>⟨((mul_pos ha hρ).trans (hF j).1).le,(hF j).2.1⟩,D,hDiam⟩
  have hq : 0<a*ρ := mul_pos ha hρ
  have hq₁ : a*ρ<1 := (mul_le_mul_of_nonneg_right ha₁ hρ.le).trans_lt (by simpa using hρ₁)
  have hMa : 0<(m:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hm)
  have hCount' : (1:ℝ)≤(m:ℝ)*(2*(r:ℝ))^(d:ℝ) := by
    rw [←hmC,←ENNReal.ofReal_coe_nnreal,←ENNReal.ofReal_ofNat (n:=2),
      ←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),ENNReal.ofReal_rpow_of_nonneg (x:=2*(r:ℝ)) (p:=(d:ℝ)) (by positivity) d.2,
      ←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul hMa.le,←ENNReal.ofReal_one] at hCount
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hCount
  have hInv : (m:ℝ)⁻¹≤(a*ρ)^(s:ℝ) := by
    rw [←one_div]
    apply (div_le_iff₀ hMa).mpr
    have H : c*(r:ℝ)=a*ρ := by dsimp [c,ρ]; ring
    rw [H] at hPrice
    exact hCount'.trans (by simpa only [mul_comm (m:ℝ)] using mul_le_mul_of_nonneg_right hPrice hMa.le)
  refine ⟨m,hm,C,fun j=>hq.trans (hF j).1,?_⟩
  exact codedLaw_frostman C hq hq₁ (by exact_mod_cast (show 0<r/2 by positivity))
    (fun j=>(hF j).1.le) hFSep s hs hInv

theorem separated_subsystem_near_dimH (E : Set V) (hE : IsCompact E) (S : I→Similarity E)
    (x₀ : V) (hx₀ : x₀∈E) {a β D : ℝ} (ha : 0<a) (ha₁ : a≤1) (hβ : 0≤β) (hβ₁ : β<1)
    (hS : ∀ i,a≤(S i).ratio ∧ (S i).ratio≤β)
    (hCover : ∀ x∈E,∃ i y,y∈E ∧ (S i).map y=x)
    (hD : 0≤D) (hDiam : ∀ x∈E,∀ y∈E,dist x y≤D)
    (s : ℝ≥0) (hs : 0<s) (hDim : (s:ℝ≥0∞)<dimH E) :
    ∃ (m : ℕ) (hm : m≠0) (C : CodingData E m),
      letI : NeZero m := ⟨hm⟩
      let ν := codedLaw C
      (∀ j,0<(C.S j).ratio) ∧ ν E=1 ∧
        ν=∑ j : Fin m,symbol m {j} • ν.map (C.S j).map ∧
        ∀ B : Set V,0<ν B → (s:ℝ≥0∞)≤dimH B := by
  obtain ⟨m,hm,C,hpos,R,K,hR,hK,hKf,hAtom,hBall⟩:=separated_subsystem_with_frostman E hE S x₀ hx₀ ha ha₁ hβ hβ₁ hS hCover hD hDiam s hs hDim
  letI : NeZero m:=⟨hm⟩
  refine ⟨m,hm,C,hpos,codedLaw_carries C,codedLaw_selfsimilar C,?_⟩
  exact fun B hb=>lower_dimH_of_real_frostman _ B hb s hs hR hK hKf hAtom hBall

end MultiplicativeConvolutions.ApproximateBySeparatedSubsystem
