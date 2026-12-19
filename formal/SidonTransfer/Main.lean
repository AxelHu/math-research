import SidonTransfer.Profile
import SidonTransfer.Infinite
import Mathlib.Data.Nat.Log

noncomputable section
open Filter Topology Finset
namespace SidonTransfer.Transfer
open Density
theorem weighted_profile {X S : Set ℤ} (hX : Sidon (fun a : X => a.1))
    (hpos : ∀ i ∈ S, 0 < i) (unbd : ∀ n : ℕ, ∃ b ∈ S, (n:ℤ) < b)
    {r : ℝ} (hr : 1 < r) :
    ∃ B : Set ℤ, B ⊆ S ∧ Sidon (fun b : B => b.1) ∧
      (∀ n : ℕ, ∃ b ∈ B, (n:ℤ) < b) ∧
      ∀ᶠ x : ℕ in atTop, ∀ y : ℕ, x ≤ y →
        Weights.w r (Nat.log 2 x+2)*ratio X y*(initial S x).card ≤
          1024*((initial B (8*x)).card:ℝ) := by
  classical
  have hl := ratio_limit (source_diff hX)
  let s (j : ℕ) := (shell S j).card
  let D (j : ℕ) := ratio X (Y X hl j)
  let w := Weights.w r
  obtain ⟨N,P,t,hp,hcount,hy⟩ := selected_pieces X S hX hl r hr
  obtain ⟨T,htS,hTs,hT⟩ := image_set hp hy
  obtain ⟨B,hTB,hBS,hsB,hub⟩ := infinite_continuation hTs htS hpos unbd
  obtain ⟨C,hC,hq⟩ := summed hX S hl hr N
  let J := {j | j ∈ Set.range (Separated.target s) ∧ N≤j ∧ (j+1)^6 ≤ s j}
  let q := quotaMass w D s J
  have hw (j) : 0 < w j := (Weights.normalized hr).1 j
  have hb := count_tends (fun i hi => hpos i (hBS hi)) hub
  have hb' := hb.eventually_ge_atTop ⌈C+32⌉₊
  refine ⟨B,hBS,hsB,hub,?_⟩
  filter_upwards [hb',Filter.eventually_ge_atTop 1] with x hxBig hx
  intro y hxy
  let n := Nat.log 2 x
  have hn : 2^n ≤ x := Nat.pow_log_le_self 2 (by omega)
  have hn' : x < 2^(n+1) := Nat.lt_pow_succ_log_self (by decide : 1<2) _
  have hsmall : 2^(n+2) ≤ 4*x := by rw [pow_add]; norm_num; omega
  have hlarge : 2^(n+3) ≤ 8*x := by rw [pow_add]; norm_num; omega
  have best := (peak_spec (ratio_nonneg X) hl x).2 y hxy
  have source : ratio X y ≤ 4*D (n+2) :=
    best.trans (peak_comparison X hl (by omega) (by positivity) hsmall)
  let M := (initial B (8*x)).card
  have incl : initial T (2^(n+3)) ⊆ initial B (8*x) := by
    intro a ha
    obtain ⟨lo,hi,mem⟩ := mem_prefix.mp ha
    exact mem_prefix.mpr ⟨lo,hi.trans (by exact_mod_cast hlarge),hTB mem⟩
  have b1 := (hT (n+3)).trans (card_le_card incl)
  rw [hcount] at b1
  have hqM : q (n+3) ≤ (M:ℝ)+1 := by
    have q1 : q (n+3) < (⌊q (n+3)⌋₊:ℝ)+1 := Nat.lt_floor_add_one _
    have q2 : ⌊q (n+3)⌋₊ ≤ M := b1
    have q2r : (⌊q (n+3)⌋₊:ℝ) ≤ (M:ℝ) := by exact_mod_cast q2
    linarith only [q1,q2r]
  have qs := hq n x hn'
  change w (n+2)*D (n+2)*(initial S x).card ≤ 4*(32*q (n+3)+C) at qs
  have hcM : C+32 ≤ (M:ℝ) := by
    apply (Nat.le_ceil _).trans
    have e : ⌈C+32⌉₊ ≤ M := hxBig.trans (card_le_card (initial_mono B (by omega)))
    exact_mod_cast e
  have hw0 := (hw (n+2)).le
  have cmp := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left source hw0)
    (Nat.cast_nonneg (α:=ℝ) (initial S x).card)
  have e : w (n+2)*(4*D (n+2))*(initial S x).card =
      4*(w (n+2)*D (n+2)*(initial S x).card) := by ring
  rw [e] at cmp
  change w (n+2)*ratio X y*(initial S x).card ≤ 1024*(M:ℝ)
  linarith only [cmp,qs,hqM,hcM,hC]


open Real Set in
/-- Compare shifted dyadic weights with the logarithmic factor in the paper.
The positive constant depends only on the exponent, not the two sets. -/
theorem compare_log {r : ℝ} (hr : 1 < r) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ x : ℝ in atTop, 0 < log x ∧ 0 < log (log x) ∧
      ∀ n : ℕ, (2:ℝ)^n ≤ x →
        c ≤ Weights.w r (n+2) * (log x * log (log x)^r) := by
  let K := 4 + 1/log 2
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hK : 0 < K := by dsimp [K]; positivity
  have L := Real.tendsto_log_atTop
  have LL := L.comp L
  refine ⟨Weights.c r/(K*(2:ℝ)^r),by have := Weights.c_pos r; positivity,?_⟩
  filter_upwards [L.eventually_gt_atTop 1, LL.eventually_gt_atTop (max 0 (log K))] with x hx hxx
  have hlx : 0 < log x := by linarith
  have hllx : 0 < log (log x) := lt_of_le_of_lt (le_max_left _ _) hxx
  refine ⟨hlx,hllx,fun n hn => ?_⟩
  have hnlog : (n:ℝ)*log 2 ≤ log x := by
    rw [←Real.log_pow]; exact log_le_log (by positivity) hn
  have hbase : (n:ℝ)+4 ≤ K*log x := by
    have h := (le_div_iff₀ h2).2 hnlog
    dsimp [K]; rw [add_mul,one_div_mul_eq_div]; linarith
  have hlog : log ((n:ℝ)+4) ≤ 2*log (log x) := by
    have h:= log_le_log (by positivity : 0 < (n:ℝ)+4) hbase
    rw [log_mul hK.ne' hlx.ne'] at h
    have h' : log K < log (log x) := lt_of_le_of_lt (le_max_right _ _) hxx
    linarith
  have h4 : 0 < log ((n:ℝ)+4) := log_pos (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have hp := rpow_le_rpow h4.le hlog (by linarith : 0 ≤ r)
  rw [mul_rpow (by norm_num) hllx.le] at hp
  have den : ((n:ℝ)+3) * (log ((n:ℝ)+4))^r ≤
      (K*(2:ℝ)^r) * (log x * log (log x)^r) := by
    calc _ ≤ (K*log x)*((2:ℝ)^r * (log (log x))^r) :=
            mul_le_mul (by linarith) hp (by positivity) (by positivity)
         _ = _ := by ring
  have e : Weights.w r (n+2) = Weights.c r/(((n:ℝ)+3)*log ((n:ℝ)+4)^r) := by
    simp only [Weights.w,Weights.raw,Nat.cast_add,Nat.cast_ofNat,mul_one_div]
    ring_nf
  rw [e,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
  have h := mul_le_mul_of_nonneg_left den (Weights.c_pos r).le
  linarith only [h]


def counting (A : Set ℤ) (x : ℝ) : ℕ := (initial A ⌊x⌋₊).card
def upperProfile (A : Set ℤ) (x : ℝ) : ℝ :=
  sSup ((fun y : ℝ => (counting A y:ℝ)/y) '' Set.Ici x)

/-- Theorem 1.1, with its supremum over all later **real** cutoffs, one
infinite Sidon set, and a constant depending only on ε. The source may even
be finite; the conclusion is then weak but still true. -/
theorem main_profile (ε : ℝ) (he : 0 < ε) :
    ∃ k : ℝ, 0 < k ∧ ∀ X S : Set ℤ, Sidon (fun a : X => a.1) →
      (∀ i ∈ S, 0 < i) → (∀ n : ℕ, ∃ s ∈ S, (n:ℤ) < s) →
      ∃ B : Set ℤ, B ⊆ S ∧ Sidon (fun b : B => b.1) ∧
        (∀ n : ℕ, ∃ b ∈ B, (n:ℤ) < b) ∧ ∀ᶠ x : ℝ in atTop,
          k * (counting S x:ℝ) * upperProfile X x /
            (Real.log x * (Real.log (Real.log x))^(1+ε)) ≤ (counting B (8*x):ℝ) := by
  let r := 1+ε
  have hr : 1 < r := by dsimp [r]; linarith
  obtain ⟨c,hc,hcL⟩ := compare_log hr
  refine ⟨c/1024,by positivity,fun X S hX hS hU => ?_⟩
  obtain ⟨B,Bsub,sB,uB,hB⟩ := weighted_profile hX hS hU hr
  refine ⟨B,Bsub,sB,uB,?_⟩
  filter_upwards [hcL,(tendsto_nat_floor_atTop (α:=ℝ)).eventually hB,
    Filter.eventually_ge_atTop (1:ℝ)] with x hx hbx hxl
  let m := ⌊x⌋₊
  let n := Nat.log 2 m
  let W := Weights.w r (n+2)
  let L := Real.log x * Real.log (Real.log x)^r
  let P := (counting S x:ℝ)
  let M := (counting B (8*x):ℝ)
  have P0 : 0 ≤ P := by dsimp [P]; positivity
  have M0 : 0 ≤ M := by dsimp [M]; positivity
  have L0 : 0 < L := mul_pos hx.1 (Real.rpow_pos_of_pos hx.2.1 _)
  have W0 : 0 < W := (Weights.normalized hr).1 _
  have xm : 1 ≤ m := (Nat.one_le_floor_iff x).2 hxl
  have x0 : 0 ≤ x := by linarith
  have dm : (2:ℝ)^n ≤ x := by
    have h : (2:ℝ)^n ≤ (m:ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : m≠0)
    exact h.trans (Nat.floor_le x0)
  have cL : c ≤ W*L := hx.2.2 n dm
  have hm8 : 8*m ≤ ⌊8*x⌋₊ := Nat.le_floor (by
    push_cast; gcongr; exact Nat.floor_le x0)
  have B8 : ((initial B (8*m)).card:ℝ) ≤ M := by
    dsimp [M,counting]; exact_mod_cast Finset.card_le_card (initial_mono B hm8)
  have vals (y : ℝ) (hxy : x≤y) : c*P*((counting X y:ℝ)/y) ≤ 1024*M*L := by
    let l := ⌊y⌋₊
    have ml : m ≤ l := Nat.floor_le_floor hxy
    have l0 : 0 < (l:ℝ) := by exact_mod_cast (show 0<l by omega)
    have yr : (counting X y:ℝ)/y ≤ ratio X l := by
      exact div_le_div_of_nonneg_left (by positivity) l0 (Nat.floor_le (x0.trans hxy))
    have v0 : 0 ≤ (counting X y:ℝ)/y := div_nonneg (by positivity) (x0.trans hxy)
    have g := hbx l ml
    change W*ratio X l*P ≤ 1024*((initial B (8*m)).card:ℝ) at g
    have a := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left yr W0.le) P0
    have b := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cL P0) v0
    have g' : W*((counting X y:ℝ)/y)*P ≤ 1024*M := (a.trans g).trans
      (mul_le_mul_of_nonneg_left B8 (by norm_num))
    calc
      _ ≤ W*L*P*((counting X y:ℝ)/y) := b
      _ = (W*((counting X y:ℝ)/y)*P)*L := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right g' L0.le
  have key : c*P*upperProfile X x ≤ 1024*M*L := by
    rcases P0.eq_or_lt with h|h
    · rw [←h]; simpa using mul_nonneg (mul_nonneg (by norm_num) M0) L0.le
    · have cp := mul_pos hc h
      have e : upperProfile X x ≤ (1024*M*L)/(c*P) := by
        apply csSup_le (s := (fun y : ℝ => (counting X y:ℝ)/y) '' Set.Ici x)
          ⟨_,x,Set.mem_Ici.mpr le_rfl,rfl⟩
        rintro _ ⟨y,hy,rfl⟩
        apply (le_div_iff₀ cp).2
        simpa [mul_comm] using vals y hy
      simpa [mul_comm] using (le_div_iff₀ cp).1 e
  change (c/1024)*P*upperProfile X x/L ≤ M
  apply (div_le_iff₀ L0).2
  linarith only [key]

end SidonTransfer.Transfer
