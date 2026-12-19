import SidonTransfer.Main
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! The set of attainable lower exponents in Corollary 1.2. All liminfs
below are at real cutoffs, as in the manuscript. -/
noncomputable section
open Filter Set Real Topology
namespace SidonTransfer.Exponents
open Density Transfer

def lower (A : Set ℤ) : ℝ := liminf (fun x : ℝ => log (counting A x) / log x) atTop

def unbounded (A : Set ℤ) : Prop := ∀ n : ℕ, ∃ z ∈ A, (n:ℤ) < z

def positiveSet (A : Set ℤ) : Prop := ∀ a ∈ A, 0 < a

lemma card_le (A : Set ℤ) {x : ℝ} (hx : 0 ≤ x) : (counting A x:ℝ) ≤ x := by
  refine le_trans ?_ (Nat.floor_le hx)
  norm_cast
  have h := Finset.card_le_card (s:=initial A ⌊x⌋₊)
    (t:=Finset.Icc (1:ℤ) (⌊x⌋₊:ℤ)) (fun i hi =>
      Finset.mem_Icc.mpr ⟨(mem_prefix.mp hi).1,(mem_prefix.mp hi).2.1⟩)
  simpa [counting] using h

lemma real_count_tends {A : Set ℤ} (hA : positiveSet A) (hU : unbounded A) :
    Tendsto (counting A) atTop atTop :=
  (count_tends hA hU).comp (tendsto_nat_floor_atTop (α:=ℝ))

lemma eventual_count_pos {A : Set ℤ} (hA : positiveSet A) (hU : unbounded A) :
    ∀ᶠ x : ℝ in atTop, 0 < (counting A x:ℝ) :=
  ((real_count_tends hA hU).eventually_gt_atTop 0).mono fun _ h => by exact_mod_cast h

lemma growth_bounds {A : Set ℤ} (hA : positiveSet A) (hU : unbounded A) :
    ∀ᶠ x : ℝ in atTop, 0 ≤ log (counting A x) / log x ∧ log (counting A x) / log x ≤ 1 := by
  filter_upwards [eventual_count_pos hA hU, eventually_gt_atTop (1:ℝ)] with x ha hx
  have hn : 0 < counting A x := by exact_mod_cast ha
  refine ⟨div_nonneg (log_nonneg (by exact_mod_cast (show 1 ≤ counting A x by omega)))
    (log_pos hx).le,?_⟩
  exact (div_le_iff₀ (log_pos hx)).2 (by simpa using log_le_log ha (card_le A (by linarith)))

lemma log_power_le {x n b : ℝ} (hx : 1 < x) (hn : 0 < n) :
    b ≤ log n / log x ↔ x ^ b ≤ n := by
  rw [le_div_iff₀ (log_pos hx), le_log_iff_exp_le hn, rpow_def_of_pos (by linarith : 0<x)]
  simp [mul_comm]

lemma lower_iff {A : Set ℤ} (hA : positiveSet A) (hU : unbounded A) (a : ℝ) :
    a ≤ lower A ↔ ∀ b < a, ∀ᶠ x : ℝ in atTop, x ^ b ≤ (counting A x:ℝ) := by
  have h := growth_bounds hA hU
  have up : atTop.IsBoundedUnder (· ≤ ·)
      (fun x : ℝ => log (counting A x) / log x) := ⟨1,h.mono fun _ hx => hx.2⟩
  have lo : atTop.IsBoundedUnder (· ≥ ·)
      (fun x : ℝ => log (counting A x) / log x) := ⟨0,h.mono fun _ hx => hx.1⟩
  rw [lower, le_liminf_iff' up.isCoboundedUnder_ge lo]
  refine ⟨fun H b hb => ?_,fun H b hb => ?_⟩
  · filter_upwards [H b hb, eventual_count_pos hA hU, eventually_gt_atTop (1:ℝ)] with x h₁ h₂ h₃
    exact (log_power_le h₃ h₂).1 h₁
  · filter_upwards [H b hb, eventual_count_pos hA hU, eventually_gt_atTop (1:ℝ)] with x h₁ h₂ h₃
    exact (log_power_le h₃ h₂).2 h₁

lemma lower_nonneg {A : Set ℤ} (hA : positiveSet A) (hU : unbounded A) : 0 ≤ lower A := by
  apply (lower_iff hA hU 0).2
  intro b hb
  filter_upwards [eventual_count_pos hA hU, eventually_gt_atTop (1:ℝ)] with x ha hx
  calc
    x^b ≤ x^(0:ℝ) := rpow_le_rpow_of_exponent_le hx.le hb.le
    _ ≤ (counting A x:ℝ) := by
      rw [rpow_zero]
      have h : counting A x ≠ 0 := by intro hz; simp [hz] at ha
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr h

lemma profile_ge (A : Set ℤ) {x : ℝ} (hx : 0 < x) :
    (counting A x:ℝ) / x ≤ upperProfile A x := by
  apply le_csSup
  · refine ⟨1,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    have hy' : 0 < y := hx.trans_le hy
    exact (div_le_iff₀ hy').2 (by simpa using card_le A hy'.le)
  · exact ⟨x,Set.mem_Ici.mpr le_rfl,rfl⟩

lemma negligible_log {a : ℝ} (ha : 0<a) :
    ∀ᶠ x : ℝ in atTop, 0 < log x * (log (log x))^(2:ℝ) ∧
      log x * (log (log x))^(2:ℝ) ≤ x ^ a := by
  have h := (isLittleO_log_rpow_atTop (r:=a/3) (by positivity)).eventuallyLE
  filter_upwards [h, tendsto_log_atTop.eventually_gt_atTop 1, eventually_gt_atTop (1:ℝ)] with x H hl hx
  have hl0 : 0 < log x := by linarith
  have hll0 : 0 < log (log x) := log_pos hl
  rw [Real.norm_eq_abs,Real.norm_eq_abs, abs_of_pos hl0, abs_of_nonneg (by positivity)] at H
  rw [rpow_two]
  refine ⟨by positivity,?_⟩
  calc
    log x * log (log x)^2 ≤ log x * log x ^ 2 := by
      have hlt := log_le_sub_one_of_pos hl0
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hll0.le (by linarith) 2) hl0.le
    _ = log x ^ 3 := by ring
    _ ≤ (x^(a/3))^3 := by gcongr
    _ = x^a := by
      rw [← rpow_mul_natCast (by linarith : 0≤x)]
      congr 1
      norm_num

/-- The dense-target premise (S(x)=x^{1-o(1)}), with the automatic
upper bound (S(x)le x) left implicit. -/
def nearFull (S : Set ℤ) : Prop :=
    ∀ a : ℝ, a<1 → ∀ᶠ x : ℝ in atTop, x^a ≤ (counting S x:ℝ)

theorem transfer_growth {A S : Set ℤ} {a : ℝ}
    (source : ∀ b<a, ∀ᶠ x : ℝ in atTop, x^b ≤ x*upperProfile A x)
    (hs : Good A) (hS : positiveSet S) (hUS : unbounded S) (hf : nearFull S) :
    ∃ B ⊆ S, unbounded B ∧ Good B ∧ a ≤ lower B := by
  obtain ⟨k,hk,H⟩ := main_profile 1 (by norm_num)
  obtain ⟨B,hBS,hgood,hUB,hprof⟩ := H A S ((good_iff _).1 hs) hS hUS
  refine ⟨B,hBS,hUB,(good_iff _).2 hgood,(lower_iff (fun z hz => hS z (hBS hz)) hUB _).2 ?_⟩
  intro b hb
  let d := (a-b)/4
  have hd : 0<d := by dsimp [d]; linarith
  have Ab := source (a-d) (by linarith)
  have Sb := hf (1-d) (by linarith)
  have absorb := (tendsto_rpow_atTop hd).eventually_ge_atTop ((8:ℝ)^b/k)
  have D : ∀ᶠ x : ℝ in atTop, (8*x)^b ≤ (counting B (8*x):ℝ) := by
    filter_upwards [Ab,Sb,hprof,negligible_log hd,absorb,eventually_gt_atTop (1:ℝ)] with x hA' hS' hp hL ha hx
    have hx0 : 0<x := by linarith
    have px := profile_ge A hx0
    norm_num at hp
    have pnon : 0 ≤ upperProfile A x := (div_nonneg (by positivity) hx0.le).trans px
    have hxpow : 0 < x^d := rpow_pos_of_pos hx0 _
    have hc : (8:ℝ)^b ≤ k*x^d := by
      have h := (div_le_iff₀ hk).1 ha
      linarith
    calc
      (8*x)^b = (8:ℝ)^b*x^b := mul_rpow (by norm_num) hx0.le
      _ ≤ (k*x^d)*x^b := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = k*x^(d+b) := by rw [rpow_add hx0]; ring
      _ = k*x^((1-d)+(a-d)-1-d) := by
        have he : d+b=(1-d)+(a-d)-1-d := by dsimp [d]; ring
        rw [he]
      _ = k*x^(1-d)*(x^(a-d)/x)/x^d := by
        rw [rpow_sub hx0, rpow_sub hx0, rpow_add hx0, rpow_one]; ring
      _ ≤ k*(counting S x:ℝ)*upperProfile A x/(log x * (log (log x))^(2:ℝ)) := by
        refine (div_le_div_of_nonneg_right ?_ hxpow.le).trans
          (div_le_div_of_nonneg_left (by positivity) hL.1 hL.2)
        have he := (div_le_iff₀ hx0).2 (by simpa only [mul_comm] using hA')
        exact mul_le_mul (mul_le_mul_of_nonneg_left hS' hk.le) he (by positivity) (by positivity)
      _ ≤ _ := by simpa only [rpow_two] using hp
  have e := ((tendsto_id.atTop_mul_const (show (0:ℝ)< (1/8) by norm_num))).eventually D
  filter_upwards [e] with x hx
  change (8*(x*(1/8)))^b ≤ (counting B (8*(x*(1/8))):ℝ) at hx
  rwa [show 8*(x*(1/8))=x by ring] at hx

theorem transfer_lower {A S : Set ℤ} (hA : positiveSet A) (hUA : unbounded A)
    (hs : Good A) (hS : positiveSet S) (hUS : unbounded S) (hf : nearFull S) :
    ∃ B ⊆ S, unbounded B ∧ Good B ∧ lower A ≤ lower B := by
  apply transfer_growth (A:=A) _ hs hS hUS hf
  intro b hb
  filter_upwards [(lower_iff hA hUA _).1 le_rfl b hb, eventually_gt_atTop (0:ℝ)] with x hx hx0
  have he := (div_le_iff₀ hx0).1 (profile_ge A hx0)
  exact hx.trans (by simpa only [mul_comm] using he)

open Classical in
private lemma initial_step (A : Set ℤ) (n : ℕ) :
    initial A (n+1) = if ((n:ℤ)+1) ∈ A then insert ((n:ℤ)+1) (initial A n) else initial A n := by
  classical
  split
  next h =>
    ext a
    simp only [mem_prefix,Finset.mem_insert,Nat.cast_add,Nat.cast_one]
    constructor
    · intro ha
      by_cases he : a = (n:ℤ)+1
      · exact Or.inl he
      · exact Or.inr ⟨ha.1, by omega,ha.2.2⟩
    · rintro (rfl|ha)
      · exact ⟨by omega,le_rfl,h⟩
      · exact ⟨ha.1,by omega,ha.2.2⟩
  next h =>
    ext a
    simp only [mem_prefix,Nat.cast_add,Nat.cast_one]
    constructor
    · intro ha
      have he : a ≠ (n:ℤ)+1 := fun eq => h (eq ▸ ha.2.2)
      exact ⟨ha.1,by omega,ha.2.2⟩
    · intro ha
      exact ⟨ha.1,by omega,ha.2.2⟩

/-- Keep the element of each rank precisely when the desired cumulative
count increases. The resulting count is exact, not just asymptotic. -/
theorem choose_counts (A : Set ℤ) (f : ℕ → ℕ) (fz : f 0=0)
    (fm : Monotone f) (fs : ∀ n, f (n+1) ≤ f n+1) :
    ∃ B ⊆ A, ∀ x : ℝ, counting B x = f (counting A x) := by
  classical
  let R (n : ℕ) := (initial A n).card
  let B : Set ℤ := {z | z ∈ A ∧ f (R (z.toNat-1)) < f (R z.toNat)}
  refine ⟨B,fun z hz => hz.1,?_⟩
  have he (n : ℕ) : (initial B n).card=f (R n) := by
    induction n with
    | zero =>
        have ez (X : Set ℤ) : initial X 0=∅ := by
          ext a; simp only [mem_prefix,Finset.notMem_empty,iff_false,Nat.cast_zero]
          omega
        simp [R,ez,fz]
    | succ n ih =>
        rw [initial_step B,show R (n+1) = (initial A (n+1)).card by rfl,initial_step A]
        have hn (X : Set ℤ) : ((n:ℤ)+1) ∉ initial X n := by
          simp only [mem_prefix]; omega
        have e : ((n:ℤ)+1).toNat=n+1 := by omega
        by_cases hA : ((n:ℤ)+1)∈A
        · have er : R (n+1) = R n+1 := by
            simp [R,initial_step,if_pos hA,Finset.card_insert_of_notMem (hn A)]
          have eb : ((n:ℤ)+1)∈B ↔ f (R n) < f (R n+1) := by
            change (((n:ℤ)+1) ∈ A ∧ f (R (((n:ℤ)+1).toNat-1)) < f (R ((n:ℤ)+1).toNat))
              ↔ _
            simp [e,hA,er]
          rw [if_pos hA,Finset.card_insert_of_notMem (hn A)]
          split
          next h =>
            rw [Finset.card_insert_of_notMem (hn B),ih]
            have := eb.mp h
            have := fs (R n)
            dsimp [R] at *
            omega
          next h =>
            rw [ih]
            have := fm (Nat.le_succ (R n))
            have := mt eb.mpr h
            dsimp [R] at *
            omega
        · have he : ((n:ℤ)+1)∉B := fun h => hA h.1
          simp [hA,he,ih,R]
  intro x; exact he ⌊x⌋₊

lemma unbounded_of_count {A : Set ℤ} (h : Tendsto (counting A) atTop atTop) : unbounded A := by
  intro n
  by_contra! hn
  obtain ⟨x,hx⟩ := Filter.eventually_atTop.1 (h.eventually_gt_atTop n)
  have hc : n < counting A (max x 0) := hx _ (le_max_left _ _)
  have he := Finset.card_le_card (s:= initial A ⌊max x (0:ℝ)⌋₊)
    (t := Finset.Icc (1:ℤ) (n:ℤ)) (fun i hi =>
      Finset.mem_Icc.mpr ⟨(mem_prefix.mp hi).1, hn i (mem_prefix.mp hi).2.2⟩)
  have hl : counting A (max x 0) ≤ n := by simpa [counting] using he
  omega

lemma pow_increases {p : ℝ} (hp : 0<p) (hp1 : p≤1) (n : ℕ) :
    ((n:ℝ)+1)^p ≤ (n:ℝ)^p + 1 := by
  rcases n.eq_zero_or_pos with rfl|hn
  · simp [zero_rpow hp.ne']
  have hn0 : 0<(n:ℝ) := by exact_mod_cast hn
  have hn1 : 1≤(n:ℝ) := by exact_mod_cast hn
  have hr : (n:ℝ)^p ≤ n := by simpa using rpow_le_rpow_of_exponent_le hn1 hp1
  have hdiv : (n:ℝ)^p * (p/(n:ℝ)) ≤ 1 := by
    rw [←mul_div_assoc,div_le_iff₀ hn0,one_mul]
    exact (mul_le_mul_of_nonneg_left hp1 (by positivity)).trans (by simpa using hr)
  calc
    ((n:ℝ)+1)^p = (n:ℝ)^p*(1+1/(n:ℝ))^p := by
      rw [←mul_rpow hn0.le (by positivity)]
      congr 1; field_simp
    _ ≤ (n:ℝ)^p*(1+p*(1/(n:ℝ))) :=
      mul_le_mul_of_nonneg_left (rpow_one_add_le_one_add_mul_self (by linarith [one_div_pos.mpr hn0])
        hp.le hp1) (by positivity)
    _ ≤ _ := by rw [mul_add,mul_one,←div_eq_mul_one_div]; linarith

lemma floor_pow_tends {p : ℝ} (hp : 0<p) :
    Tendsto (fun n : ℕ => ⌊(n:ℝ)^p⌋₊) atTop atTop :=
  (tendsto_nat_floor_atTop (α:=ℝ)).comp
    ((tendsto_rpow_atTop hp).comp (tendsto_natCast_atTop_atTop (R:=ℝ)))

lemma half_le_floor {y : ℝ} (hy : 2 ≤ y) : y/2 ≤ (⌊y⌋₊:ℝ) :=
  by linarith [Nat.lt_floor_add_one y]

theorem thin_power {A : Set ℤ} (hA : positiveSet A) (hU : unbounded A)
    {p : ℝ} (hp : 0<p) (hp1 : p≤1) :
    ∃ B ⊆ A, unbounded B ∧ lower B = p*lower A := by
  let f := fun n : ℕ => ⌊(n:ℝ)^p⌋₊
  have fz : f 0=0 := by simp [f,zero_rpow hp.ne']
  have fm : Monotone f := fun n m h =>
    Nat.floor_le_floor (rpow_le_rpow (by positivity) (by exact_mod_cast h) hp.le)
  have fs (n : ℕ) : f (n+1) ≤ f n+1 := by
    have e : ⌊(n:ℝ)^p + 1⌋₊ = f n+1 := by
      simpa [f] using Nat.floor_add_natCast (show 0≤(n:ℝ)^p by positivity) 1
    rw [←e]; apply Nat.floor_le_floor
    simpa [f] using pow_increases hp hp1 n
  obtain ⟨B,hBA,hB⟩ := choose_counts A f fz fm fs
  have hu := unbounded_of_count (Tendsto.congr (fun x => (hB x).symm)
    ((floor_pow_tends hp).comp (real_count_tends hA hU)))
  have hBp : positiveSet B := fun n hn => hA n (hBA hn)
  refine ⟨B,hBA,hu,le_antisymm ?_ ((lower_iff hBp hu _).2 ?_)⟩
  · by_contra! H
    obtain ⟨b,hb,hb'⟩ := exists_between H
    have en := (lower_iff hBp hu _).1 le_rfl b hb'
    have ea : b/p ≤ lower A := (lower_iff hA hU _).2 (by
      intro c hc
      filter_upwards [en,eventually_gt_atTop (1:ℝ)] with x hex hx
      have hx0 : 0≤x := by linarith
      apply (rpow_le_rpow_iff (by positivity) (by positivity) hp).1
      rw [← rpow_mul hx0]
      have he : c*p ≤ b := by have := (lt_div_iff₀ hp).1 hc; linarith
      have hfloor := Nat.floor_le (show 0 ≤ (counting A x:ℝ)^p by positivity)
      rw [hB] at hex
      exact (rpow_le_rpow_of_exponent_le hx.le he).trans (hex.trans hfloor))
    exact (not_le_of_gt hb) (by linarith [(div_le_iff₀ hp).1 ea])
  · intro b hb
    obtain ⟨c,hc,hc'⟩ := exists_between ((div_lt_iff₀ hp).2 (by linarith : b < lower A*p))
    have en := (lower_iff hA hU _).1 le_rfl c hc'
    have d : 0 < c*p-b := by have := (div_lt_iff₀ hp).1 hc; linarith
    have big := ((tendsto_rpow_atTop hp).comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp
      (real_count_tends hA hU))).eventually_ge_atTop (2:ℝ)
    filter_upwards [en, big, (tendsto_rpow_atTop d).eventually_ge_atTop 2, eventually_gt_atTop (1:ℝ)]
      with x hex H hh hx
    have hx0 : 0<x := by linarith
    rw [hB]
    change 2 ≤ (counting A x:ℝ)^p at H
    apply le_trans _ (half_le_floor H)
    have e : 2*x^b ≤ x^(c*p) := calc
      _ ≤ x^(c*p-b)*x^b := mul_le_mul_of_nonneg_right hh (by positivity)
      _ = _ := by rw [←rpow_add hx0]; congr 1; ring
    have e' : x^(c*p) ≤ (counting A x:ℝ)^p := by
      rw [rpow_mul hx0.le]
      exact rpow_le_rpow (by positivity) hex hp.le
    linarith


theorem thin_zero {A : Set ℤ} (hA : positiveSet A) (hU : unbounded A) :
    ∃ B ⊆ A, unbounded B ∧ lower B = 0 := by
  let f (n : ℕ) := Nat.log 2 (n+1)
  have fz : f 0=0 := by simp [f]
  have fm : Monotone f := fun _ _ h => Nat.log_mono_right (by omega)
  have fs (n : ℕ) : f (n+1) ≤ f n+1 := by
    have h := Nat.log_mono_right (b:=2) (show n+1+1≤(n+1)*2 by omega)
    rwa [Nat.log_mul_base (by decide) (by omega)] at h
  obtain ⟨B,hBA,hB⟩ := choose_counts A f fz fm fs
  have ft : Tendsto f atTop atTop := by
    refine tendsto_atTop.2 fun t => Filter.eventually_atTop.2 ⟨2^t,?_⟩
    intro n hn
    exact (Nat.log_pow (b:=2) (by decide) t).symm.le.trans (Nat.log_mono_right (by omega))
  have hu := unbounded_of_count (Tendsto.congr (fun x => (hB x).symm) (ft.comp (real_count_tends hA hU)))
  have hBp : positiveSet B := fun n hn => hA n (hBA hn)
  refine ⟨B,hBA,hu,le_antisymm ?_ (lower_nonneg hBp hu)⟩
  by_contra! H
  obtain ⟨b,hb,hb'⟩ := exists_between H
  have h := (lower_iff hBp hu _).1 le_rfl b hb'
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  have hbound : ∀ᶠ x : ℝ in atTop, (counting B x:ℝ) ≤ log (2*x)/log 2 := by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    have hu := Nat.pow_log_le_self 2 (by omega : counting A x+1 ≠ 0)
    have e : (2:ℝ)^(f (counting A x)) ≤ 2*x := by
      have e' : (2:ℝ)^(f (counting A x)) ≤ (counting A x:ℝ)+1 := by exact_mod_cast hu
      linarith [card_le A (show 0≤x by linarith)]
    have hl := log_le_log (by positivity) e
    rw [log_pow,←hB x] at hl; exact (le_div_iff₀ hlog2).2 hl
  have small := (isLittleO_log_rpow_atTop (r:=b) hb).def
    (show 0 < log 2/(2*(2:ℝ)^b) by positivity)
  have scale := (tendsto_id.const_mul_atTop (show (0:ℝ)<2 by norm_num)).eventually small
  have hn := (h.and ((hbound.and scale).and (eventually_gt_atTop (1:ℝ)))).exists
  obtain ⟨x,hx,⟨hp,hs⟩,hx1⟩ := hn
  change ‖log (2*x)‖ ≤ log 2 / (2*(2:ℝ)^b) * ‖(2*x)^b‖ at hs
  rw [Real.norm_eq_abs,Real.norm_eq_abs, abs_of_nonneg (log_nonneg (by linarith)),
    abs_of_nonneg (by positivity), mul_rpow (by norm_num : (0:ℝ)≤2) (by linarith)] at hs
  have he : log 2 / (2*(2:ℝ)^b) * ((2:ℝ)^b*x^b) = (x^b/2)*log 2 := by
    have ne : (2:ℝ)^b ≠ 0 := by positivity
    field_simp
  rw [he] at hs
  have cap := (div_le_iff₀ hlog2).2 hs
  have hh := hx.trans (hp.trans cap)
  linarith [rpow_pos_of_pos (show 0<x by linarith) b]

def attained (S : Set ℤ) : Set ℝ :=
  {a | ∃ B ⊆ S, positiveSet B ∧ unbounded B ∧ Good B ∧ lower B=a}

/-- Equality of the actual sets of attained lower exponents, not merely
their suprema. -/
theorem attained_eq {S : Set ℤ} (hS : positiveSet S) (hUS : unbounded S) (hf : nearFull S) :
    attained S = attained {z | 0<z} := by
  apply Subset.antisymm
  · rintro a ⟨A,_,ha,hu,hs,he⟩
    exact ⟨A,ha,ha,hu,hs,he⟩
  · rintro a ⟨A,_,ha,hu,hs,rfl⟩
    obtain ⟨B,hBS,huB,hsB,hAB⟩ := transfer_lower ha hu hs hS hUS hf
    have hBp : positiveSet B := fun z hz => hS z (hBS hz)
    have h0 := lower_nonneg ha hu
    by_cases hh : lower A=0
    · obtain ⟨C,hCB,huC,he⟩ := thin_zero hBp huB
      exact ⟨C,hCB.trans hBS,fun z hz => hBp z (hCB hz),huC,
        fun a ma b mb c mc d md => hsB a (hCB ma) b (hCB mb) c (hCB mc) d (hCB md),
        he.trans hh.symm⟩
    · have hA0 := lt_of_le_of_ne h0 (Ne.symm hh)
      have hB0 := hA0.trans_le hAB
      obtain ⟨C,hCB,huC,he⟩ := thin_power hBp huB (div_pos hA0 hB0)
        ((div_le_iff₀ hB0).2 (by simpa using hAB))
      refine ⟨C,hCB.trans hBS,fun z hz => hBp z (hCB hz),huC,
        fun a ma b mb c mc d md => hsB a (hCB ma) b (hCB mb) c (hCB mc) d (hCB md),?_⟩
      rwa [div_mul_cancel₀ _ hB0.ne'] at he

lemma unbounded_of_nearFull {S : Set ℤ} (h : nearFull S) : unbounded S := by
  apply unbounded_of_count
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [h (1/2) (by norm_num), (tendsto_rpow_atTop
    (show (0:ℝ)<1/2 by norm_num)).eventually_ge_atTop (n:ℝ)] with x h₁ h₂
  exact_mod_cast h₂.trans h₁

/-- Erdős #39's endpoint is attainable in all positive integers if and
only if it is attainable in any specified nearly full target. -/
theorem half_attainment {S : Set ℤ} (hS : positiveSet S) (hf : nearFull S) :
    (1/2:ℝ) ∈ attained S ↔ (1/2:ℝ) ∈ attained {z | 0<z} := by
  rw [attained_eq hS (unbounded_of_nearFull hf) hf]


/-- The elementary difference bound makes one half the endpoint. -/
theorem half_upper {A : Set ℤ} (hA : positiveSet A) (hU : unbounded A) (hs : Good A) :
    lower A ≤ 1/2 := by
  by_contra! h
  obtain ⟨b,hb,hb'⟩ := exists_between h
  have d : 0 < b-1/2 := by linarith
  have hA' := (lower_iff hA hU _).1 le_rfl b hb'
  have hn := ((tendsto_rpow_atTop d).eventually_gt_atTop 2).and
    (hA'.and (eventually_ge_atTop (1:ℝ)))
  obtain ⟨x,hx,het,hx'⟩ := hn.exists
  let n := ⌊x⌋₊
  let m := counting A x
  have hD := diff_bound hs n
  change m*m-m ≤ 2*n+1 at hD
  have npos : 1≤n := (Nat.one_le_floor_iff x).2 hx'
  have mn : m≤n := by
    have e := Finset.card_le_card (s:=initial A n) (t:=Finset.Icc (1:ℤ) n) (fun i hi =>
      Finset.mem_Icc.mpr ⟨(mem_prefix.mp hi).1,(mem_prefix.mp hi).2.1⟩)
    simpa [m,n,counting] using e
  have mb : m*m ≤ 4*n := by omega
  have mbR : (m:ℝ)*(m:ℝ)≤4*(n:ℝ) := by exact_mod_cast mb
  have xb : (m:ℝ)^2≤4*x := by
    have hnx := Nat.floor_le (show 0≤x by linarith)
    dsimp [n] at mbR
    nlinarith
  have hU' : 2*x^(1/2:ℝ) < (m:ℝ) := calc
    _ < x^(b-1/2)*x^(1/2:ℝ) :=
      mul_lt_mul_of_pos_right hx (rpow_pos_of_pos (by linarith) _)
    _ = x^b := by rw [←rpow_add (by linarith : 0<x)]; congr 1; ring
    _ ≤ _ := het
  have href : (2*x^(1/2:ℝ))^2 = 4*x := by
    rw [mul_pow,←rpow_mul_natCast (show 0≤x by linarith)]
    norm_num
  have bad := (sq_lt_sq₀ (show 0≤2*x^(1/2:ℝ) by positivity)
    (show 0≤(m:ℝ) by positivity)).2 hU'
  linarith [href]

end SidonTransfer.Exponents
