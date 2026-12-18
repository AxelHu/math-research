import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Sequences
import Mathlib.Tactic

/-! Return times for finitely many positive letter clocks and
arbitrary compact rotation groups. The paired rotation and bounded
fractional-part sequence avoids a choice of planar rotation blocks. -/
noncomputable section
namespace ConditionalPowers.CompactClockRecurrence
open Filter Set Topology

theorem compact_clock_recurrence {I : Type*} [Fintype I]
    {G : I→Type*} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
    [∀ i, IsTopologicalGroup (G i)] [∀ i, CompactSpace (G i)]
    [∀ i, FirstCountableTopology (G i)]
    (c : I→ℝ) (hc : ∀ i,0<c i) (g : ∀ i,G i) (N : ℕ)
    {ε : ℝ} (hε : 0<ε) (U : ∀ i,Set (G i)) (hU : ∀ i,U i ∈ 𝓝 1) :
    ∃ t : ℕ, N≤t ∧ ∃ m : I→ℕ, ∀ i,N≤m i ∧
      |(m i:ℝ)-(t:ℝ)*c i|<ε ∧ g i ^ m i ∈ U i := by
  classical
  let B := Icc (0:ℝ) 1
  letI : CompactSpace B := isCompact_iff_compactSpace.mp isCompact_Icc
  let q (n : ℕ) (i : I) : ℤ := ⌊(n:ℝ)*c i⌋
  let f (n : ℕ) (i : I) : B :=
    ⟨Int.fract ((n:ℝ)*c i),Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  let x (n : ℕ) : (I→B)×(∀ i,G i) := (f n,fun i=>g i ^ q n i)
  obtain ⟨y,_,φ,hφ,hlim⟩ := isCompact_univ.isSeqCompact
    (x:=x) (fun n=>Set.mem_univ _)
  have hD : Tendsto (fun n : ℕ=>n+n) atTop atTop :=
    tendsto_atTop_mono (fun n=>Nat.le_add_right n n) tendsto_id
  let t (n : ℕ) : ℕ := φ (n+n)-φ n
  have ht (n : ℕ) : n≤t n := by
    have H := hφ.add_le_nat n n
    dsimp only [t]
    omega
  let r (n : ℕ) (i : I) : ℤ := q (φ (n+n)) i-q (φ n) i
  have hr (n : ℕ) (i : I) : 0≤r n i := by
    apply sub_nonneg.mpr
    exact Int.floor_mono (mul_le_mul_of_nonneg_right
      (by exact_mod_cast hφ.monotone (Nat.le_add_right n n)) (hc i).le)
  have hcast (n : ℕ) (i : I) :
      ((r n i).toNat:ℝ)=(r n i:ℝ) := by
    rw [←Int.cast_natCast,Int.toNat_of_nonneg (hr n i)]
  have hfract (n : ℕ) (i : I) :
      ((r n i).toNat:ℝ)-(t n:ℝ)*c i=(f (φ n) i:ℝ)-(f (φ (n+n)) i:ℝ) := by
    rw [hcast,Int.cast_sub]
    have E : (t n:ℝ)=(φ (n+n):ℝ)-(φ n:ℝ) :=
      Nat.cast_sub (hφ.monotone (Nat.le_add_right n n))
    rw [E]
    have H₁ := Int.floor_add_fract ((φ n:ℝ)*c i)
    have H₂ := Int.floor_add_fract ((φ (n+n):ℝ)*c i)
    change (⌊(φ (n+n):ℝ)*c i⌋:ℝ)-(⌊(φ n:ℝ)*c i⌋:ℝ)-
      ((φ (n+n):ℝ)-(φ n:ℝ))*c i =
      Int.fract ((φ n:ℝ)*c i)-Int.fract ((φ (n+n):ℝ)*c i)
    rw [sub_mul]
    linarith only [H₁,H₂]
  have hF (i : I) : Tendsto (fun n=>(f (φ n) i:ℝ)) atTop (𝓝 (y.1 i:ℝ)) :=
    (((continuous_subtype_val : Continuous (fun z:B=>(z:ℝ))).comp
      (continuous_apply i : Continuous (fun z : I→B=>z i))).comp
        (continuous_fst : Continuous (Prod.fst : (I→B)×(∀ i,G i)→(I→B)))).continuousAt.tendsto.comp hlim
  have hFracLim (i : I) : Tendsto
      (fun n=>((r n i).toNat:ℝ)-(t n:ℝ)*c i) atTop (𝓝 0) := by
    simpa only [hfract,sub_self] using (hF i).sub ((hF i).comp hD)
  have hG (i : I) : Tendsto (fun n=>g i ^ q (φ n) i) atTop (𝓝 (y.2 i)) :=
    ((continuous_apply i).comp continuous_snd).continuousAt.tendsto.comp hlim
  have hGLim (i : I) : Tendsto (fun n=>g i ^ (r n i).toNat) atTop (𝓝 1) := by
    have H := ((hG i).comp hD).mul ((hG i).inv)
    have E (n : ℕ) : g i ^ q (φ (n+n)) i * (g i ^ q (φ n) i)⁻¹=g i ^ (r n i).toNat := by
      rw [←zpow_sub,←zpow_natCast,Int.toNat_of_nonneg (hr n i)]
    simpa only [Function.comp_apply,E,mul_inv_cancel] using H
  have hBig (i : I) : ∃ K : ℕ,(N:ℝ)+1≤(K:ℝ)*c i := by
    obtain ⟨K,hK⟩ := exists_nat_ge (((N:ℝ)+1)/c i)
    exact ⟨K,(div_le_iff₀ (hc i)).mp hK⟩
  choose K hK using hBig
  have ef (i : I) : ∀ᶠ n in atTop, |((r n i).toNat:ℝ)-(t n:ℝ)*c i|<ε :=
    ((hFracLim i).abs.eventually_lt_const (by simpa only [abs_zero] using hε))
  have eg (i : I) : ∀ᶠ n in atTop,g i ^ (r n i).toNat ∈ U i := (hGLim i) (hU i)
  have eK (i : I) : ∀ᶠ n in atTop,K i≤n := eventually_ge_atTop _
  have eN : ∀ᶠ n in atTop,N≤n := eventually_ge_atTop _
  have E : ∀ᶠ n in atTop,N≤n ∧ ∀ i, K i≤n ∧
      |((r n i).toNat:ℝ)-(t n:ℝ)*c i|<ε ∧ g i ^ (r n i).toNat ∈ U i :=
    eN.and (Filter.eventually_all.mpr fun i=>(eK i).and ((ef i).and (eg i)))
  obtain ⟨n,hn,hh⟩ := E.exists
  refine ⟨t n,hn.trans (ht n),fun i=>(r n i).toNat,fun i=>⟨?_ ,(hh i).2⟩⟩
  have H₀ : (K i:ℝ)≤(t n:ℝ) := by exact_mod_cast ((hh i).1.trans (ht n))
  have H₁ := (hK i).trans (mul_le_mul_of_nonneg_right H₀ (hc i).le)
  have H₂ := hfract n i
  have H₃ : (0:ℝ)≤(f (φ n) i:ℝ) := (f (φ n) i).2.1
  have H₄ : (f (φ (n+n)) i:ℝ)≤1 := (f (φ (n+n)) i).2.2
  exact_mod_cast (show (N:ℝ)≤((r n i).toNat:ℝ) by linarith only [H₁,H₂,H₃,H₄])

#print axioms compact_clock_recurrence
end ConditionalPowers.CompactClockRecurrence
