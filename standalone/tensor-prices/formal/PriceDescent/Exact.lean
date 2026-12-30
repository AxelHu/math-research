module

public import PriceDescent.Joint
public import PriceDescent.Placement

/-! The same two-color polynomial works at every order. Its joint
r-th difference retains the full representative degree n for 1 ≤ r ≤ d.
At every order r > d a complete projective list makes the difference local. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Polar

open Finset
variable {K : Type*} [Field K] [Fintype K] {I J : Type*} [Fintype I] [Fintype J]
variable {p a n d r : ℕ} [hp : Fact p.Prime] [CharP K p]

local notation "O" => WittVector p K

theorem joint_degree_all [DecidableEq I] (w : I → ℕ) (s : Finset I)
    (j : I) (hs : 1 < s.card) (hj : j ∉ s) (hwj : w j = 0)
    (hw : ∀ i, p ^ w i < Fintype.card K)
    (he : (∑ i ∈ s, p ^ w i) ≡ 1 [MOD Fintype.card K - 1])
    (hr : 0 < r) (hle : r ≤ Fintype.card I - s.card + 1)
    (c : J → I → K) (ψ : K →+ UnitAddCircle) (hψ : ψ ≠ 0) :
    ¬ ∃ g, Local (fun i => axes r (twoReadout (c i))) g ∧
      DegreeLT (Fintype.card I) (dd r (ψ ∘ colorValue p w)-g) := by
  have hs' : s.Nonempty := card_pos.mp (by omega)
  have hpow : Witt.ExponentsEq K (∑ i ∈ s, p ^ w i) (p ^ w j) := by
    rw [hwj,pow_zero]
    exact Witt.ExponentsEq.of_pos (sum_pos (fun _ _ => pow_pos hp.out.pos _) hs') one_pos he
  obtain ⟨a,b,ha,hu,hv⟩ := exchange_placement_le s j hs' hj hr hle
  let z := placed p K w a b {j} - placed p K w a b s
  have hz : z ∈ aug O (Fin r → (I → K) × (I → K)) ^ Fintype.card I :=
    Ideal.sub_mem _ (blockTable_mem _ _) (blockTable_mem _ _)
  refine joint_obstruction _ _ (Fintype.card_pos_iff.mpr ⟨j⟩) hz
    (fun i => placed_balanced w (c i) s j hs' hj hpow a b ha) ?_ ?_ ψ hψ
  · exact fun t => ⟨dilateRight t,colorValue_dilate w t,fun i => ⟨_,twoReadout_dilate (c i) t⟩⟩
  · unfold z
    rw [map_sub,polar_placed w a b {j} hu,polar_placed w a b s hv]
    exact colorTable_detect w s j hs hwj hw

/-- One polynomial simultaneously witnesses the entire degree plateau
for all nontrivial characters. Below the cutoff no list of linear rows
can lower the representative degree, even for the joint differences. -/
theorem color_plateau [NeZero a] (ha : Fintype.card K = p^a)
    (hd : 2 ≤ d) (hl : d < n) (hm : n ≡ d [MOD p-1]) (hu : n ≤ d + p^a - 1) :
    ∃ w : Fin n → ℕ, ∀ {J : Type*} [Fintype J] (c : J → Fin n → K)
      (ψ : K →+ UnitAddCircle), ψ ≠ 0 →
      DegreeLT (n+1) (ψ ∘ colorValue p w) ∧
      (¬ ∃ g, Local (fun j => twoReadout (c j)) g ∧ DegreeLT n ((ψ ∘ colorValue p w)-g)) ∧
      ∀ r : ℕ, 0 < r → DegreeLT (n+1) (dd r (ψ ∘ colorValue p w)) ∧
        (r ≤ d → ¬ ∃ g, Local (fun j => axes r (twoReadout (c j))) g ∧
          DegreeLT n (dd r (ψ ∘ colorValue p w)-g)) ∧
        (d < r → FullRows c → Local (fun j => axes r (twoReadout (c j)))
          (dd r (ψ ∘ colorValue p w))) := by
  obtain ⟨w,s,hw,hs,hq,hz,ht⟩ := color_weights hp.out.one_lt hd hl hm hu
  have hs' : (univ \ s).Nonempty := by
    rw [← card_pos,card_sdiff_of_subset (subset_univ s),card_univ,Fintype.card_fin,hs]
    omega
  obtain ⟨j,hj⟩ := hs'
  have hjs := (mem_sdiff.mp hj).2
  have he : (∑ i ∈ s, p ^ w i) ≡ 1 [MOD Fintype.card K - 1] := by
    rw [hq,ha]
    exact Nat.modEq_sub (Spectrum.power_pos hp.out.one_lt a).le
  have hr (i : Fin n) : p ^ w i < Fintype.card K := by
    rw [ha]
    exact Nat.pow_lt_pow_right hp.out.one_lt (hw i)
  refine ⟨w,?_⟩
  intro J _ c ψ hψ
  have hval := color_degree_all w s j (by omega) hjs (hz j hjs) hr he c ψ hψ
  rw [Fintype.card_fin] at hval
  refine ⟨hval.1,hval.2,fun r hr' => ⟨degree_dd hval.1,?_,?_⟩⟩
  · intro hle
    have hbound : r ≤ Fintype.card (Fin n) - s.card + 1 := by
      rw [Fintype.card_fin,hs]
      omega
    simpa only [Fintype.card_fin] using
      joint_degree_all w s j (by omega) hjs (hz j hjs) hr he hr' hbound c ψ hψ
  · intro hgt hc
    exact color_local ha w hw (by rw [ht,ha]; omega) c hc ψ

/-- Exact orders on a full projective list. No extra block is needed. -/
theorem color_exact [NeZero a] (ha : Fintype.card K = p^a)
    (hd : 2 ≤ d) (hl : d < n) (hm : n ≡ d [MOD p-1]) (hu : n ≤ d + p^a - 1)
    (c : J → Fin n → K) (hc : FullRows c) (ψ : K →+ UnitAddCircle) (hψ : ψ ≠ 0) :
    ∃ w : Fin n → ℕ,
      (¬ Local (fun j => axes d (twoReadout (c j))) (dd d (ψ ∘ colorValue p w))) ∧
      Local (fun j => axes (d+1) (twoReadout (c j))) (dd (d+1) (ψ ∘ colorValue p w)) ∧
      DegreeLT (n+1) (ψ ∘ colorValue p w) ∧
      ¬ ∃ g, Local (fun j => twoReadout (c j)) g ∧
        DegreeLT n ((ψ ∘ colorValue p w)-g) := by
  obtain ⟨w,hw⟩ := color_plateau ha hd hl hm hu
  obtain ⟨hf,hg,hs⟩ := hw c ψ hψ
  exact ⟨w,nonlocal_of_no_representative ((hs d (by omega)).2.1 le_rfl),
    (hs (d+1) (Nat.succ_pos d)).2.2 (Nat.lt_succ_self d) hc,hf,hg⟩

end PhasePrices.Polar
