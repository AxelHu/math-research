import CutOverlaps.HistoryInterpolationDifference

/-! Uniform finite sampling after a long common suffix. The number
of nodes is chosen before their positions. The Lipschitz constant,
in contrast, may depend on those fixed positions. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.History.Cylinder
open Jet Scaled
open Phase (period period_pos)
open DistinctPressure Pressure Pressure.Interval PacketGain
local notation "seg" => Icc (0:ℝ) 1
variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {d n m : ℕ} {x y r K M H : ℝ} {f g h : ℝ → ℝ}

theorem interpolation (G : Generators σ) (hol : ∀ i, AnalyticOnNhd ℝ (G.map i) seg)
    (C : ℕ) :
    ∃ d : ℕ, 1 ≤ d ∧ ∀ z : Fin d → ℝ, Function.Injective z → (∀ i, z i ∈ seg) →
      ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ m : ℕ in atTop,
        ∀ U V B : Piece G, m ≤ B.length → ∀ r : ℝ, period (C*m) ≤ r →
        let F := fun x => line (U.join B) x - line (V.join B) x
        (∀ i, |F (z i)| ≤ r) →
        (∀ x ∈ seg, |F x| ≤ K*r) ∧
          (∀ x ∈ seg, ∀ y ∈ seg, |F x-F y| ≤ K*r*|x-y|) := by
  obtain ⟨n,_,decay⟩ := Jet.exponent G.family.hi_nonneg G.hi_lt (C+1)
  obtain ⟨M,p,all⟩ := differences G hol n
  refine ⟨n+2,by omega,?_⟩
  intro z inj loc
  obtain ⟨K,large,node⟩ := nodes G hol z inj loc
  refine ⟨factor (n+2) K,factor_big _ large,?_⟩
  filter_upwards [Jet.absorb (Nat.lt_succ_self C) M] with m small
  intro U V B len r big F seen
  obtain ⟨f,eq,an,bd⟩ := all U V
  have same : EqOn F (f ∘ line B) seg := by
    intro t ht
    unfold F
    rw [line_join _ _ ht,line_join _ _ ht]
    exact eq (line_maps B ht)
  have hit (i) : |f (line B (z i))| ≤ r :=
    (congrArg abs (same (loc i))).symm.trans_le (seen i)
  have cost : M*(G.hi^B.length)^(n+1) ≤ r := by
    refine le_trans ?_ (small.trans big)
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (decay m)) p
    rw [←pow_mul,Nat.mul_comm B.length]
    exact pow_le_pow_of_le_one G.family.hi_nonneg G.hi_lt.le
      (Nat.mul_le_mul (Nat.le_succ n) len)
  have p0 := (period_pos _).le.trans big
  have bound := (sample (node B) rfl p0 hit (residual an bd B p0 cost)).congr same
  exact ⟨bound.value,bound.change⟩

end CutOverlaps.History.Cylinder
