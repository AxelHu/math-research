import RealMultipliers.ExactWindow

/-! The least number of adjacent transpositions, with no restriction on
the length of the two words. Both ordinary and cyclic counts are matched. -/

noncomputable section
open Filter Topology
namespace RealMultipliers.Example
open Letter Blocks

def Achievable (r b c δ : ℝ) (k s : ℕ) : Prop :=
  ∃ u v : List Letter, u ≠ [] ∧ v ≠ [] ∧ Swaps s u v ∧
    (∀ j ≤ k, ∀ w : List Letter,
      (ordinary j u).count w = (ordinary j v).count w ∧
      (cyclic j u).count w = (cyclic j v).count w) ∧
    ∃ x ∈ disk, ∃ y ∈ disk, word (maps r b c) u x = x ∧ word (maps r b c) v y = y ∧
      δ < ‖deriv (word (maps r b c) u) x / deriv (word (maps r b c) v) y - 1‖

def ExactSwaps (r b c δ : ℝ) : Prop :=
  ∃ L U : ℝ, 0 < L ∧ 0 < U ∧ ∀ᶠ k : ℕ in atTop, ∃ s : ℕ,
    IsLeast {j : ℕ | Achievable r b c δ k j} s ∧
      L / (k*r^k) ≤ s ∧ (s:ℝ) ≤ U / (k*r^k)

variable {r b c δ : ℝ}

theorem Parameters.transpositions (A : Parameters r b c) (hδ : 0 < δ) :
    ExactSwaps r b c δ := by
  classical
  obtain ⟨U,hU,he⟩ := A.sharp _ hδ
  obtain ⟨L,hL,hn⟩ := A.family.necessary A.critical hδ
  refine ⟨L,U,hL,hU,?_⟩
  filter_upwards [he, eventually_gt_atTop 0] with k hk hk'
  obtain ⟨n,h⟩ := exists_nat_gt (U/r^k)
  have hpos : 0 < n := by
    have hr := A.pos
    exact_mod_cast (show (0:ℝ) < n from lt_trans (by positivity) h)
  obtain ⟨u,v,s,hu,hv,hsw,hcost,hrest⟩ := hk n h.le
  have hs : Achievable r b c δ k s :=
    ⟨u,v,List.ne_nil_of_length_pos (by rwa [hu]), List.ne_nil_of_length_pos (by rwa [hv]),
      hsw, hrest⟩
  have hex : ∃ m : ℕ, Achievable r b c δ k m := ⟨s, hs⟩
  refine ⟨Nat.find hex, ⟨Nat.find_spec hex, fun _ hj => Nat.find_min' hex hj⟩,
    ?_, (Nat.cast_le.mpr (Nat.find_min' hex hs)).trans hcost⟩
  obtain ⟨w,z,hw,hz,hp,hc,x,hx,y,hy,fx,fy,hd⟩ := Nat.find_spec hex
  have hmin := (hn k hk' _ _ _ hw hz hp (fun b => (hc k le_rfl b).2)
    x hx y hy fx fy hd.le).2
  rw [neg_mul, Real.exp_neg, mul_comm (Real.log r), Real.exp_nat_mul, Real.exp_log A.pos] at hmin
  convert hmin using 1
  ring

theorem exact_endpoints {α : ℝ} (hα : 0 < α) :
    let r := Real.exp (-α)
    ∃ b c : ℝ, Family disk (maps r b c) ∧ AllReal disk (maps r b c) ∧
      ¬AffineCoordinate disk (maps r b c) ∧ Critical disk (maps r b c) α ∧
      Sharp r b c ∧ ∀ δ : ℝ, 0 < δ →
        ExactWindow r b c α δ ∧ ExactSwaps r b c δ := by
  obtain ⟨b,c,A,hf,ha,hn,_,hc,hs⟩ := sharp_at_every_exponent hα
  refine ⟨b,c,hf,ha,hn,hc,hs,fun _ hδ => ⟨?_,A.transpositions hδ⟩⟩
  simpa using A.window hδ

end RealMultipliers.Example
