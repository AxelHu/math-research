import RealMultipliers.SlowRealization
import RealMultipliers.WeightedEndpoint

/-! The lower endpoint and its edit cost hold for every positive exponent.
The same cost estimate holds at each sufficiently large admissible length,
as well as when optimizing over all possible lengths. -/

noncomputable section
open Filter Topology
namespace RealMultipliers.Example.Slow

def ExactSwaps (r b c δ : ℝ) : Prop :=
  ∃ L U : ℝ, 0 < L ∧ 0 < U ∧ ∀ᶠ k : ℕ in atTop,
    (∃ s : ℕ, IsLeast {j : ℕ | ∃ n : ℕ, 0 < n ∧ Achieves r b c δ n k j} s ∧
      L/r^k ≤ s ∧ (s:ℝ) ≤ U/r^k) ∧
    ∀ n : ℕ, U*k/r^k ≤ n → ∃ s : ℕ, IsLeast {j : ℕ | Achieves r b c δ n k j} s ∧
      L/r^k ≤ s ∧ (s:ℝ) ≤ U/r^k

variable {r b c δ : ℝ} (A : Parameters r b c) (h : r ≤ (1-b)^2)
include A h

theorem endpoints (hδ : 0 < δ) :
    LowerEndpoint disk (system r b c) (-Real.log r) δ ∧ ExactSwaps r b c δ := by
  classical
  obtain ⟨U,hU,he⟩ := sharp A hδ
  have hc := cap A h
  constructor
  · apply (family A).lower_endpoint A.pos A.small hc hδ
    refine ⟨U,hU,?_⟩
    filter_upwards [he] with k hk
    obtain ⟨_,_,_,ht⟩ := hk
    exact fun n hn => (ht n hn).failure
  obtain ⟨L,hL,hn⟩ := (family A).weighted_necessary A.pos A.small hc hδ
  refine ⟨L,U,hL,hU,?_⟩
  filter_upwards [he,eventually_gt_atTop 0] with k hk hk'
  obtain ⟨s,_,hs,ht⟩ := hk
  have hr := A.pos
  have cost : ∀ n j : ℕ, 0 < n → Achieves r b c δ n k j → L/r^k ≤ j := by
    rintro n j hp ⟨u,v,hu,hv,hsw,hm,x,hx,y,hy,fx,fy,hd⟩
    exact (hn k hk' j _ _ (List.ne_nil_of_length_pos (by rwa [hu]))
      (List.ne_nil_of_length_pos (by rwa [hv])) hsw (fun w => (hm k le_rfl w).2)
      x hx y hy fx fy hd.le).2
  have pos : ∀ n : ℕ, U*k/r^k ≤ n → 0 < n := by
    intro n hn'
    exact_mod_cast (show (0:ℝ) < n from lt_of_lt_of_le (by positivity) hn')
  constructor
  · have hs' : ∃ n : ℕ, 0 < n ∧ Achieves r b c δ n k s :=
      ⟨_, pos _ (Nat.le_ceil _), ht _ (Nat.le_ceil _)⟩
    have hex : ∃ j : ℕ, ∃ n : ℕ, 0 < n ∧ Achieves r b c δ n k j := ⟨s,hs'⟩
    obtain ⟨n,hp,hg⟩ := Nat.find_spec hex
    exact ⟨Nat.find hex, ⟨Nat.find_spec hex, fun _ hj => Nat.find_min' hex hj⟩, cost _ _ hp hg,
      (Nat.cast_le.mpr (Nat.find_min' hex hs')).trans hs⟩
  · intro n hn'
    have hex : ∃ j : ℕ, Achieves r b c δ n k j := ⟨s,ht n hn'⟩
    exact ⟨Nat.find hex, ⟨Nat.find_spec hex, fun _ hj => Nat.find_min' hex hj⟩,
      cost _ _ (pos _ hn') (Nat.find_spec hex),
      (Nat.cast_le.mpr (Nat.find_min' hex (ht n hn'))).trans hs⟩

omit A h in
theorem exact_endpoints {α : ℝ} (hα : 0 < α) :
    let r := Real.exp (-α)
    let b := (1-r)/2
    let φ := system r b b
    Family disk φ ∧ AllReal disk φ ∧ ¬AffineCoordinate disk φ ∧
      LocalCap disk φ r ∧ Critical disk φ α ∧
      ∀ δ : ℝ, 0 < δ → LowerEndpoint disk φ α δ ∧ ExactSwaps r b b δ := by
  intro r b φ
  have hr : 0 < r := Real.exp_pos _
  have hs : r < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hα)
  have A : Parameters r b b :=
    ⟨hr,hs,by unfold b; linarith,by unfold b; linarith,
      by unfold b; linarith,by unfold b; linarith⟩
  have hb : r ≤ (1-b)^2 := by unfold b; nlinarith [sq_nonneg (1-r)]
  exact ⟨family A,real A,nonlinear A,cap A hb,by simpa [r] using critical A hb,
    fun _ hδ => by simpa [r] using endpoints A hb hδ⟩

end RealMultipliers.Example.Slow
