import RealMultipliers.Sharp
import RealMultipliers.ForcingWindow

/-! The least determining window differs from log n / α by a bounded
quantity for the explicit real family, uniformly over every large n. -/
noncomputable section
open Filter Topology
namespace RealMultipliers.Example
variable {r b c δ C α : ℝ} {n k : ℕ}

theorem Witness.failure (w : Witness r b c δ C k n) :
    ¬Determines disk (maps r b c) δ n k := by
  obtain ⟨u,v,_,hu,hv,_,_,hc,x,hx,y,hy,fx,fy,he⟩ := w
  intro h
  exact he.not_ge (h.2 u v hu hv (fun j _ hj b => (hc j hj b).2) x hx y hy fx fy)

theorem Sharp.lower_window (h : Sharp r b c) (hr : 0 < r) (hα : -Real.log r = α)
    (ha : 0 < α) (hδ : 0 < δ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n : ℕ in atTop, ∀ k,
      Determines disk (maps r b c) δ n k → Real.log n / α - B < k := by
  obtain ⟨L,hL,hg⟩ := h _ hδ
  obtain ⟨K,hK⟩ := eventually_atTop.mp hg
  refine ⟨|Real.log L| / α, by positivity, ?_⟩
  have ht : ∀ᶠ n : ℕ in atTop, L / r^K ≤ n :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [ht, eventually_gt_atTop 0] with n hn hn'
  intro k hk
  have he : K < k := lt_of_not_ge (fun hle => (hK K le_rfl n hn).failure (hk.mono hle))
  have hsize : (n : ℝ) < L / r^k :=
    lt_of_not_ge (fun hle => (hK k he.le n hle).failure hk)
  have hlog := Real.log_lt_log (by positivity) hsize
  rw [Real.log_div hL.ne' (pow_pos hr _).ne', Real.log_pow] at hlog
  rw [← sub_div, div_lt_iff₀ ha, ← hα]
  linarith [le_abs_self (Real.log L)]

def ExactWindow (r b c α δ : ℝ) : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop, ∃ k : ℕ,
    IsLeast {j : ℕ | Determines disk (maps r b c) δ n j} k ∧
      |(k:ℝ) - Real.log n / α| ≤ B

theorem Parameters.window (A : Parameters r b c) (hδ : 0 < δ) :
    ExactWindow r b c (-Real.log r) δ := by
  classical
  let α := -Real.log r
  have ha : 0 < α := A.critical.1
  obtain ⟨B,hB,hu⟩ := A.family.upper_window A.critical hδ
  obtain ⟨D,hD,hl⟩ := A.sharp.lower_window A.pos rfl ha hδ
  refine ⟨D+B+2, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop 0, hl] with n hn hn'
  let t := Real.log n / α + B
  have ht : 0 ≤ t := add_nonneg
    (div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n from hn))) ha.le) hB
  have htest := hu n hn (⌈t⌉₊+1) (Nat.succ_pos _)
    ((Nat.le_ceil t).trans (by simp))
  have h : ∃ k : ℕ, Determines disk (maps r b c) δ n k := ⟨_, htest⟩
  have hus : (Nat.find h : ℝ) ≤ ((⌈t⌉₊+1 : ℕ):ℝ) := by
    exact_mod_cast Nat.find_min' h htest
  have hl' := hn' _ (Nat.find_spec h)
  refine ⟨Nat.find h, ⟨Nat.find_spec h, fun _ hj => Nat.find_min' h hj⟩, ?_⟩
  have hc := Nat.ceil_lt_add_one ht
  rw [Nat.cast_add, Nat.cast_one] at hus
  unfold t α at hc hus
  rw [abs_le]
  constructor <;> linarith

end RealMultipliers.Example
