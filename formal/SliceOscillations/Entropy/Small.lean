import SliceOscillations.Entropy.Weights
import SliceOscillations.Entropy.Labels

/-! Uniform mean returns imply arbitrarily small exponential rates
for covers measured through a continuous finite view. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Entropy.Small

open Set Function Filter Topology Metric
open scoped NNReal ENNReal

open Dynamics

variable {X Q : Type*} [PseudoMetricSpace Q] {T : X → X} {F : Set X}
  {U : SetRel X X}

def view (T : X → X) (f : X → Q) (x : X) (i : ℕ) := f (T^[i] x)

def Returns (T : X → X) (F : Set X) (f : X → Q) : Prop :=
  ∀ ε > 0, ∃ k : ℕ, 0 < k ∧ ∀ᶠ n in atTop, ∀ x ∈ F,
    (∑ i ∈ Finset.range n, dist (view T f x i) (view T f x (i+k))) ≤ n * ε

theorem length {ρ : ℝ} (r : 0 < ρ) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, (k+1:ℝ) ≤ ρ*n/2 := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop ((k+1:ℝ)*2/ρ))] with n a
  have m := (div_le_iff₀ r).mp a
  linarith

theorem cover (a : MapsTo T F F) (e : F.Nonempty) {f : X → Q}
    (c : IsCompact (f '' F)) (r : Returns T F f) {δ : ℝ} (p : 0 < δ)
    (d : ∀ x y, dist (f x) (f y) < 3*δ → (x,y) ∈ U)
    {η : ℝ} (t : 0 < η) :
    ∀ᶠ n in atTop, ∃ s : Finset X, IsDynCoverOf T F U n s ∧ (s.card:ℝ) ≤ Real.exp (η*n) := by
  classical
  obtain ⟨B,h,g,m⟩ := Labels.finite c (e.image f) p
  letI : Fintype B := h.fintype
  obtain ⟨ρ,q,w⟩ := Weights.sparse B t
  obtain ⟨l,u,b⟩ := r (δ*ρ/2) (by positivity)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero u.ne'
  filter_upwards [b,length q k] with n v y
  let S := Finset.univ.filter (fun z : Fin n → Option B => Weights.score z ≤ ρ*n)
  let code := fun x => Coding.word g (view T f x) k n δ
  have mem (x : X) (z : x ∈ F) : code x ∈ S := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    unfold Weights.score code
    rw [Coding.sum_eq]
    exact Budget.rate _ _ _ p y (v x z)
  have inside (x : X) (z : x ∈ F) (i : ℕ) : view T f x i ∈ f '' F :=
    mem_image_of_mem f (a.iterate i z)
  have close (x : X) (z : x ∈ F) (y : X) (j : y ∈ F) (h : code x = code y)
      (i : ℕ) (t : i < n) : (T^[i] x,T^[i] y) ∈ U :=
    d _ _ (Coding.close p (fun u w => m _ (inside x z u) _ (inside y j w)) h i t)
  obtain ⟨s,b,g⟩ := Labels.cover e code S mem close
  refine ⟨s,b,(Nat.cast_le.mpr g).trans (w n S ?_)⟩
  exact fun _ z => (Finset.mem_filter.mp z).2

end SliceOscillations.Entropy.Small
