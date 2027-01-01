import Escape.Menu

/-! # Uniform late descent and equivalence to a finite logarithmic test -/

noncomputable section
open Filter Real Set
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Escape
open MeasureTheory FlagRecovery.Barrier RowWalk
open FlagRecovery.Barrier.Irreducible

section Late

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y : V}
    [FiniteDimensional ℝ V]
variable {L : Type*} [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]
    {p : Measure L} [IsProbabilityMeasure p]
    {T : L → Action V} {ε : ℝ}

def Trials (p : Measure L) (T : L → Action V) (M : ℝ) (l : ℕ) (η : ℝ) :=
  ∀ x : Sphere V, ∃ (n : ℕ) (w : Word L n),
    n ≤ l ∧ η ≤ weight p w ∧ score x (walk T w) < -2*M-1

theorem Monitor.late (h : Monitor p T ε) (hd : 1 < Module.finrank ℝ V) (he : 0 ≤ ε)
    {l : ℕ} {η : ℝ} (hu : η ≤ 1) (ht : Trials p T h.M l η)
    (x : Sphere V) (s j m : ℕ) (hm : j*l ≤ m) (B : Action V) :
    later (chain p T) (score x) (-1) m s B ≤ h.H x B + ε + (1-η)^j := by
  induction j generalizing B m with
  | zero =>
    rw [pow_zero]
    exact (later_le _ _ _ _ _ _).trans (le_add_of_nonneg_left (add_nonneg (h.nn _ _) he))
  | succ j ih =>
    have hq : 0 ≤ 1-η := sub_nonneg.mpr hu
    by_cases hh : h.M ≤ score x B
    · exact (later_le _ _ _ _ _ _).trans
        (((h.high x B hh).trans (le_add_of_nonneg_right he)).trans
          (le_add_of_nonneg_right (pow_nonneg hq _)))
    obtain ⟨n,w,hn,hw,hs⟩ := ht (next B x)
    have h₁ : score x (B.trans (walk T w)) + h.M ≤ -1 := by
      have h₂ : score x (B.trans (walk T w)) ≤
          score x B + score (next B x) (walk T w) := level_chain hd _ _ _
      linarith
    rw [Nat.succ_mul] at hm
    let k := m-n
    have hk : j*l ≤ k := by omega
    have hsplit : m = n + k := by omega
    rw [hsplit,later_add,pow_succ']
    exact one_good h x (pow_nonneg hq j) B w hw
      (h.safe hd _ _ h₁ k s) (ih k hk)

theorem late_window (hd : 1 < Module.finrank ℝ V) (hp : ∀ i, 0 < p.real {i})
    (hs : Strong (plain T)) (pr : RankOneLimit (plain T)) (u : Sphere V) :
    ∃ k : ℕ, 0 < k ∧ ∀ x : Sphere V, ∀ B : Action V, ∀ s : ℕ,
      later (chain p T) (score x) (score x B - 1) k s B ≤ 1/2 := by
  obtain ⟨h⟩ := monitor hd hp hs (by norm_num : (0:ℝ) < 1/8) u
  obtain ⟨l,η,hl,hη,hu,ht⟩ := menu hd hp hs pr (-2*h.M-1) u
  have htend := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hu) (sub_lt_self 1 hη)
  obtain ⟨j,hj,hj'⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (htend.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4)))).exists
  refine ⟨j*l,Nat.mul_pos hj hl,fun x B s ↦ ?_⟩
  apply (later_shift (p := p) (T := T) hd B x (u := -1)
    (show score x B + -1 ≤ score x B - 1 by linarith) (identity V) (j*l) s).trans
  apply (h.late hd (by norm_num) hu ht (next B x) s j _ le_rfl (identity V)).trans
  linarith [h.low (next B x)]

end Late

section Criterion

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y : V}
    [FiniteDimensional ℝ V]
variable {L : Type*} [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]
    {p : Measure L} [IsProbabilityMeasure p]
    {T : L → Action V} {ε : ℝ}

lemma some_unit (hd : 1 < Module.finrank ℝ V) : Nonempty (Sphere V) := by
  have h : Nontrivial V := (Module.finrank_pos_iff (R := ℝ) (M := V)).mp
    (zero_lt_one.trans hd)
  obtain ⟨x,hx⟩ := exists_ne (0:V)
  exact ⟨RowWalk.normalize x,normalized hx⟩

/-- The constants are independent of the initial vector and the number of blocks. -/
theorem negative_blocks (hd : 1 < Module.finrank ℝ V) (hp : ∀ i, 0 < p.real {i})
    (hs : Strong (plain T)) (pr : RankOneLimit (plain T)) :
    ∃ (k : ℕ) (M : ℝ), 0 < k ∧ 0 < M ∧ ∀ (x : Sphere V) (n : ℕ),
      mean p (fun w : Word L (n*k) ↦ score x (walk T w)) ≤ M - n/4 := by
  obtain ⟨u⟩ := some_unit hd
  obtain ⟨k,hk,hl⟩ := late_window hd hp hs pr u
  have hC := cap_positive T
  let ε := (1/4:ℝ) / (k * cap T)
  have he : 0 < ε := by unfold ε; positivity
  have hc : (k:ℝ)*cap T*ε ≤ 1/4 := by
    unfold ε
    exact (mul_div_cancel₀ (1/4) (by positivity : (k:ℝ)*cap T ≠ 0)).le
  obtain ⟨h⟩ := monitor hd hp hs he u
  refine ⟨k,h.M,hk,h.pos,fun x n ↦ ?_⟩
  have h₁ := negative (hl x) (rise hd T x) hC.le (identity V)
    ((level_start hd x).trans h.pos.le) n (h.maximum x (n*k)) hc
  rw [read_mean] at h₁
  exact h₁

theorem finite_test (hd : 1 < Module.finrank ℝ V) (hp : ∀ i, 0 < p.real {i})
    (hs : Strong (plain T)) (pr : RankOneLimit (plain T)) :
    ∃ l : ℕ, Nonempty (Test p T l) := by
  obtain ⟨k,M,hk,hM,h⟩ := negative_blocks hd hp hs pr
  obtain ⟨n,hn⟩ := exists_nat_gt (4*(M+1))
  have hn' : 0 < n := by exact_mod_cast (show (0:ℝ) < n by linarith)
  obtain ⟨u⟩ := some_unit hd
  let a := fun w : Word L (n*k) ↦ width (walk T w)
  refine ⟨n*k,⟨Nat.mul_pos hn' hk,a,fun w ↦ width_pos hd _ u,
    fun w ↦ width_major _,(mean p (fun w ↦ log (a w)) + 1)/2,?_,?_⟩⟩
  · intro y hy
    have hh := h ⟨y,hy⟩ n
    unfold score level at hh
    rw [mean_sub,mean_mul] at hh
    unfold a
    linarith
  · linarith

theorem criterion (hd : 1 < Module.finrank ℝ V) (hp : ∀ i, 0 < p.real {i})
    (hs : Strong (plain T)) :
    RankOneLimit (plain T) ↔ ∃ l : ℕ, Nonempty (Test p T l) := by
  refine ⟨finite_test hd hp hs,?_⟩
  rintro ⟨_,⟨h⟩⟩
  obtain ⟨x⟩ := some_unit hd
  exact h.rank_limit x.property

end Criterion

end Escape
end
