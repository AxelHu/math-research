import SliceWindows.Schedule
import SliceWindows.Tail

/-!
# The upper deviation for all admissible windows

For each accuracy the projection law can be split into its own countable
collection of finite pieces.  The tests and their constants may vary between
pieces.  The spatial and chain-rule hypotheses are only almost sure.
-/

open Finset Filter Topology MeasureTheory

noncomputable section

namespace SliceWindows

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {X : Ω → Readout} {b : ℕ → ℕ} {t β ε : ℝ}

/-- Countable changes of law at each accuracy. -/
def Covered (μ : Measure Ω) (P : Measure Ω → Prop) : Prop :=
  ∃ ν : ℕ → Measure Ω, μ ≪ Measure.sum ν ∧ ∀ m, P (ν m)

theorem Covered.ae {P : Measure Ω → Prop} {q : Ω → Prop}
    (h : Covered μ P) (hp : ∀ ν, P ν → ∀ᵐ z ∂ν, q z) :
    ∀ᵐ z ∂μ, q z := by
  obtain ⟨ν,hν,hP⟩ := h
  exact hν.ae_le (Measure.ae_sum_iff.2 fun m => hp _ (hP m))

def CostInput (μ : Measure Ω) (X : Ω → Readout) (t β : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ ε : ℝ, 0 < ε ∧ ε ≤ η ∧
    Covered μ (fun ν => MeanCost ν X t β ε)

def TestInput (μ : Measure Ω) (X : Ω → Readout) (t β : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ ε : ℝ, 0 < ε ∧ ε ≤ η ∧
    Covered μ (fun ν => IsFiniteMeasure ν ∧ ∃ a C r : ℝ, TestBounds ν X t β ε a C r)

theorem TestInput.toCost (h : TestInput μ X t β) (hβ : 0 ≤ β) :
    CostInput μ X t β := by
  intro η hη
  obtain ⟨e,he,he',ν,hν,hT⟩ := h η hη
  refine ⟨e,he,he',ν,hν,?_⟩
  intro m
  obtain ⟨hfin,_,_,_,h⟩ := hT m
  exact h.meanCost hβ

def Ready (x : Readout) (t : ℝ) : Prop :=
  x.Compatible ∧ Spatial x.source t

def futureUpper (x : Readout) (c : ℝ) (n l : ℕ) : ℝ :=
  upperCost (x.post n) c n l

def futureAbs (x : Readout) (c : ℝ) (n l : ℕ) : ℝ :=
  absCost (x.post n) c n l

lemma MeanCost.ae_small (hc : MeanCost μ X t β ε) (hb : Admissible b)
    (he : 0 < ε) (hβ : 0 ≤ β) :
    ∀ᵐ z ∂μ, ∀ᶠ j : ℕ in atTop, ∀ n : ℕ, 2^j ≤ n → n < 2^(j+1) →
      ∀ l : ℕ, 1 ≤ l → b j ≤ l → (∑ i ∈ starts n l, (X z).cost t β ε i l) ≤ ε*n := by
  obtain ⟨a,ha,C,hm⟩ := hc
  have hn : ∀ i l z, 0 ≤ meter X t β ε i l z := by
    intro i l z
    unfold meter
    split
    · exact le_rfl
    · exact (X z).cost_nonneg t ε hβ i l
  filter_upwards [hb.ae_uniform (fun i l => (hm i l).1) hn ha
    (fun i l => (hm i l).2)] with z hz
  obtain ⟨J,hJ⟩ := hz ε he
  filter_upwards [eventually_ge_atTop J] with j hj n hn hn' l hl hbl
  have hp : 0 < n := lt_of_lt_of_le (by positivity) hn
  have h := (div_lt_iff₀ (show (0:ℝ) < n by positivity)).1
    (hJ j hj n hn hn' l hbl _ (starts_subset hl))
  simpa only [meter,show l ≠ 0 by omega,↓reduceIte] using h.le

lemma Covered.ae_upper_at (hc : Covered μ (fun ν => MeanCost ν X t β ε))
    (hb : Admissible b) (ht : 0 ≤ t) (hβ : 0 ≤ β) (hβ' : β ≤ 1)
    (he : 0 < ε) (he' : ε ≤ 1) (hr : ∀ᵐ z ∂μ, Ready (X z) t) :
    ∀ᵐ z ∂μ, AtCost b (futureUpper (X z) (t-β)) (11*ε) := by
  have h := hc.ae (fun _ hm => MeanCost.ae_small hm hb he hβ)
  filter_upwards [hr,h] with z hz hcost
  obtain ⟨m,hm,hsp⟩ := hz.2.long (show 0 < ε^2 by positivity)
  have hg := (tendsto_natCast_atTop_atTop.comp hb.grows).eventually
    (eventually_ge_atTop (t*m/ε))
  filter_upwards [hcost,epoch_eventually hsp,hb.grows.eventually
    (eventually_ge_atTop m),hg] with j hj hs hjm hjt n hn hn' l hl hbl _
  have hml := hjm.trans hbl
  have hcut : t*m ≤ ε*l := by
    have hh : t*m/ε ≤ (b j:ℝ) := hjt
    rw [mul_comm ε]
    exact (div_le_iff₀ he).1 (hh.trans (by exact_mod_cast hbl))
  exact hz.1.combine ht he he' hβ hβ' hm hml hcut (hs n hn m le_rfl)
    (hs n hn l hml) (hj n hn hn' l hl hbl)

/-- Only countably many tolerances are intersected. No choice of lengths
is needed to form this full-measure event. -/
theorem CostInput.ae_upper (hc : CostInput μ X t β) (hb : Admissible b)
    (ht : 0 ≤ t) (hβ : 0 ≤ β) (hβ' : β ≤ 1) (hr : ∀ᵐ z ∂μ, Ready (X z) t) :
    ∀ᵐ z ∂μ, UniformCost b (futureUpper (X z) (t-β)) := by
  have h (m : ℕ) : ∀ᵐ z ∂μ, AtCost b (futureUpper (X z) (t-β)) (1/(m+1:ℝ)) := by
    obtain ⟨e,he,he',hp⟩ := hc (min 1 (1/(m+1:ℝ)/11)) (by positivity)
    have h1 := he'.trans (min_le_left _ _)
    have h2 := he'.trans (min_le_right _ _)
    filter_upwards [hp.ae_upper_at hb ht hβ hβ' he h1 hr] with z hz
    exact hz.mono (by linarith)
  filter_upwards [ae_all_iff.2 h] with z hz δ hd
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt hd
  exact (hz m).mono hm.le

theorem TestInput.ae_upper (h : TestInput μ X t β) (hb : Admissible b)
    (ht : 0 ≤ t) (hβ : 0 ≤ β) (hβ' : β ≤ 1) (hr : ∀ᵐ z ∂μ, Ready (X z) t) :
    ∀ᵐ z ∂μ, UniformCost b (futureUpper (X z) (t-β)) :=
  (h.toCost hβ).ae_upper hb ht hβ hβ' hr

end SliceWindows
