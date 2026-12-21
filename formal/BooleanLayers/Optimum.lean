import BooleanLayers.Ties
import BooleanLayers.Rounding
import Mathlib.Data.Fintype.Powerset

/-! The comparison between whole events and split events, with an exact
attainment criterion valid in the presence of arbitrarily many ties. -/

noncomputable section
namespace BooleanLayers.Table

open Finset

variable {ι : Type*} [Fintype ι] [LinearOrder ι]
variable (T : Table ι) {P : ℝ} {A : Finset ι} {a : ι}

def EventBest (A : Finset ι) : Prop :=
  A.Nonempty ∧ ∀ B : Finset ι, B.Nonempty → T.delta A ≤ T.delta B

theorem event_exists : ∃ A, T.EventBest A := by
  obtain ⟨a,_,_⟩ := T.varying
  let s := univ.filter (fun B : Finset ι => B.Nonempty)
  have hs (B : Finset ι) : B ∈ s ↔ B.Nonempty := by simp [s]
  obtain ⟨A,hA,h⟩ := exists_min_image s T.delta ⟨_,(hs _).mpr (initial_nonempty a)⟩
  exact ⟨A,(hs A).mp hA,fun B hB => h B ((hs B).mpr hB)⟩

theorem heaviest : ∃ a, ∀ i, T.p i ≤ T.p a := by
  obtain ⟨b,_,_⟩ := T.varying
  obtain ⟨a,_,h⟩ := exists_max_image univ T.p ⟨b,mem_univ _⟩
  exact ⟨a,fun i => h i (mem_univ _)⟩

theorem best_split (hp : T.IsBest P) {V : ℝ} {x : ι → ℝ}
    (hv : 0 < V) (hx : T.Feasible V x) :
    T.splitTV P (T.fill P) ≤ T.splitTV V x := by
  have hu : V ≤ 1 := by
    rw [← hx.total,← T.mass]
    exact sum_le_sum fun i _ => hx.cap i
  rw [← T.risk_split hp.1 hp.2.1]
  exact (hp.2.2 V hv hu).trans (T.prefix_minimum hv hu hx)

theorem best_lower (hp : T.IsBest P) (ha : A.Nonempty) : T.risk P ≤ T.delta A :=
  (hp.2.2 _ (T.size_pos ha) (T.size_le A)).trans (T.event_bound ha)

theorem attained_iff (hp : T.IsBest P) (ha : T.EventBest A) :
    T.delta A = T.risk P ↔ ∃ i, T.IsBest (T.ending i) := by
  constructor
  · intro he
    have h : T.delta A = T.risk (T.size A) :=
      le_antisymm (he.le.trans (hp.2.2 _ (T.size_pos ha.1) (T.size_le A))) (T.event_bound ha.1)
    obtain ⟨i,hi⟩ := T.deterministic_endpoint ha.1 h
    refine ⟨i,T.ending_pos i,T.ending_le i,?_⟩
    rw [← hi,← h,he]
    exact hp.2.2
  · rintro ⟨i,hi⟩
    apply le_antisymm _ (T.best_lower hp ha.1)
    apply (ha.2 _ (initial_nonempty i)).trans
    rw [T.delta_initial]
    exact hi.2.2 _ hp.1 hp.2.1

theorem best_initial (hb : T.IsBest (T.ending a)) : T.EventBest (initial a) := by
  refine ⟨initial_nonempty a,?_⟩
  intro B hB
  rw [T.delta_initial]
  exact T.best_lower hb hB

theorem best_round (hp : T.IsBest P) (hmax : ∀ i, T.p i ≤ T.p a) :
    ∃ i j, T.delta (initial j) ≤ T.risk P + T.p i*T.w i*(1-T.w i/T.w a) := by
  rcases T.candidate_iff.mp (T.best_on_list hp) with ⟨j,hj⟩|⟨⟨c,hc⟩,_⟩
  · exact ⟨a,j,by rw [T.delta_initial,hj,div_self (T.positive a).ne',sub_self,mul_zero,add_zero]⟩
  obtain ⟨i,hl,hu⟩ := T.straddling hp.1 hp.2.1
  have h₁ : T.w i < T.w c := by
    have h := T.endpoint_ratio hp.1 hu
    rwa [← hc,one_div_one_div] at h
  have h₂ : c < i := lt_of_not_ge fun h => h₁.not_ge (T.antitone h)
  have h₀ := (T.ending_pos c).trans_le (T.ending_before h₂)
  obtain ⟨j,hj⟩ := T.rounded_atom h₀ hl.le hu
  have hw : 1/T.w a ≤ P := hc ▸ one_div_le_one_div_of_le (T.positive c) ((T.rank c a).mpr (hmax c))
  refine ⟨i,j,hj.trans (add_le_add le_rfl ?_)⟩
  apply mul_le_mul_of_nonneg_left _ (mul_pos (T.pos i) (T.positive i)).le
  apply sub_le_sub_left
  rw [show T.w i/T.w a = (1/T.w a)*T.w i by ring]
  exact mul_le_mul_of_nonneg_right hw (T.positive i).le

theorem best_quarter (hp : T.IsBest P) (ha : T.EventBest A) (hmax : ∀ i, T.p i ≤ T.p a) :
    T.delta A ≤ T.risk P + T.p a*T.w a/4 := by
  obtain ⟨i,j,hj⟩ := T.best_round hp hmax
  have h := quarter_bound (w := T.w i) (T.pos i) (one_div_pos.mpr (T.positive a))
  rw [one_div_one_div,show 1/T.w a*T.w i = T.w i/T.w a by ring] at h
  apply ((ha.2 _ (initial_nonempty j)).trans hj).trans
  exact add_le_add le_rfl (h.trans (by gcongr <;> first | exact hmax i | exact (T.positive a).le))

end BooleanLayers.Table
