import MultiplicativeConvolutions.ClockAlgebraicReach
import MultiplicativeConvolutions.CompactClockStateSpace

/-! Actual finite word transitions from any starting signed state
approximate each strictly interior target at arbitrarily large times,
simultaneously in all delays and exactly in all signs. -/
noncomputable section
namespace MultiplicativeConvolutions.DenseSignedClockReach

open Filter Set Topology
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.SignedClockGroup
open MultiplicativeConvolutions.SignedHaarStationarity
open MultiplicativeConvolutions.ClockHaarDensity
open MultiplicativeConvolutions.MultiArmIncomingBalance
open MultiplicativeConvolutions.ClockWordCylinder
open MultiplicativeConvolutions.ClockAlgebraicReach
open MultiplicativeConvolutions.AlgebraicSignedClockGroup
open scoped Classical BigOperators
variable {I : Type*} [Fintype I] {n : I→ℕ}

def closeClock (δ : ℝ) (u w : ClockGroup I) : Prop :=
  ∀ i, |(w i).1-(u i).1|<δ ∧ (w i).2=(u i).2

theorem closeClock_eventually (u : ClockGroup I) {δ : ℝ} (hδ : 0<δ) :
    ∀ᶠ w in 𝓝 u, closeClock δ u w := by
  apply Filter.eventually_all.mpr
  intro i
  have h₁ : Continuous (fun w : ClockGroup I=>|(w i).1-(u i).1|) :=
    Continuous.abs ((continuous_fst.comp (continuous_apply i)).sub continuous_const)
  have h₂ : Continuous (fun w : ClockGroup I=>(w i).2) := continuous_snd.comp (continuous_apply i)
  have hh : ∀ᶠ w in 𝓝 u, |(w i).1-(u i).1|<δ :=
    (isOpen_lt h₁ (continuous_const : Continuous (fun _ : ClockGroup I=>δ))).mem_nhds
      (show |(u i).1-(u i).1|<δ by simpa using hδ)
  have hs : ∀ᶠ w in 𝓝 u, (w i).2=(u i).2 :=
    ((isOpen_discrete {(u i).2}).preimage h₂).mem_nhds (by simp)
  exact hh.and hs

theorem algebraic_target_close (s : ∀ i,Fin (n i)→ℝ) (v y : clockGroup s)
    {δ : ℝ} (hδ : 0<δ) :
    ∃ r : ℝ,∃ z : IntegerCounts n, closeClock δ y.val (target s v r z) := by
  let u : ClockGroup I := y.val-v.val
  have hsub : u∈clockGroup s := (clockGroup s).sub_mem y.property v.property
  have hu : u∈closure (↑(algebraicGroup s) : Set (ClockGroup I)) :=
    clockGroup_le_algebraic_closure s hsub
  have hf := mem_closure_iff_frequently.mp hu
  have he : ∀ᶠ w : ClockGroup I in 𝓝 u, closeClock δ y.val (v.val+w) := by
    have hEq : v.val+u=y.val := by dsimp [u]; abel
    have ht : Tendsto (fun w : ClockGroup I=>v.val+w) (𝓝 u) (𝓝 y.val) := by
      rw [←hEq]
      exact (continuous_const.add continuous_id).continuousAt
    exact ht.eventually (closeClock_eventually y.val hδ)
  obtain ⟨w,hw,hclose⟩ := (hf.and_eventually he).exists
  obtain ⟨r,z,rfl⟩ := hw
  refine ⟨r,z,?_⟩
  simpa [target,add_assoc] using hclose

theorem exists_common_lower (b : I→ℝ) (hb : ∀ i,0<b i) :
    ∃ δ : ℝ,0<δ ∧ ∀ i,δ≤b i := by
  have h (S : Finset I) : ∃ δ : ℝ,0<δ ∧ ∀ i∈S,δ≤b i := by
    induction S using Finset.induction_on with
    | empty => exact ⟨1,zero_lt_one,by simp⟩
    | @insert i S hi ih =>
      obtain ⟨d,hd,hdb⟩ := ih
      refine ⟨min d (b i),lt_min hd (hb i),fun j hj=>?_⟩
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hdb j hj)
  obtain ⟨d,hd,hdb⟩ := h Finset.univ
  exact ⟨d,hd,fun i=>hdb i (Finset.mem_univ i)⟩

variable [∀ i,NeZero (n i)]

theorem dense_actual_reach (s : ∀ i,Fin (n i)→ℝ) (hs : ∀ i j,0<clockDuration (s i) j)
    (v y : clockGroup s) (b : ∀ i,Fin (n i))
    (h0 : ∀ i,0<delay s i y) (hb : ∀ i,delay s i y<clockDuration (s i) (b i))
    (T : ℝ) {ε : ℝ} (hε : 0<ε) :
    ∃ t : ℝ,T≤t ∧ ∃ K : ℕ, ∃ w : Words n K,
      w∈goodWords s t v K ∧ closeClock ε y.val (v+wordShift s t w).val := by
  let h (i : I) := min (delay s i y) (clockDuration (s i) (b i)-delay s i y)
  obtain ⟨e,he,hmargin⟩ := exists_common_lower h (fun i=>lt_min (h0 i) (sub_pos.mpr (hb i)))
  let δ := min e ε / 4
  have hδ : 0<δ := div_pos (lt_min he hε) (by norm_num)
  have hm (i : I) : 4*δ≤delay s i y ∧ 4*δ≤clockDuration (s i) (b i)-delay s i y := by
    have h4 : 4*δ≤e := by dsimp [δ]; linarith [min_le_left e ε]
    exact ⟨h4.trans ((hmargin i).trans (min_le_left _ _)),
      h4.trans ((hmargin i).trans (min_le_right _ _))⟩
  have hdε : 4*δ≤ε := by dsimp [δ]; linarith [min_le_right e ε]
  obtain ⟨r,z,hz⟩ := algebraic_target_close s v y hδ
  let D := (∑ i,travelBudget s i)+1
  have hp (i : I) : 0≤travelBudget s i := Finset.sum_nonneg fun j _=>(hs i j).le
  have hSum : 0≤∑ i,travelBudget s i := Finset.sum_nonneg fun i _=>hp i
  have hD : 0<D := by dsimp [D]; linarith
  let θ := δ/D
  have hθ : 0<θ := div_pos hδ hD
  have hθB (i : I) : θ*travelBudget s i≤δ := by
    have hi : travelBudget s i≤(∑ j,travelBudget s j) :=
      Finset.single_le_sum (fun j _=>hp j) (Finset.mem_univ i)
    have hiD : travelBudget s i≤D := hi.trans (by dsimp [D]; linarith)
    calc
      _ ≤ θ*D := mul_le_mul_of_nonneg_left hiD hθ.le
      _ = δ := div_mul_cancel₀ _ hD.ne'
  have hlo (i : I) : θ*travelBudget s i≤(target s v r z i).1 := by
    have l := (abs_lt.mp (hz i).1).1
    change -δ<(target s v r z i).1-delay s i y at l
    linarith [(hm i).1,hθB i]
  have hhi (i : I) : (target s v r z i).1+θ*travelBudget s i<clockDuration (s i) (b i) := by
    have l := (abs_lt.mp (hz i).1).2
    change (target s v r z i).1-delay s i y<δ at l
    linarith [(hm i).2,hθB i]
  obtain ⟨t,ht,K,w,hw,ha⟩ := algebraic_reach s hs v r T z b hθ hlo hhi
  refine ⟨t,ht,K,w,hw,fun i=>⟨?_,(ha i).2.trans (hz i).2⟩⟩
  calc
    _ ≤ |delay s i (v+wordShift s t w)-(target s v r z i).1| +
        |(target s v r z i).1-(y.val i).1| := by
      convert abs_add_le (delay s i (v+wordShift s t w)-(target s v r z i).1)
        ((target s v r z i).1-(y.val i).1) using 2
      change ((v+wordShift s t w).val i).1-(y.val i).1=_
      rw [←show delay s i (v+wordShift s t w)=((v+wordShift s t w).val i).1 from rfl]
      ring
    _ < ε := by linarith [(ha i).1,hθB i,(hz i).1]

end MultiplicativeConvolutions.DenseSignedClockReach
