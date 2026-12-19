import PeakCoeff.Link.ClockPresentation

/-! Stop a word just before a prescribed integer time without lowering
the Fourier modulus. A correction from a fixed finite set then realizes
the prescribed group element on the peak space. -/
noncomputable section
namespace PeakLink.Presentation
open PeakBridge Filter Topology
attribute [local instance] PeakFlat.PeakProjectionClock.completeSubmodule

variable {I V G : Type*} [Fintype I] [Group G] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {T : PeakSystem I V} (P : Presentation T G)

def act (g : G) := (P.S.rep g).adjoint

theorem act_mul (a b : G) (x : peakSpace T) : P.act (a*b) x = P.act b (P.act a x) := by
  unfold act
  rw [map_mul,ContinuousLinearMap.mul_def,ContinuousLinearMap.adjoint_comp]
  rfl

theorem act_one (x : peakSpace T) : P.act 1 x = x := by
  unfold act
  rw [map_one,ContinuousLinearMap.one_def,ContinuousLinearMap.adjoint_id]
  rfl

theorem norm_act (a : G) (x : peakSpace T) : ‖P.act a x‖=P.S.scale a*‖x‖ := P.ratio a x

structure Lift (g : G) (f : V →L[ℝ] V) : Prop where
  positive : f ∈ T.positive
  agrees : ∀ x : peakSpace T, f x = (P.act g x : V)
  norm : ∀ x : V, ‖f x‖=P.S.scale g*‖x‖

theorem lift_one : P.Lift 1 1 := by
  refine ⟨T.positive.one_mem,fun x => ?_,fun x => ?_⟩
  · rw [P.act_one]; rfl
  · rw [map_one,one_mul]; rfl

theorem lift_gen (i : I) : P.Lift (P.gen i) (T.L i) := by
  refine ⟨Submonoid.subset_closure ⟨i,rfl⟩,fun x => (P.gen_action i x).symm,fun x => ?_⟩
  rw [P.gen_scale,T.ratio]

theorem lift_mul {g h : G} {f k : V →L[ℝ] V} (hf : P.Lift g f) (hk : P.Lift h k) :
    P.Lift (g*h) (k*f) := by
  refine ⟨T.positive.mul_mem hk.positive hf.positive,fun x => ?_,fun x => ?_⟩
  · change k (f x)=_
    rw [hf.agrees,hk.agrees,P.act_mul]
  · change ‖k (f x)‖=_
    rw [hk.norm,hf.norm,map_mul,mul_left_comm,← mul_assoc]

theorem lift_exists {g : G} (hg : g ∈ P.C.S) : ∃ f, P.Lift g f := by
  rw [P.gen_closure] at hg
  induction hg using Submonoid.closure_induction with
  | mem g hg =>
    obtain ⟨i,rfl⟩ := hg
    exact ⟨_,P.lift_gen i⟩
  | one => exact ⟨_,P.lift_one⟩
  | mul g h _ _ hg hh =>
    obtain ⟨f,hf⟩ := hg
    obtain ⟨k,hk⟩ := hh
    exact ⟨_,P.lift_mul hf hk⟩

def duration (i : I) : ℕ := (P.C.time (P.gen i)).toNat

theorem duration_eq (i : I) : P.C.time (P.gen i)=P.duration i :=
  (Int.toNat_of_nonneg (P.gen_time i).le).symm

def width : ℕ := Finset.univ.sup P.duration

theorem duration_le (i : I) : P.duration i ≤ P.width :=
  Finset.le_sup (f:=P.duration) (Finset.mem_univ i)

theorem stop (m : ℕ) (x : V) : ∃ g f, P.Lift g f ∧
    (m:ℤ)-P.width ≤ P.C.time g ∧ P.C.time g ≤ (m:ℤ) ∧ ‖T.F x‖ ≤ ‖T.F (f x)‖ := by
  induction m using Nat.strong_induction_on generalizing x with
  | h m ih =>
    by_cases hm : m ≤ P.width
    · refine ⟨1,1,P.lift_one,?_,?_,le_rfl⟩ <;> rw [P.C.time_one] <;> omega
    obtain ⟨i,hi⟩ := T.pair_step x x
    have hd := P.duration_le i
    have hp := P.gen_time i
    rw [P.duration_eq] at hp
    obtain ⟨g,f,hf,h₁,h₂,h₃⟩ := ih (m-P.duration i) (by omega) (T.L i x)
    refine ⟨_,_,P.lift_mul (P.lift_gen i) hf,?_,?_,?_⟩
    · rw [P.C.time_mul,P.duration_eq]; omega
    · rw [P.C.time_mul,P.duration_eq]; omega
    · apply le_trans _ h₃
      unfold PeakSystem.pairValue at hi
      linarith

/-- The last map belongs to a fixed finite family, independent of the
target, the starting point, and the maximizing prefix. -/
theorem corrected : ∃ (D : ℕ) (U : Set (V →L[ℝ] V)), U.Finite ∧ U ⊆ T.positive ∧
    ∀ a : G, (D:ℤ) ≤ P.C.time a → ∀ x : V,
      ∃ f k : V →L[ℝ] V, k ∈ U ∧ ‖T.F x‖ ≤ ‖T.F (f x)‖ ∧ P.Lift a (k*f) := by
  classical
  obtain ⟨D,hD⟩ := P.C.saturate
  let K := {g | (D:ℤ) ≤ P.C.time g ∧ P.C.time g ≤ (D:ℤ)+P.width}
  have hK : K.Finite := P.C.finite _ _
  choose k hk using (fun g : K => P.lift_exists (hD g g.property.1))
  haveI : Finite K := hK
  refine ⟨D,Set.range k,Set.finite_range _,?_,fun a ha x => ?_⟩
  · rintro _ ⟨g,rfl⟩
    exact (hk g).positive
  obtain ⟨g,f,hf,hl,hu,hF⟩ := P.stop (P.C.time a-D).toNat x
  have hg : g⁻¹*a ∈ K := by
    simp only [K,Set.mem_setOf_eq,P.C.time_mul,P.C.time_inv]
    omega
  refine ⟨f,_,Set.mem_range_self (f:=k) ⟨_,hg⟩,hF,?_⟩
  have h := P.lift_mul hf (hk ⟨_,hg⟩)
  simpa only [mul_inv_cancel_left] using h

end PeakLink.Presentation
