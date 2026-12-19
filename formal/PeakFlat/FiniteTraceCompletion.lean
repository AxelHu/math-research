import PeakFlat.AlgebraicTraceCompletion
import PeakFlat.DiscreteClockTraceInput

/-! Complete finitely many conjugacy blocks and then finitely many
clock states. No uniform denominator needs to be assumed in advance. -/
noncomputable section
namespace PeakFlat.FiniteTraceCompletion
open Finset Filter AlgebraicTraceCompletion PeakFlat.DiscreteClockTraceInput
open PeakFlat.PeriodicEdgesFromTraces

structure Approximation (f : ℕ → ℝ) (q : ℝ) where
  D : ℕ
  C : ℝ
  trace : ℕ → ℝ
  D_pos : 0<D
  C_nonneg : 0≤C
  lattice : ∀ n,∃ u : ℤ,trace n=(u:ℝ)/(D:ℝ)
  error : ∀ n,|f n-trace n|≤C*q^n

def Approximation.zero (q : ℝ) : Approximation (fun _=>0) q :=
  ⟨1,0,fun _=>0,by norm_num,le_rfl,fun _=>⟨0,by norm_num⟩,fun _=>by simp⟩

def Approximation.add {f g : ℕ → ℝ} {q : ℝ}
    (F : Approximation f q) (G : Approximation g q) : Approximation (fun n=>f n+g n) q where
  D := F.D*G.D
  C := F.C+G.C
  trace := fun n=>F.trace n+G.trace n
  D_pos := Nat.mul_pos F.D_pos G.D_pos
  C_nonneg := add_nonneg F.C_nonneg G.C_nonneg
  lattice := fun n=>by
    obtain ⟨u,hu⟩ := F.lattice n
    obtain ⟨v,hv⟩ := G.lattice n
    refine ⟨u*(G.D:ℤ)+v*(F.D:ℤ),?_⟩
    rw [hu,hv]
    push_cast
    have hF : (F.D:ℝ)≠0 := by exact_mod_cast F.D_pos.ne'
    have hG : (G.D:ℝ)≠0 := by exact_mod_cast G.D_pos.ne'
    field_simp [hF,hG]
  error := fun n=>by
    rw [add_sub_add_comm]
    apply (abs_add_le _ _).trans
    rw [add_mul]
    exact add_le_add (F.error n) (G.error n)

def Approximation.increase_rate {f : ℕ → ℝ} {q q' : ℝ}
    (F : Approximation f q) (hq : 0≤q) (h : q≤q') : Approximation f q' :=
  ⟨F.D,F.C,F.trace,F.D_pos,F.C_nonneg,F.lattice,
    fun n=>(F.error n).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq h n) F.C_nonneg)⟩

theorem finite_sum_approximation {I : Type*} (A : Finset I) (f : I → ℕ → ℝ) {q : ℝ}
    (h : ∀ i∈A,Nonempty (Approximation (f i) q)) :
    Nonempty (Approximation (fun n=>∑ i∈A,f i n) q) := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using (show Nonempty (Approximation (fun _=>0) q) from ⟨Approximation.zero q⟩)
  | @insert a s ha ih =>
    obtain ⟨F⟩ := h a (mem_insert_self _ _)
    obtain ⟨G⟩ := ih (fun i hi=>h i (mem_insert_of_mem hi))
    simpa only [sum_insert ha] using (show Nonempty (Approximation (fun n=>f a n+∑ i∈s,f i n) q) from
      ⟨F.add G⟩)

theorem exists_common_clock_rate {K I : Type*} [Fintype K] [Fintype I]
    (f : K → I → ℕ → ℝ)
    (h : ∀ k i,∃ q : ℝ,0<q ∧ q<1 ∧ Nonempty (Approximation (f k i) q)) :
    ∃ q : ℝ,0<q ∧ q<1 ∧ ∀ k i,∃ (D : ℕ) (C : ℝ) (trace : ℕ→ℝ),0<D ∧ 0≤C ∧
      (∀ n,∃ u : ℤ,trace n=(u:ℝ)/(D:ℝ)) ∧ ∀ᶠ n : ℕ in atTop,|f k i n-trace n|≤C*q^n := by
  classical
  choose a hA hA₁ hF using h
  let U := (univ : Finset (K×I)).image (fun p=>a p.1 p.2)
  let q := (insert (1/2:ℝ) U).max' (insert_nonempty _ _)
  have hq₀ : (1/2:ℝ)≤q := Finset.le_max' _ _ (mem_insert_self _ _)
  have hq₁ : q<1 := by
    have H := Finset.max'_mem (insert (1/2:ℝ) U) (insert_nonempty _ _)
    rcases mem_insert.mp H with H|H
    · change q=1/2 at H
      rw [H]; norm_num
    · obtain ⟨p,_,hp⟩ := mem_image.mp H
      change a p.1 p.2=q at hp
      exact hp ▸ hA₁ p.1 p.2
  refine ⟨q,(by norm_num : (0:ℝ)<1/2).trans_le hq₀,hq₁,fun k i=>?_⟩
  have hm : a k i ∈ U := by
    exact mem_image.mpr ⟨(k,i),mem_univ _,rfl⟩
  have H : a k i≤q := Finset.le_max' _ _ (mem_insert_of_mem hm)
  obtain ⟨F⟩ := hF k i
  let F' := F.increase_rate (hA k i).le H
  exact ⟨F'.D,F'.C,F'.trace,F'.D_pos,F'.C_nonneg,F'.lattice,Eventually.of_forall F'.error⟩

theorem arithmetic_input_of_trace_blocks {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {K I : Type*} [Fintype K] [Fintype I]
    (ω : ℤ→K→V) (b : I→V)
    (h : ∀ L : ℕ,0<L →
      (∀ k i,Summable (fun n : ℕ=>|phaseLag ω b L k i n-(round (phaseLag ω b L k i n):ℝ)|^2)) →
      ∀ k i,∃ q : ℝ,0<q ∧ q<1 ∧ Nonempty (Approximation (phaseLag ω b L k i) q)) :
    tracesOfSquareSummableIntegerLags ω b := by
  intro L hL hSq
  exact exists_common_clock_rate _ (h L hL hSq)

#print axioms arithmetic_input_of_trace_blocks
end PeakFlat.FiniteTraceCompletion
