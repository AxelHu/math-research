import CutOverlaps.HistorySetsSpelling
import CutOverlaps.HistoryComplexPowers

/-! Periodic products produce arbitrary long levels containing
a nonreal letter when needed. Repeated one-letter words exclude
a common fixed point at every positive level. -/

noncomputable section
open Set Filter Topology RealMultipliers MobiusOverlaps.Cuts
open scoped Classical Pointwise
namespace CutOverlaps.History.Sets
open DistinctPressure.Pressure
variable {A : Type*} {f : A → ℂ → ℂ} {Ω K : Set ℂ} {o x y : ℂ} {n m : ℕ}
    {a b : Function.End Ω}


variable [Fintype A] [Nonempty A] {F : OpenFamily Ω f} {s t : ℝ}

variable {L d k : ℕ} {u v z : Function.End Ω}
variable {E : Finset (Function.End Ω)} {D : ℝ}

def Rotating (a : Function.End Ω) : Prop :=
  ∃ p ∈ Ω, act a p = p ∧ (deriv (act a) p).im ≠ 0

omit [Nonempty A] in
theorem periodic (F : OpenFamily Ω f) (nr : ¬ AllReal Ω f) (N : ℕ) :
    ∃ n ≥ N, ∃ a ∈ level F n, Rotating a := by
  unfold AllReal at nr
  push Not at nr
  obtain ⟨w,ne,p,hp,fix,test⟩ := nr
  have power : ∃ L ≥ N, ((deriv (RealMultipliers.word f w) p)^L).im ≠ 0 := by
    rcases nonreal_consecutive test N with h | h
    · exact ⟨N,le_rfl,h⟩
    exact ⟨N+1,Nat.le_succ _,h⟩
  obtain ⟨L,large,nonreal⟩ := power
  obtain ⟨u,len,eq⟩ := iterate_word f w L
  have long : N ≤ u.length := by
    rw [len]
    exact large.trans (Nat.le_mul_of_pos_left _ (List.length_pos_iff.mpr ne))
  have same : act (read F u) =ᶠ[𝓝 p] RealMultipliers.word f u :=
    mem_of_superset (F.op.mem_nhds hp) fun _ hz => read_word F u hz
  refine ⟨_,long,_,read_mem F u,p,hp,?_,?_⟩
  · rw [same.eq_of_nhds,eq]
    exact Function.iterate_fixed fix L
  rw [same.deriv_eq,eq,((F.hol w p hp).differentiableAt.hasDerivAt.iterate p fix L).deriv]
  exact nonreal

omit [Nonempty A] in
theorem level_moves (F : OpenFamily Ω f) (hn : 0 < n) :
    ∀ x ∈ Ω, ∃ a ∈ level F n, act a x ≠ x := by
  intro x hx
  obtain ⟨i,ne⟩ := F.moves x hx
  let w := List.replicate n i
  refine ⟨read F w,(mem_level F).mpr ⟨w,List.length_replicate ..,rfl⟩,?_⟩
  rw [read_word F w hx,show RealMultipliers.word f w = (f i)^[n] from repeat_word f i n]
  exact fun h => ne (fixed_power F i hn hx h)

theorem Shape.sample (F : OpenFamily Ω f) (shape : Shape Ω f D) (N : ℕ) :
    ∃ n ≥ N, ∃ a ∈ level F n, D = 2 → Rotating a := by
  rcases shape with ⟨rfl,_⟩ | ⟨rfl,nr⟩
  · obtain ⟨a,ha⟩ := level_nonempty F N
    exact ⟨N,le_rfl,a,ha,by norm_num⟩
  obtain ⟨n,hn,a,ha,rot⟩ := periodic F nr N
  exact ⟨n,hn,a,ha,fun _ => rot⟩

theorem Free.chosen (F : OpenFamily Ω f) (shape : Shape Ω f D) (free : Free Ω f) (N : ℕ) :
    ∃ n ≥ N, Chosen (level F n) D := by
  obtain ⟨n,hn,a,ha,rot⟩ := shape.sample F (N+1)
  refine ⟨n,by omega,⟨a,ha⟩,free.blocks F n,level_moves F (by omega),?_⟩
  intro d
  obtain ⟨_,hx,fix,nr⟩ := rot d
  exact Chosen.nonreal_letter a ha hx fix nr

end CutOverlaps.History.Sets
