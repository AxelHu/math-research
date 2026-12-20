import SliceOscillations.Paths

/-! Any eight of the thirteen rows determine positive differences one,
three and seven. Five rows can be chosen in increasing order from any
larger set. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Strips.Pigeon

open Set Function Filter Topology Metric MeasureTheory Measure
open scoped NNReal ENNReal

def Rows (S : Finset ℕ) : Prop := ∀ i ∈ S, i < 13

def Gap (S : Finset ℕ) (k : ℕ) : Prop := ∃ i ∈ S, ∃ j ∈ S, i+k = j

variable {S : Finset ℕ}

theorem gap (s : Rows S) (u : 7 < S.card) {k : ℕ} (tag : ℕ → ℕ)
    (t : ∀ i < 13, tag i < 7)
    (b : ∀ i j : ℕ, i < j → j < 13 → tag i = tag j → i+k = j) : Gap S k := by
  have h : (Finset.range 7).card < S.card := by rwa [Finset.card_range]
  obtain ⟨i,m,j,n,w,e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to h
    (f := tag) (fun i a => Finset.mem_range.mpr (t i (s i a)))
  rcases lt_or_gt_of_ne w with a|a
  · exact ⟨i,m,j,n,b i j a (s j n) e⟩
  exact ⟨j,n,i,m,b j i a (s i m) e.symm⟩

theorem gaps (s : Rows S) (u : 7 < S.card) : Gap S 1 ∧ Gap S 3 ∧ Gap S 7 := by
  refine ⟨gap s u (fun i => i/2) (by intros;dsimp only at *;omega) (by intros;dsimp only at *;omega),?_,
    gap s u (fun i => i%7) (by intros;dsimp only at *;omega) (by intros;dsimp only at *;omega)⟩
  refine gap s u (fun i => (i/6)*3+i%3) (by intros;dsimp only at *;omega) ?_
  intro i j a b q
  dsimp only at q
  omega

theorem five (s : Rows S) (u : 4 < S.card) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S, ∃ e ∈ S,
      a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < 13 := by
  let f := S.orderEmbOfFin (show S.card = S.card from rfl)
  have m (i : Fin S.card) : f i ∈ S := S.orderEmbOfFin_mem rfl i
  let a : Fin S.card := ⟨0,by omega⟩
  let b : Fin S.card := ⟨1,by omega⟩
  let c : Fin S.card := ⟨2,by omega⟩
  let d : Fin S.card := ⟨3,by omega⟩
  let e : Fin S.card := ⟨4,u⟩
  exact ⟨_,m a,_,m b,_,m c,_,m d,_,m e,
    f.strictMono (show a < b from Nat.lt_succ_self _),
    f.strictMono (show b < c from Nat.lt_succ_self _),
    f.strictMono (show c < d from Nat.lt_succ_self _),
    f.strictMono (show d < e from Nat.lt_succ_self _),s _ (m e)⟩

end SliceOscillations.Strips.Pigeon
