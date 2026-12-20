import EvenCotangentTop.Interpolation

/-! The double-line support conclusion of Proposition 5, including the
eight-line branch. Only the evaluation data on an actual eight-line
configuration need to be supplied by geometry. -/
open Finset LineArrangementCutoff PlaneDiagonals

namespace EvenCotangentTop
open Paths

variable {ι K : Type*} [Field K] [DecidableEq ι]
variable {a : ι → ℕ} {P : Graph ι → Prop} {h t : ℕ}

/-- For every nonzero value on the eight remaining lines, a supported
graph has the indicated edges on those lines and all h frozen neighbors. -/
def Supported (P : Graph ι → Prop) (h : ℕ) (f : Vertex → ι) (value : State → K) : Prop :=
  ∀ G, value G ≠ 0 → ∃ g, P g ∧
    (∀ i, (g (f i)).card = h + Paths.degree G i) ∧
    (∀ i j, G i j = true ↔ f j ∈ g (f i))

/-- The minimum-degree bound and the absence of a saturated pair force
any nonzero evaluation to have an admissible graph. -/
theorem Supported.admit {f : Vertex → ι} {value : State → K}
    (S : Supported P h f value) (R : Rules (2*h+3) a P)
    (ha : ∀ i, a i = 0) (hp : ¬PairFound a P h) {G : State} (hn : value G ≠ 0) :
    admissible G = true := by
  obtain ⟨g,hg,card,edge⟩ := S G hn
  apply List.all_eq_true.mpr
  intro i _
  have lo := R.lower hg (f i)
  rw [card] at lo
  have loop : G i i = false := by
    cases he : G i i
    · rfl
    exact (R.loopless hg _ ((edge i i).mp he)).elim
  have hi : 2 ≤ Paths.degree G i := by omega
  rw [Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by simp [loop], decide_eq_true hi⟩, ?_⟩
  apply List.all_eq_true.mpr
  intro j _
  have symm : G i j = G j i := by
    apply Bool.eq_iff_iff.mpr
    rw [edge,edge]
    exact ⟨R.symm hg _ _, R.symm hg _ _⟩
  rw [Bool.and_eq_true, Bool.not_eq_true']
  refine ⟨beq_iff_eq.mpr symm, ?_⟩
  cases he : G i j && Paths.degree G i == 2 && Paths.degree G j == 2
  · rfl
  simp only [Bool.and_eq_true, beq_iff_eq] at he
  exact (hp ⟨g, f i, f j, hg, (edge i j).mp he.1.1, ha _, ha _,
    by rw [card,he.1.2], by rw [card,he.2]⟩).elim

/-- The local geometric input. For any nonzero evaluation with the
prescribed numbering, other evaluations on its eight lines extend it.
One may set values of states of the wrong size to zero. -/
def EightInput (K : Type*) [Field K] (a : ι → ℕ) (P : Graph ι → Prop) (h : ℕ) : Prop :=
  (∀ i, a i = 0) → ∀ H : Finset ι, H.card = h → ∀ g, P g →
    (∀ i ∈ H, ∀ k, k ≠ i → k ∈ g i) → ∀ f : Vertex ≃ Outside H,
    (∀ i j, f j ∈ induced H g (f i) ↔ initial i j = true) →
    ∃ (x : Vertex → Vertex → K) (value : State → K),
        value initial ≠ 0 ∧ Supported P h (fun i => (f i).val) value ∧
        AffineValues x value ∧ weight x pathA ≠ weight x pathB

variable [Fintype ι]

/-- Every support family has two empty lines with t−1 chosen nodes
apiece and their mutual node omitted. -/
theorem double_line (hn : Fintype.card ι = t + h + 2) (hh : 1 ≤ h) (ht : 4 ≤ t)
    (R : Rules (2*h+3) a P) (T : Total a P (topSum (Fintype.card ι) t))
    (input : t = 6 → EightInput K a P h) : PairFound a P h := by
  by_contra hp
  obtain ⟨ht6, ha, H, hH, g, hg, univH, v, w, b, E⟩ := (joint hn hh ht R T).resolve_left hp
  obtain ⟨f, num⟩ := E.number (fun _ _ hi => mem_induced.mpr
    (R.symm hg _ _ (mem_induced.mp hi)))
  obtain ⟨x, value, hnz, S, A, hne⟩ := input ht6 ha H hH g hg univH f num
  have L : LinearValues x value := by
    refine ⟨A, ?_⟩
    intro G bad
    by_contra hv
    rw [S.admit R ha hp hv] at bad
    contradiction
  exact hnz (L.vanish hne)

/-- Outside t = 6 no evaluation input is required at all. -/
theorem double_line_graph (hn : Fintype.card ι = t + h + 2) (hh : 1 ≤ h) (ht : 4 ≤ t)
    (R : Rules (2*h+3) a P) (T : Total a P (topSum (Fintype.card ι) t))
    (hne : t ≠ 6) : PairFound a P h :=
  (joint hn hh ht R T).resolve_right (fun p => hne p.1)

/-- Complementary node sets give t−1 inserted inputs on each line.
Neither chosen set uses the intersection of the pair. -/
theorem PairFound.blocks (hp : PairFound a P h) (R : Rules (2*h+3) a P)
    (hn : Fintype.card ι = t+h+2) :
    ∃ g i k, P g ∧ i ≠ k ∧ a i = 0 ∧ a k = 0 ∧
      let B := fun j => univ.erase j \ g j
      (B i).card = t - 1 ∧ (B k).card = t - 1 ∧ k ∉ B i ∧ i ∉ B k := by
  obtain ⟨g,i,k,hg,hik,hi,hk,ci,ck⟩ := hp
  have size (j : ι) (c : (g j).card = h+2) : (univ.erase j \ g j).card = t-1 := by
    have hs : g j ⊆ univ.erase j := fun v hv =>
      mem_erase.mpr ⟨ne_of_mem_of_not_mem hv (R.loopless hg j), mem_univ _⟩
    rw [card_sdiff_of_subset hs, card_erase_of_mem (mem_univ j), card_univ, hn, c]
    omega
  exact ⟨g,i,k,hg,ne_of_mem_of_not_mem hik (R.loopless hg i) |>.symm,
    hi,hk,size i ci,size k ck,
    fun hm => (mem_sdiff.mp hm).2 hik, fun hm => (mem_sdiff.mp hm).2 (R.symm hg _ _ hik)⟩

end EvenCotangentTop
