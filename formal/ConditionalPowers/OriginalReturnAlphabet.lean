import ConditionalPowers.OriginalReturnSpan

/-! Appending finitely many neutral words gives an ordinary finite alphabet
with spanning canonical attractor. An auxiliary list can also retain every
original letter's rational duration class, even in a nonlattice singleton. -/

noncomputable section
open Set Real
namespace ConditionalPowers.OriginalReturnClass
open OriginalSourceFamilies OriginalReturnWords ResonantClocks.Resonance OriginalCanonicalCodes
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (S : Base F)

theorem span_of_auxiliary {A : Type} [Fintype A] [Nonempty A] [TopologicalSpace A]
    [DiscreteTopology A] (w : A → Block S) {D : Set (Block S)}
    (hD : affineSpan ℝ (fixed '' D) = ⊤) (h : D ⊆ range w) :
    affineSpan ℝ (range (code (blockLinear w) (blockShift w))) = ⊤ := by
  apply top_unique
  rw [←hD,affineSpan_le]
  rintro _ ⟨v,hv,rfl⟩
  obtain ⟨a,rfl⟩ := h hv
  exact subset_affineSpan ℝ _ (fixed_in_range w a)

def Reflects (D : Set (Block S)) : Prop :=
  ∀ c : ℝ, (∀ w ∈ D, Ratio w.time c) → ∀ i a, Ratio (S.d i a) c

variable {Q : Type*} [Group Q] [Finite Q]

theorem clear_label (χ : Label S.d Q) (w : Block S) :
    ∃ v ∈ neutral S χ, Ratio w.time v.time := by
  let m := Nat.card Q
  have hm : 0 < m := Nat.card_pos
  let v : Block S := ⟨power w.letters m,m*w.time,
    mul_pos (Nat.cast_pos.mpr hm) w.pos,w.sync.powered m⟩
  refine ⟨v,?_,Ratio.symm ⟨(m : ℚ),by exact_mod_cast hm,by simp [v]⟩⟩
  change χ.read (power w.letters m) = 1
  rw [χ.read_power w.sync]
  exact pow_card_eq_one'

variable [Nonempty S.J]

theorem represent_letter (hc : ∀ i j, Comm S.d i j) (χ : Label S.d Q)
    (i : S.J) (a : S.A i) : ∃ v ∈ neutral S χ, Ratio (S.d i a) v.time := by
  suffices ∃ w : Block S, Ratio (S.d i a) w.time by
    obtain ⟨w,h⟩ := this
    obtain ⟨v,hv,h'⟩ := clear_label S χ w
    exact ⟨v,hv,h.trans h'⟩
  have pos : ∀ j b, 0 < S.d j b := fun j b => S.lo_pos.trans_le (S.d_lo j b)
  let b := Function.update S.pad i a
  let u : Words S.A := fun j => [b j]
  have hu : ∀ j, elapsed S.d u j = S.d j (b j) := by
    intro j
    simp [elapsed,u,ClockReturnWords.wordDelay]
  rcases subsingleton_or_nontrivial S.J with h|h
  · have sync : Same S.d u (S.d i a) := by
      intro j
      rw [h.elim j i,hu,show b i = a by simp [b]]
    exact ⟨⟨u,S.d i a,pos i a,sync⟩,Ratio.refl _⟩
  · obtain ⟨τ,hτ,hc'⟩ := common_clock pos hc
    obtain ⟨v,s,hs,hsync⟩ := complete hτ hc'
      (w := u) (fun j => (hu j).symm ▸ pos j (b j))
    obtain ⟨n,hn⟩ := hc' i a
    obtain ⟨m,hm⟩ := ticks hc' (join u v) i
    rw [hsync i] at hm
    have rel (x : ℝ) (hx : 0 < x) (k : ℕ) (hk : x = k * τ) : Ratio x τ := by
      have hp : 0 < k := by
        by_contra! e
        rw [hk,Nat.eq_zero_of_le_zero e,Nat.cast_zero,zero_mul] at hx
        exact lt_irrefl _ hx
      exact ⟨(k : ℚ),by exact_mod_cast hp,by simpa using hk⟩
    exact ⟨⟨join u v,s,hs,hsync⟩,(rel _ (pos i a) n hn).trans (rel _ hs m hm).symm⟩

theorem retained (hc : ∀ i j, Comm S.d i j) (χ : Label S.d Q) :
    ∃ D : Set (Block S), D.Finite ∧ D ⊆ neutral S χ ∧ Reflects S D := by
  choose v hv hr using fun x : Sigma S.A => represent_letter S hc χ x.1 x.2
  exact ⟨range v,finite_range _,range_subset_iff.mpr hv,
    fun c h i a => (hr ⟨i,a⟩).trans (h _ (mem_range_self _))⟩

theorem alphabet (hc : ∀ i j, Comm S.d i j) (χ : Label S.d Q)
    {D : Set (Block S)} (fin : D.Finite) (ok : D ⊆ neutral S χ) :
    ∃ n : ℕ, ∃ w : Fin (n+1) → Block S, D ⊆ range w ∧ range w ⊆ neutral S χ ∧
      Reflects S (range w) ∧
      affineSpan ℝ (range (code (blockLinear w) (blockShift w))) = ⊤ := by
  obtain ⟨U,fu,hu,hspan⟩ := auxiliary S hc χ
  obtain ⟨V,fv,hv,hr⟩ := retained S hc χ
  let i := Classical.choice (inferInstance : Nonempty S.J)
  obtain ⟨v,hv',_⟩ := represent_letter S hc χ i (S.pad i)
  let T := insert v (D ∪ (U ∪ V))
  have fT : T.Finite := (fin.union (fu.union fv)).insert v
  letI : Fintype T := fT.fintype
  letI : Nonempty T := ⟨⟨v,mem_insert v _⟩⟩
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α := T)).ne'
  let e := Fintype.equivFinOfCardEq hn
  let w : Fin (n+1) → Block S := fun a => (e.symm a).val
  have eq : range w = T := by
    apply Subset.antisymm (range_subset_iff.mpr fun a => (e.symm a).property)
    intro x hx
    exact ⟨e ⟨x,hx⟩,by simp⟩
  refine ⟨n,w,?_,?_,?_,span_of_auxiliary S w hspan ?_⟩
  · rw [eq]; exact fun _ h => Or.inr (Or.inl h)
  · rw [eq]; exact insert_subset hv' (union_subset ok (union_subset hu hv))
  · rw [eq]
    exact fun c h => hr c (fun x hx => h x (Or.inr (Or.inr (Or.inr hx))))
  · rw [eq]; exact fun _ h => Or.inr (Or.inr (Or.inl h))

end ConditionalPowers.OriginalReturnClass
