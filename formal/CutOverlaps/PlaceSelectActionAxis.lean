import CutOverlaps.PlaceSelectActionDerivative

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect

open scoped ComplexConjugate Pointwise
namespace Projective

open History History.Sets RealMultipliers Topology

variable {A : Type*} {Ω K : Set ℂ} {f : A → ℂ → ℂ} {F : OpenFamily Ω f}
    {x y : ℂ} {M N : Mat} {a b : Function.End Ω} {G : Finset Mat} {n : ℕ}

variable [Fintype A]

theorem Match.valid (q : Match G (letters F)) (W : Mat) (h : W ∈ G) :
    Signed W := by
  obtain ⟨a,_,l⟩ := q.1 W h
  exact .inl l.one

theorem Match.point (q : Match G (letters F)) (ir : Irreducible G)
    (p : Pole M x) (one : M.det = 1) (hx : x ∈ Ω)
    (unique : ∀ y ∈ Ω, Sends M y y → y = x) :
    ∃ B ∈ words G, ∃ C ∈ words G, (∀ i, (p.U⁻¹*B*p.U) i 0 ≠ 0) ∧
      ∀ j, (p.U⁻¹*C*p.U) 0 j ≠ 0 := by
  obtain ⟨i,hi⟩ := F.moves x hx
  have s : domainLetter F i ∈ letters F := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  obtain ⟨B,b,l⟩ := q.2 _ s
  obtain ⟨C,c,k⟩ := p.secondary_moved ir
  obtain ⟨v,_,t⟩ := q.1 _ c
  refine ⟨B,Submonoid.subset_closure b,C,Submonoid.subset_closure c,?_,?_⟩
  · intro j
    fin_cases j
    · exact p.primary_nonzero one (l.sends ⟨x,hx⟩) (unique _ (F.letter i |>.maps hx))
    exact p.lower_entry (l.sends ⟨x,hx⟩) hi
  intro j
  fin_cases j
  · exact p.primary_nonzero one (t.sends ⟨x,hx⟩) (unique _ (v ⟨x,hx⟩).property)
  exact k

theorem Match.axis (q : Match G (letters F)) (w : List A) (ne : w ≠ [])
    (hx : x ∈ Ω) (fix : RealMultipliers.word f w x = x) :
    ∃ M ∈ words G, M.det = 1 ∧ Nonempty (Pole M x) ∧
      factor M x = deriv (RealMultipliers.word f w) x ∧
      ∀ y ∈ Ω, Sends M y y → y = x := by
  obtain ⟨M,m,l⟩ := (q.layers w.length).2 _ (read_mem F w)
  have eq : act (read F w) =ᶠ[𝓝 x] RealMultipliers.word f w :=
    mem_of_superset (F.op.mem_nhds hx) fun _ hz => read_word F w hz
  have d := (l.derivative F.op hx).symm.trans eq.deriv_eq
  obtain ⟨u,g⟩ := F.fixed_point w ne
  refine ⟨M,(Twist.read_layer m).word,l.one,pole l.one
    (l.fixed hx ((read_word F w hx).trans fix)) (d ▸ (g x hx fix).2),d,?_⟩
  intro y hy a
  exact u.unique ⟨hy,(read_word F w hy).symm.trans ((l.fixed_iff hy).mp a)⟩ ⟨hx,fix⟩

end Projective

end CutOverlaps.PlaceSelect
