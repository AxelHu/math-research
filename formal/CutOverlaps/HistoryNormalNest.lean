import CutOverlaps.HistoryNormalLetter

/-! The compact test set and a connected enlargement are chosen
before blocking. They are retained for all subsequent tests. -/

noncomputable section
open Set Filter Topology RealMultipliers MobiusOverlaps.Cuts
open scoped Classical Pointwise
namespace CutOverlaps.History.Sets
open DistinctPressure.Pressure
variable {A : Type*} {f : A → ℂ → ℂ} {Ω K : Set ℂ} {o x y : ℂ} {n m : ℕ}
    {a b : Function.End Ω}


variable [Fintype A] [Nonempty A] {F : OpenFamily Ω f} {s t : ℝ}

open TestGeometry (product)
variable {D : ℝ} {I U V : Set ℂ} {q : ℂ}

variable {i : A}

omit [Fintype A] [Nonempty A] in
theorem LinearLetter.not_real (l : LinearLetter Ω f D i q)
    (op : IsOpen Ω) (zero : 0 ∈ Ω) (d : D = 2) : ¬ AllReal Ω f := by
  intro real
  have fix : f i 0 = 0 := by rw [l.rule _ zero,mul_zero]
  have h := real [i] (by simp) 0 zero fix
  have eq : f i =ᶠ[𝓝 0] fun z => q * z := (op.eventually_mem zero).mono l.rule
  have exactDeriv : deriv (f i) 0 = q :=
    eq.deriv_eq.trans (((hasDerivAt_id' 0).const_mul q).deriv.trans (mul_one _))
  exact l.nonreal d (by rw [←exactDeriv]; exact h)

theorem LinearLetter.fixed (l : LinearLetter Ω f D i q)
    (c : Core F K) (zero : 0 ∈ Ω) : 0 ∈ K := by
  refine c.fixed (letter_mem F i) zero_lt_one zero ?_
  rw [at_point _ zero]
  change f i 0 = 0
  rw [l.rule _ zero,mul_zero]

theorem Centered.blocked_shape (C : Centered F K D) {u : Word A n}
    (l : LinearLetter Ω (product f) D u q) :
    Shape Ω (product f : Word A n → ℂ → ℂ) D := by
  rcases C.shape with ⟨h,Γ,ne,sub,closed,reg,inv⟩ | ⟨h,_⟩
  · refine Or.inl ⟨h,Γ,ne,sub,closed,reg,?_⟩
    rintro _ ⟨v,rfl⟩
    rw [product_word]
    exact invariant_word (fun i => inv _ (mem_range_self i)) _
  exact Or.inr ⟨h,l.not_real F.op C.zero h⟩

structure Nest (F : OpenFamily Ω f) (I V : Set ℂ) : Prop where
  compact : IsCompact I
  conn : IsConnected I
  larger : IsConnected V
  inside : V ⊆ Ω
  trap : ∀ i, closure (f i '' Ω) ⊆ interior I
  sys : Components.RegularSystem f I V
  derivative : ∀ i, ∀ x ∈ V, ‖deriv (f i) x‖ < 1

theorem nested_blocks (F : OpenFamily Ω f) :
    ∃ I V, ∀ᶠ n : ℕ in atTop, ∀ pos : 0 < n, Nest (blocked_family F pos) I V := by
  obtain ⟨I,compact,conn,sub,hull⟩ := trapping_hull F
  obtain ⟨V,cv,large,inside,room⟩ := compact_hull F.op F.conn compact sub
  refine ⟨I,V,?_⟩
  filter_upwards [eventual_contraction F cv inside] with n small
  intro pos
  let G := blocked_family F pos
  have trap (u : Word A n) : closure (product f u '' Ω) ⊆ interior I := by
    rw [product_word]
    obtain ⟨i,cover⟩ := word_image F (positive_list (u := u) pos)
    exact cover.trans (hull i)
  refine ⟨compact,conn,large,inside,trap,Components.RegularSystem.analytic cv room ?_ ?_
    (fun u => (G.letter u).inj.mono inside) (fun u => (G.letter u).hol.mono inside)
    (fun u z hz => G.regular u z (inside hz)),?_⟩
  · exact fun u _ hz => interior_subset (trap u (subset_closure (mem_image_of_mem _ (inside hz))))
  · intro u
    rw [product_word]
    exact (small _ (List.length_ofFn ..)).1
  intro u
  rw [product_word]
  exact (small _ (List.length_ofFn ..)).2


end CutOverlaps.History.Sets
