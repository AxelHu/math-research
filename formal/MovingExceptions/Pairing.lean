import MovingExceptions.Line

/-! The evaluation inequality in arbitrary field rank. We work in the
interval U ≤ V instead of changing ambient spaces during the induction.
This also allows C and T to be representatives of quotient spaces. -/

namespace MovingExceptions
open Module Submodule

variable {F K E Q : Type*} [Field F] [Field K] [Algebra F K]
  [AddCommGroup Q] [Module K Q] [Module F Q] [IsScalarTower F K Q]
  [AddCommGroup E] [Module K E] [Module F E] [IsScalarTower F K E]

theorem complement_rank {M : Type*} [AddCommGroup M] [Module F M]
    (X Y Z : Submodule F M) [FiniteDimensional F X] [FiniteDimensional F Y]
    (hd : Disjoint X Y) (hs : X ⊔ Y = Z) :
    finrank F X + finrank F Y = finrank F Z := by
  rw [← finrank_sup_add_finrank_inf_eq, hd.eq_bot, hs, finrank_bot, add_zero]

/-- Evaluation on both sides of a perfect pairing, over the smaller field. -/
theorem nonsingular_pairing
    (C : Submodule F E) (T : Submodule F (E →ₗ[K] Q)) (B : Submodule F Q)
    [FiniteDimensional F C] [FiniteDimensional F T] [FiniteDimensional F B]
    (hx : C ≠ ⊥) (ht : T ≠ ⊥)
    (image : ∀ t ∈ T, ∀ x ∈ C, t x ∈ B)
    (nz : ∀ x ∈ C, x ≠ 0 → ∀ t ∈ T, t ≠ 0 → t x ≠ 0) :
    finrank F C + finrank F T ≤ 2 * finrank F B := by
  obtain ⟨x,hxm,hx0⟩ := exists_mem_ne_zero_of_ne_bot hx
  obtain ⟨t,htm,ht0⟩ := exists_mem_ne_zero_of_ne_bot ht
  let f := t.restrictScalars F
  let e : (E →ₗ[K] Q) →ₗ[F] Q := LinearMap.applyₗ' F x
  have hc : C.map f ≤ B := by
    intro y hy
    obtain ⟨w,hw,rfl⟩ := mem_map.mp hy
    exact image t htm w hw
  have hr : T.map e ≤ B := by
    intro y hy
    obtain ⟨s,hs,rfl⟩ := mem_map.mp hy
    exact image s hs x hxm
  have cdim := finite_injection f C (fun w hw h => by
    by_contra hn
    exact nz w hw hn t htm ht0 h)
  have tdim := finite_injection e T (fun s hs h => by
    by_contra hn
    exact nz x hxm hx0 s hs hn h)
  rw [← cdim, ← tdim, two_mul]
  exact Nat.add_le_add (finrank_mono hc) (finrank_mono hr)

variable [FiniteDimensional K E]

/-- The real dimensions of the tested vectors and operators together
are bounded by the field rank times one more than the real output dimension. -/
theorem pairing_bound
    (closed : ∀ a : K, IsIntegral F a → ∃ b : F, algebraMap F K b = a)
    (B : Submodule F Q) [FiniteDimensional F B]
    (U V : Submodule K E) (huv : U ≤ V)
    (C : Submodule F E) (T : Submodule F (E →ₗ[K] Q))
    [FiniteDimensional F C] [FiniteDimensional F T]
    (sep : Separates C T) (carrier : ∀ x ∈ C, x ∈ V)
    (vanish : ∀ t ∈ T, ∀ x ∈ U, t x = 0)
    (image : ∀ t ∈ T, ∀ x ∈ C, t x ∈ B) :
    finrank F C + finrank F T ≤
      (finrank K V - finrank K U) * (finrank F B + 1) := by
  induction hpdim : finrank K V - finrank K U using Nat.strong_induction_on
      generalizing U V C T with
  | h p ih =>
    by_cases hc : C = ⊥
    · have ht : T = ⊥ := by
        apply eq_bot_iff.mpr
        intro t ht
        apply (mem_bot F).mpr
        apply sep.right t ht
        intro x hx
        rw [hc, mem_bot] at hx
        simp [hx]
      rw [hc, ht, finrank_bot, finrank_bot, add_zero]
      exact Nat.zero_le _
    obtain ⟨x,hx,hx0⟩ := exists_mem_ne_zero_of_ne_bot hc
    obtain ⟨s,hs,hne⟩ : ∃ t ∈ T, t x ≠ 0 := by
      by_contra! h
      exact hx0 (sep.left x hx h)
    have hxu : x ∉ U := fun h => hne (vanish s hs x h)
    have hlt := finrank_lt_finrank_of_lt
      (lt_of_le_not_ge huv (fun h => hxu (h (carrier x hx))))
    by_cases line : finrank K V = finrank K U + 1
    · have hp : p = 1 := by omega
      rw [hp, one_mul]
      exact line_pairing closed U V huv line C T B sep carrier vanish image x hx s hs hne
    by_cases nz : ∀ y ∈ C, y ≠ 0 → ∀ t ∈ T, t ≠ 0 → t y ≠ 0
    · have ht : T ≠ ⊥ := (Submodule.ne_bot_iff _).mpr
        ⟨s,hs,fun h => hne (by simp [h])⟩
      apply (nonsingular_pairing C T B hc ht image nz).trans
      exact Nat.mul_le_mul (by omega) (Nat.le_succ _)
    push Not at nz
    obtain ⟨c,hc',hc0,t,ht,ht0,htc⟩ := nz
    let ev : (E →ₗ[K] Q) →ₗ[F] Q := LinearMap.applyₗ' F c
    let T₁ := T ⊓ ev.ker
    let A := V ⊓ ⨅ f : T₁, f.val.ker
    have ha (y : E) : y ∈ A ↔ y ∈ V ∧ ∀ f ∈ T₁, f y = 0 := by
      rw [mem_inf, mem_iInf]
      exact and_congr_right fun _ =>
        ⟨fun h f hf => h ⟨f,hf⟩, fun h f => h f.val f.property⟩
    have hca : c ∈ A :=
      (ha c).mpr ⟨carrier c hc',fun _ hf => hf.2⟩
    have hua : U ≤ A := by
      intro y hy
      exact (ha y).mpr ⟨huv hy, fun f hf => vanish f hf.1 y hy⟩
    have hu' : U < A := by
      refine lt_of_le_not_ge hua fun h => hc0 ?_
      exact sep.left c hc' fun f hf => vanish f hf c (h hca)
    have hav : A ≤ V := inf_le_left
    have hv' : A < V := by
      refine lt_of_le_not_ge hav fun h => ht0 ?_
      apply sep.right t ht
      intro y hy
      exact ((ha y).mp (h (carrier y hy))).2 t ⟨ht,htc⟩
    let C₁ := C ⊓ A.restrictScalars F
    have csub : C₁ ≤ C := inf_le_left
    have tsub : T₁ ≤ T := inf_le_left
    obtain ⟨C₂,dc,sc⟩ := IsModularLattice.exists_disjoint_and_sup_eq csub
    obtain ⟨T₂,dt,st⟩ := IsModularLattice.exists_disjoint_and_sup_eq tsub
    have csub' : C₂ ≤ C := le_sup_right.trans_eq sc
    have tsub' : T₂ ≤ T := le_sup_right.trans_eq st
    haveI : FiniteDimensional F C₂ := finiteDimensional_of_le csub'
    haveI : FiniteDimensional F T₂ := finiteDimensional_of_le tsub'
    have sep₁ : Separates C₁ T₂ := by
      constructor
      · intro y hy hy0
        apply sep.left y hy.1
        intro f hf
        rw [← st] at hf
        obtain ⟨g,hg,z,hz,rfl⟩ := mem_sup.mp hf
        rw [LinearMap.add_apply, ((ha y).mp hy.2).2 g hg, hy0 z hz, add_zero]
      · intro f hf hf0
        exact disjoint_def.mp dt f ⟨tsub' hf,hf0 c ⟨hc',hca⟩⟩ hf
    have sep₂ : Separates C₂ T₁ := by
      constructor
      · intro y hy hy0
        exact disjoint_def.mp dc y ⟨csub' hy,(ha y).mpr ⟨carrier y (csub' hy),hy0⟩⟩ hy
      · intro f hf hf0
        apply sep.right f hf.1
        intro y hy
        rw [← sc] at hy
        obtain ⟨v,hv,w,hw,rfl⟩ := mem_sup.mp hy
        rw [map_add, ((ha v).mp hv.2).2 f hf, hf0 w hw, add_zero]
    have du := finrank_lt_finrank_of_lt hu'
    have dv := finrank_lt_finrank_of_lt hv'
    have lower := ih (finrank K A - finrank K U) (by omega) U A hua C₁ T₂
      sep₁ (fun _ hy => hy.2) (fun f hf => vanish f (tsub' hf))
      (fun f hf y hy => image f (tsub' hf) y hy.1) rfl
    have upper := ih (finrank K V - finrank K A) (by omega) A V hav C₂ T₁
      sep₂ (fun y hy => carrier y (csub' hy))
      (fun f hf y hy => ((ha y).mp hy).2 f hf)
      (fun f hf y hy => image f hf.1 y (csub' hy)) rfl
    have hsum := Nat.add_le_add lower upper
    rw [← Nat.add_mul, show finrank K A - finrank K U + (finrank K V - finrank K A) = p
      by omega] at hsum
    have cr := complement_rank C₁ C₂ C dc sc
    have tr := complement_rank T₁ T₂ T dt st
    omega

end MovingExceptions
