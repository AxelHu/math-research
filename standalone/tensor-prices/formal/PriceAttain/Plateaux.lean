module

public import PriceAttain.Maximum

/-! Realization of each allowed plateau on a projective connected readout list. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Attain

open PhasePrices.Polar PhasePrices.Witt.Path Finset
open scoped Classical

variable {K : Type*} [Field K] {X : Type*} [Fintype X] {m d n r p a : ℕ}

open PhasePrices.Spectrum

variable [NeZero a]

def Allowed (p a m d n : ℕ) [NeZero a] : Prop :=
  2 ≤ d ∧ d ≤ n ∧ n ≡ d [MOD p-1] ∧
    (n ≤ upper p a d ∨ 2 ≤ m ∧ n ≤ d + p^a - 1)

theorem Allowed.clip (h : Allowed p a m d n) : Allowed p a (min m 2) d n := by
  simpa [Allowed] using h

theorem Allowed.possible (h : Allowed p a m d n) : Possible p a m d n :=
  ⟨h.2.1,d,h.1,le_rfl,h.2.2⟩

def Model (K : Type*) [Field K] (p m : ℕ) (h : ℕ → ℕ) : Prop :=
  ∃ (Y : Type) (_ : Fintype Y) (S : Finset (Y → K)),
    2 ≤ Fintype.card Y ∧ Frame S ∧ Supports S p m h

theorem model_scalar [NeZero m] {S : Finset (X → K)}
    {f : (X → K) → UnitAddCircle} (hf : Plateau (fun j : S => formOf j.val) f d n)
    (hn : 0 < n) (ht : ∀ x, p • f x = 0) :
    Supports S p m (plateau d n) := by
  refine ⟨f ∘ first m _,fun _ => ht _,?_⟩
  apply (profile_plateau hf hn).pull _ (constant m _)
  · exact fun j => ⟨j,first m K,fun _ => rfl⟩
  · exact fun j => ⟨j,constant m K,fun _ => rfl⟩
  exact fun _ => rfl

theorem model_both (hm : 2 ≤ m) {S : Finset (X → K)}
    {f : (X → K) × (X → K) → UnitAddCircle}
    (hf : Plateau (fun j : S => twoReadout j.val) f d n)
    (hn : 0 < n) (ht : ∀ x, p • f x = 0) :
    Supports S p m (plateau d n) := by
  refine ⟨f ∘ both hm _,fun _ => ht _,?_⟩
  apply (profile_plateau hf hn).pull _ (repeatSecond m _)
  · exact fun j => ⟨j,both hm K,fun _ => rfl⟩
  · intro j
    refine ⟨j, repeatSecond m K, ?_⟩
    intro y
    funext i
    change formOf j.val (if i.val = 0 then y.1 else y.2) =
      if i.val = 0 then formOf j.val y.1 else formOf j.val y.2
    split <;> rfl
  exact fun _ => rfl

variable [Fintype K] [hp : Fact p.Prime] [CharP K p]

theorem model_color (hm : 2 ≤ m) (ha : Fintype.card K = p^a) (hd : 2 ≤ d)
    (hl : d < n) (he : n ≡ d [MOD p-1]) (hu : n ≤ d + p^a - 1) :
    Model K p m (plateau d n) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨S,hs,_,hc⟩ := reduce_rows (fun _ : Fin n → K => True)
  have hstar : Star S 0 := fun _ v hv _ => hc v hv trivial
  have hfull : FullRows (fun j : S => j.val) := by
    intro v
    have hav : Available S v := by
      by_cases hz : v = 0
      · rw [hz]
        exact available_zero hstar.nonempty
      exact hc _ hz trivial
    obtain ⟨u,hv,z,hz⟩ := hav
    exact ⟨⟨u,hv⟩,z,hz⟩
  obtain ⟨ψ,hψ⟩ := phase_character (p := p) (K := K)
  have hψ' : ψ ≠ 0 := fun h => hψ (by rw [h]; rfl)
  obtain ⟨w,hw⟩ := color_plateau ha hd hl he hu
  obtain ⟨hf,hlow,hp⟩ := hw (fun j : S => j.val) ψ hψ'
  refine ⟨Fin n,inferInstance,S,by rw [Fintype.card_fin]; omega,⟨hs,_,hstar⟩,?_⟩
  refine model_both hm (f := ψ ∘ colorValue p w) ⟨hf,hlow,?_⟩ (by omega)
    (fun _ => p_torsion ψ _)
  intro j hj
  obtain ⟨h₁,h₂,h₃⟩ := hp j hj
  exact ⟨h₁,h₂,fun h => h₃ h hfull⟩

variable [NeZero m]

theorem model_path (ha : Fintype.card K = p^a) (hd : 2 ≤ d)
    (hl : d < n) (he : n ≡ d [MOD p-1]) (hu : n ≤ upper p a d) :
    Model K p m (plateau d n) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨w,_,hw⟩ := scalar_plateau ha (by omega : 0 < d) hl he hu
  obtain ⟨S,hs,hpair,hc,hj⟩ := path_alphabet (K := K) (p := p)
    (by rw [Fintype.card_fin]; omega) w
  obtain ⟨ψ,hψ⟩ := phase_character (p := p) (K := K)
  have hψ' : ψ ≠ 0 := fun h => hψ (by rw [h]; rfl)
  have hh := hw _ hc (fun j => hj j.val j.property) 0 ψ hψ'
  have hy : 2 ≤ Fintype.card (Fin a × Fin n) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    exact (show 2 ≤ n by omega).trans (Nat.le_mul_of_pos_left _ (NeZero.pos a))
  refine ⟨Fin a × Fin n,inferInstance,S,hy,⟨hs,0,fun i => hpair 0 i⟩,?_⟩
  exact model_scalar hh (by omega) (fun _ => p_torsion ψ _)

theorem model_equal (hd : 2 ≤ d) : Model K p m (plateau d d) := by
  obtain ⟨Y,hY,S,f,hy,hs,ht,hf⟩ := equal_orders (K := K) (p := p) (m := m) hd
  exact ⟨Y,hY,S,hy,hs,f,ht,profile_plateau (hf.plateau_self (by omega)) (by omega)⟩

theorem plateau_model (ha : Fintype.card K = p^a) (h : Allowed p a m d n) :
    Model K p m (plateau d n) := by
  obtain ⟨hd,hl,he,hu⟩ := h
  rcases hl.eq_or_lt with h | h
  · subst n
    exact model_equal hd
  rcases hu with hu|⟨hm,hu⟩
  · exact model_path ha hd h he hu
  exact model_color hm ha hd h he hu

end PhasePrices.Attain
