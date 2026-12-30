module

public import FourGame.CompressedState
public import FourGame.Diagonal

@[expose] public section

/-!
# The four-player game from three perfect alternating pairings

The two assumptions besides finiteness are explicit. J and K must be
perfect alternating pairings, and J+K must be perfect. The construction
chooses M, the four Weyl multipliers, and the normalized target.
The theorem includes all six pairwise bijections, the dimension formula
and the perfect Born-rule strategy for every input.
-/

noncomputable section

namespace FourGame

variable {G : Type*} [AddCommGroup G] {J K : Pairing G}

def Symplectic.duality (h : Symplectic J) : G ≃+ (G →+ Angle) :=
  AddEquiv.ofBijective J h.perfect

namespace Diagonal

variable (D : Diagonal G)

def questions : Fin 4 → (G × G) →+ G :=
  ![AddMonoidHom.fst G G, AddMonoidHom.snd G G, D.u, D.v]

theorem independent [Finite G] {i j : Fin 4} (hij : i ≠ j) :
    Function.Bijective (fun x => (D.questions i x, D.questions j x)) :=
  D.pair_bijective (fun _ => 0) hij

theorem self_adjoint (hJ : Symplectic J) (hK : Symplectic K)
    (hl : ∀ x y, K x y = J (D.M x) y) (x y : G) :
    K x y = J x (D.M y) := by
  rw [hK.skew x y, hl y x, hJ.skew (D.M y), neg_neg]

theorem right_perfect (hJ : Symplectic J) (hK : Symplectic K)
    (hl : ∀ x y, K x y = J (D.M x) y) :
    Symplectic (D.rightForm J K) := by
  have hr := D.self_adjoint hJ hK hl
  have he : D.rightForm J K = K.comp D.U.toAddMonoidHom := by
    apply AddMonoidHom.ext
    intro x
    apply AddMonoidHom.ext
    intro y
    change J (D.M x) (D.M y) + K x y = K (D.U x) y
    rw [D.hU, map_add K, AddMonoidHom.add_apply, hr (D.M x), add_comm]
  constructor
  · intro x
    change J (D.M x) (D.M x) + K x x = 0
    rw [hJ.alternating, hK.alternating, zero_add]
  rw [he]
  exact hK.perfect.comp D.U.bijective

theorem all_perfect (hJ : Symplectic J) (hK : Symplectic K)
    (hs : Function.Bijective (J+K : Pairing G))
    (hl : ∀ x y, K x y = J (D.M x) y) (i : Fin 4) : Symplectic (D.forms J K i) := by
  fin_cases i
  · exact hJ
  · exact hK
  · show Symplectic (J+K)
    refine ⟨fun x => ?_, hs⟩
    simp only [AddMonoidHom.add_apply, hJ.alternating, hK.alternating, add_zero]
  exact D.right_perfect hJ hK hl

/-- Start with any specified diagonal coordinates satisfying the textbook
formula. The phase data keep their dependence on all four polarizations. -/
theorem choose_game [Fintype G] (hJ : Symplectic J) (hK : Symplectic K)
    (hs : Function.Bijective (J+K : Pairing G))
    (hl : ∀ x y, K x y = J (D.M x) y) :
    ∃ (B : Fin 4 → Pairing G) (P : (D.table B).Phases),
      (∀ i x y, alt (B i) x y = D.forms J K i x y) ∧
      (D.table B).Compatible ∧ Nonempty (D.table B).Compression ∧
      PerfectFor (Bool × WeylBasis G) D.questions (fun x => cis (P.target x)) := by
  choose B hB using fun i => (D.all_perfect hJ hK hs hl i).polarize
  have ha := fun i => (hB i).1
  have hc := D.compatible hl (D.self_adjoint hJ hK hl) ha
  obtain ⟨C⟩ := Table.compression (T := D.table B) (fun i => (hB i).2)
  obtain ⟨P⟩ := (D.table B).has_phases hc
  exact ⟨B,P,ha,hc,⟨C⟩,C.perfect P hc⟩

end Diagonal

theorem diagonal_exists (hJ : Symplectic J) (hK : Symplectic K)
    (hs : Function.Bijective (J+K : Pairing G)) :
    ∃ D : Diagonal G, ∀ x y, K x y = J (D.M x) y := by
  let M := hK.duality.trans hJ.duality.symm
  let U := (AddEquiv.ofBijective (J+K : Pairing G) hs).trans hJ.duality.symm
  have hm (x) : J (M x) = K x := hJ.duality.apply_symm_apply _
  have hu (x) : J (U x) = J x + K x := hJ.duality.apply_symm_apply _
  have eqn (x) : U x = x + M x := by
    apply hJ.perfect.1
    rw [hu, map_add, hm]
  exact ⟨⟨M,U,eqn⟩, fun x y => DFunLike.congr_fun (hm x).symm y⟩

theorem four_player [Fintype G] (hJ : Symplectic J) (hK : Symplectic K)
    (hs : Function.Bijective (J+K : Pairing G)) :
    ∃ (D : Diagonal G) (B : Fin 4 → Pairing G) (P : (D.table B).Phases),
      (∀ x y, K x y = J (D.M x) y) ∧
      (∀ i x y, alt (B i) x y = D.forms J K i x y) ∧
      (∀ i j, i ≠ j →
        Function.Bijective (fun x => (D.questions i x, D.questions j x))) ∧
      (Nat.card G).sqrt ^ 2 = Nat.card G ∧
      Fintype.card (Bool × WeylBasis G) = 2 * (Nat.card G).sqrt ∧
      PerfectFor (Bool × WeylBasis G) D.questions (fun x => cis (P.target x)) := by
  obtain ⟨D,hl⟩ := diagonal_exists hJ hK hs
  obtain ⟨B,P,hB,_,_,hp⟩ := D.choose_game hJ hK hs hl
  exact ⟨D,B,P,hl,hB,fun _ _ hij => D.independent hij,hJ.square,by simp [WeylBasis],hp⟩

end FourGame
