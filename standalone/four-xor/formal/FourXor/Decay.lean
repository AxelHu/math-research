module

public import FourXor.Mixed

@[expose] public section

noncomputable section

namespace FourXor

open FourGame FourAnalysis

variable {G : Type*} [AddCommGroup G] {D : Diagonal G} {J K : Pairing G}
  {B : Fin 4 → Pairing G} {k : ℕ}

lemma without_local_factors (P : (D.table B).Phases) (x : G × G) :
    cis (P.target x) = (phase ∘ P.q) x *
      ((phase ∘ P.a 0) x.1 * ((phase ∘ P.a 1) x.2 *
        ((phase ∘ P.a 2) (D.u x) * (phase ∘ P.a 3) (D.v x)))) := by
  change phase ((D.table B).corrected P.q P.a x) = _
  rw [Table.corrected, Fin.sum_univ_four]
  simp only [phase_add, mul_assoc]
  rfl

omit [AddCommGroup G] in
lemma phase_bounded (f : G → Angle) : Bounded (phase ∘ f) :=
  fun x => (phase_norm (f x)).le

theorem payoff_decay [Fintype G] (P : (D.table B).Phases)
    (hb : ∀ i x y, alt (B i) x y = D.forms J K i x y)
    (hg : Gap D J K k) {C : ℕ} (hC : 0 < C) (inv : Inverse G C)
    {a b r s : G → ℂ}
    (ha : Bounded a) (hb' : Bounded b) (hr : Bounded r) (hs : Bounded s) :
    bias (AddMonoidHom.fst G G) (AddMonoidHom.snd G G) D.u D.v
      (fun x => cis (P.target x)) a b r s ≤
      (2 : ℝ) ^ (-(k : ℝ) / (8 * (C : ℝ) ^ 2)) := by
  have hAB : Coordinates (AddMonoidHom.fst G G) (AddMonoidHom.snd G G) :=
    readouts D (show (0 : Fin 4) ≠ 1 by decide)
  have hAR : Coordinates (AddMonoidHom.fst G G) D.u :=
    readouts D (show (0 : Fin 4) ≠ 2 by decide)
  have hAS : Coordinates (AddMonoidHom.fst G G) D.v :=
    readouts D (show (0 : Fin 4) ≠ 3 by decide)
  have hBR : Coordinates (AddMonoidHom.snd G G) D.u :=
    readouts D (show (1 : Fin 4) ≠ 2 by decide)
  have hBS : Coordinates (AddMonoidHom.snd G G) D.v :=
    readouts D (show (1 : Fin 4) ≠ 3 by decide)
  have hRS : Coordinates D.u D.v := readouts D (show (2 : Fin 4) ≠ 3 by decide)
  exact corrected_decay inv hC hAB hAR hAS hBR hBS hRS
    (refinement_quadratic P.law) (fun _ _ hp ht => large_rank hRS P hb hg hp ht)
    (without_local_factors P) (phase_bounded _) (phase_bounded _)
    (phase_bounded _) (phase_bounded _) ha hb' hr hs

end FourXor
