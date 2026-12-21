import CutOverlaps.FactorCode

/-! All spellings with the same ordered linear parts use
one common dictionary. Unrealized lists can be assigned
the zero dictionary. -/

noncomputable section
open MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Dictionary.Affine

variable {A E : Type*} [Nonempty A] [AddCommMonoid E]
    (f : A → AddMonoid.End E) (c : A → E) (b t : ℕ)

def dictionary (u : Fin t → AddMonoid.End E) : Fin t × Word A b → E :=
  if h : ∃ w : Word A (t*b), factors f b t w = u then vectors f c b t h.choose
  else 0

def projected (q : Law (Word A (t*b))) : Law E where
  size := q.size
  mass := q.mass
  prob := q.prob
  full := q.full
  value i := point f c (t*b) (extend (q.value i))

theorem supports (q : Law (Word A (t*b))) :
    Dictionary.Supported (dictionary f c b t) (projected f c b t q)
      (fun i => factors f b t (q.value i)) := by
  intro i
  let u := factors f b t (q.value i)
  have h : ∃ w : Word A (t*b), factors f b t w = u := ⟨q.value i,rfl⟩
  change ∃ S, point f c (t*b) (extend (q.value i)) =
    ∑ j ∈ S, dictionary f c b t u j
  rw [dictionary,dif_pos h]
  exact representation f c h.choose_spec.symm

end CutOverlaps.Dictionary.Affine
