import MobiusOverlaps.Signed

/-! Polynomial bounds per restriction, allowing arbitrary collisions
among the restricted maps. The only input about the ambient
representation is that the restriction and the normal action
jointly determine a full map. -/

noncomputable section
open Set Function
open scoped Classical
namespace MobiusOverlaps.Small

variable {I Y X : Type*}

def word {E : Type*} (f : I → E → E) {n : ℕ} (w : Fin n → I) := iter f (List.ofFn w)

abbrev Code (I : Type*) (n : ℕ) :=
  Bool × (I → ↥(Finset.Icc (-(n:ℤ)) (n:ℤ)))

def budget (m n : ℕ) := 2*(2*n+1)^m

theorem code_card [Fintype I] (n : ℕ) :
    Fintype.card (Code I n) = budget (Fintype.card I) n := by
  have e : (Finset.Icc (-(n:ℤ)) (n:ℤ)).card = 2*n+1 := by
    rw [Int.card_Icc]
    omega
  simp only [budget,Code,Fintype.card_prod,Fintype.card_bool,Fintype.card_fun,
    Fintype.card_coe,e]

theorem plane_code [Fintype I] (f : I → Plane) (n : ℕ) :
    ∃ c : (Fin n → I) → Code I n, ∀ w v, c w = c v →
      word (fun i => f i) w = word (fun i => f i) v := by
  classical
  choose b hb using fun i => plane (f i)
  have mem (w : Fin n → I) (i : I) : powers b (List.ofFn w) i ∈
      Finset.Icc (-(n:ℤ)) (n:ℤ) := by
    simpa using powers_bounds b (List.ofFn w) i
  let c (w : Fin n → I) : Code I n :=
    (parity b (List.ofFn w), fun i => ⟨_,mem w i⟩)
  refine ⟨c,fun w v h => ?_⟩
  have hc : parity b (List.ofFn w) = parity b (List.ofFn v) := congrArg Prod.fst h
  have hp : powers b (List.ofFn w) = powers b (List.ofFn v) :=
    funext fun i => congrArg (fun d : Code I n => (d.2 i).val) h
  funext z
  rw [word,word,plane_products f b hb,plane_products f b hb,hc,hp]

theorem line_code (f : I → Line) (n : ℕ) :
    ∃ c : (Fin n → I) → Bool, ∀ w v, c w = c v →
      word (fun i => f i) w = word (fun i => f i) v := by
  choose c hc using fun w : Fin n → I => line_products f (List.ofFn w)
  refine ⟨c,fun w v h => ?_⟩
  funext x
  rw [word,word,hc,hc,h]

theorem coded_fibre {A C : Type*} [Fintype C] (full : A → X) (base : A → Y)
    (code : A → C) (decode : ∀ w v, base w = base v → code w = code v → full w = full v)
    (y : Y) : (full '' {w | base w = y}).ncard ≤ Fintype.card C := by
  let F := full '' {w | base w = y}
  have rep (x : F) : ∃ w, base w = y ∧ full w = x.val := x.property
  choose a h using rep
  have inj : Injective (fun x : F => code (a x)) := by
    intro x z e
    apply Subtype.ext
    rw [←(h x).2,←(h z).2]
    exact decode _ _ ((h x).1.trans (h z).1.symm) e
  simpa only [Nat.card_coe_set_eq,Nat.card_eq_fintype_card] using
    Nat.card_le_card_of_injective _ inj

theorem plane_fibre [Fintype I] (f : I → Plane) {n : ℕ} (full : (Fin n → I) → X)
    (base : (Fin n → I) → Y)
    (split : ∀ w v, base w = base v →
      word (fun i => f i) w = word (fun i => f i) v → full w = full v) (y : Y) :
    (full '' {w | base w = y}).ncard ≤ budget (Fintype.card I) n := by
  obtain ⟨c, hc⟩ := plane_code f n
  rw [←code_card]
  exact coded_fibre full base c (fun w v e h => split w v e (hc w v h)) y

theorem line_fibre (f : I → Line) {n : ℕ} (full : (Fin n → I) → X)
    (base : (Fin n → I) → Y)
    (split : ∀ w v, base w = base v →
      word (fun i => f i) w = word (fun i => f i) v → full w = full v) (y : Y) :
    (full '' {w | base w = y}).ncard ≤ 2 := by
  obtain ⟨c,hc⟩ := line_code f n
  exact coded_fibre full base c (fun w v e h => split w v e (hc w v h)) y

end MobiusOverlaps.Small
