module

public import PriceDescent.Colors
public import PriceDescent.Polarization

/-! Place the exchange on as many slots as its two colors and the
untouched rows permit. Each exchange can subsequently be coarsened. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Polar

open Finset
variable {I : Type*} [Fintype I] [DecidableEq I] {d r : ℕ}

def placement (a : I → Fin d) (b : Fin d) (t : Finset I) (i : I) : Fin d :=
  if i ∈ t then b else a i

/-- All x-axes in the exchange use slot a j. All y-axes use slot b.
Each unaffected row can occupy a separate slot. -/
theorem exchange_placement (s : Finset I) (j : I) (hs : s.Nonempty) (hj : j ∉ s)
    (hd : Fintype.card I - s.card + 1 = d) :
    ∃ (a : I → Fin d) (b : Fin d), (∀ i ∈ s, a i = a j) ∧
      Function.Surjective (placement a b {j}) ∧ Function.Surjective (placement a b s) := by
  have he : Fintype.card (Option ↥(sᶜ)) = Fintype.card (Fin d) := by
    rw [Fintype.card_option,Fintype.card_coe,card_compl,Fintype.card_fin,hd]
  let e := Fintype.equivOfCardEq he
  let a := fun i : I =>
    if hi : i ∈ sᶜ then if i = j then e none else e (some ⟨i,hi⟩) else e none
  let b := e (some ⟨j,mem_compl.mpr hj⟩)
  have hj' : a j = e none := by simp [a]
  have h₁ (i : I) (hi : i ∈ s) : a i = e none := by simp [a,hi]
  have h₂ (i : ↥(sᶜ)) (hi : i.val ≠ j) : a i = e (some i) := by
    rw [show a i = _ from dite_eq_left i.property,ite_eq_right hi]
  obtain ⟨t,ht⟩ := hs
  have htj : t ≠ j := fun h => hj (h ▸ ht)
  refine ⟨a,b,fun i hi => (h₁ i hi).trans hj'.symm,?_,?_⟩
  · intro v
    obtain ⟨_|i,rfl⟩ := e.surjective v
    · exact ⟨t,by simp [placement,htj,h₁ t ht]⟩
    by_cases hi : i.val = j
    · refine ⟨j,?_⟩
      have h : i = (⟨j,mem_compl.mpr hj⟩ : ↥(sᶜ)) := Subtype.ext hi
      rw [h,placement,ite_eq_left (mem_singleton_self j)]
    · exact ⟨i,by rw [placement,ite_eq_right (mt mem_singleton.mp hi),h₂ i hi]⟩
  · intro v
    obtain ⟨_|i,rfl⟩ := e.surjective v
    · exact ⟨j,by rw [placement,ite_eq_right hj,hj']⟩
    by_cases hi : i.val = j
    · refine ⟨t,?_⟩
      have h : i = (⟨j,mem_compl.mpr hj⟩ : ↥(sᶜ)) := Subtype.ext hi
      rw [h,placement,ite_eq_left ht]
    · exact ⟨i,by rw [placement,ite_eq_right (mem_compl.mp i.property),h₂ i hi]⟩

theorem exchange_placement_le (s : Finset I) (j : I) (hs : s.Nonempty) (hj : j ∉ s)
    (hr : 0 < r) (hle : r ≤ Fintype.card I - s.card + 1) :
    ∃ (a : I → Fin r) (b : Fin r), (∀ i ∈ s, a i = a j) ∧
      Function.Surjective (placement a b {j}) ∧ Function.Surjective (placement a b s) := by
  obtain ⟨a,b,ha,hj',hs'⟩ := exchange_placement s j hs hj rfl
  let u : Fin (Fintype.card I - s.card + 1) → Fin r :=
    fun i => if h : i.val < r then ⟨i.val,h⟩ else ⟨0,hr⟩
  have hu : Function.Surjective u := by
    intro i
    exact ⟨i.castLE hle,by simp [u]⟩
  have he (t : Finset I) :
      placement (u ∘ a) (u b) t = u ∘ placement a b t := by
    funext i
    by_cases hi : i ∈ t <;> simp [placement,hi]
  refine ⟨u ∘ a,u b,fun i hi => congrArg u (ha i hi),?_,?_⟩
  · rw [he]
    exact hu.comp hj'
  · rw [he]
    exact hu.comp hs'

variable {K : Type*} [Field K] [Fintype K] {p : ℕ} [hp : Fact p.Prime]
local notation "O" => WittVector p K

def placed (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [Fintype K]
    (w : I → ℕ) (a : I → Fin d) (b : Fin d) (t : Finset I) :
    Table (WittVector p K) (Fin d → (I → K) × (I → K)) :=
  blockTable p (fun i => (slot _ (placement a b t i)).comp (colorAxis t i)) w

theorem polar_placed (w : I → ℕ) (a : I → Fin d) (b : Fin d) (t : Finset I)
    (ht : Function.Surjective (placement a b t)) :
    polar O d (placed p K w a b t) = blockTable p (colorAxis t) w := by
  simp only [placed,blockTable,← push_push]
  exact polar_onto _ ht _ (fun _ => push_aug _ (Witt.theta_mem _ _ _))

theorem placed_projection (w : I → ℕ) (c : I → K) (a : I → Fin d) (b : Fin d) (t : Finset I) :
    push O (axes d (twoReadout c)) (placed p K w a b t) =
      WittVector.teichmuller p (∏ i, c i ^ p ^ w i) •
        ∏ i, push O ((slot _ (placement a b t i)).comp (colorOut K t i))
          (Witt.theta p K (p ^ w i)) := by
  simp only [placed,blockTable,map_prod,push_push,← AddMonoidHom.comp_assoc,axes_slot]
  simp only [AddMonoidHom.comp_assoc,twoReadout_axis]
  simp only [← push_push,Witt.eigen (pow_pos hp.out.pos _),push_scale,prod_smul,map_pow]

/-- The two placed products still have equal images under each joint
readout. The untouched slots can differ from both exchanged slots. -/
theorem placed_balanced (w : I → ℕ) (c : I → K) (s : Finset I) (j : I)
    (hs : s.Nonempty) (hj : j ∉ s)
    (he : Witt.ExponentsEq K (∑ i ∈ s, p ^ w i) (p ^ w j))
    (a : I → Fin d) (b : Fin d) (ha : ∀ i ∈ s, a i = a j) :
    push O (axes d (twoReadout c)) (placed p K w a b {j} - placed p K w a b s) = 0 := by
  rw [map_sub,sub_eq_zero,placed_projection,placed_projection]
  obtain ⟨z,hz⟩ := theta_collapse w s hs _ he
  let f := fun v : Fin d => (slot (K × K) v).comp (AddMonoidHom.inl _ _)
  let g := (slot (K × K) b).comp (AddMonoidHom.inr _ _)
  let θ := fun i => Witt.theta p K (p ^ w i)
  have hout (t : Finset I) (i : I) :
      push O ((slot _ (placement a b t i)).comp (colorOut K t i)) (Witt.theta p K (p ^ w i)) =
        if i ∈ t then push O g (θ i) else push O (f (a i)) (θ i) := by
    unfold placement colorOut
    split <;> rfl
  simp only [hout]
  congr 1
  refine exchange_products (fun i => push O (f (a i)) (θ i))
    (fun i => push O g (θ i)) s j hj ?_
  have eq : (∏ i ∈ s, push O (f (a i)) (θ i)) = ∏ i ∈ s, push O (f (a j)) (θ i) :=
    prod_congr rfl fun i hi => by rw [ha i hi]
  rw [eq,← map_prod,← map_prod]
  unfold θ
  rw [hz,push_scale,push_scale,smul_mul_assoc,smul_mul_assoc,mul_comm (push O (f (a j)) _)]

end PhasePrices.Polar
