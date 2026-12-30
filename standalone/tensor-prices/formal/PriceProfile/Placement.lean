module

public import PriceProfile.Volume

/-!
# Assigning legs to the arcs between labeled cuts

Number the slots by the number of cuts passed from the initial angle,
modulo the number of cuts. In a separating configuration the placement
is the identity. Any missed gap gives an adjacent collision. These
statements include the gap crossing the end of the lifted interval.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Profile

open Finset Function

variable {m n : ℕ} {τ : ℝ}

/-- The count is modulo the number of slots. All comparisons refer to
the original leg position, independently of the transfer filter. -/
def placement {σ : Type*} (x : Point σ) (z : Point (Fin (n+1))) (i : σ) : Fin (n+1) :=
  Fin.ofNat (n+1) (univ.filter fun j => z j ≤ x i).card

variable {x : Point (Fin (m+1))} {z : Point (Fin (n+1))}

theorem placement_of_missed {i : Fin (m+1)} (hx : Monotone x)
    (hz : z ∈ cube (n+1) (x 0) (x 0 + τ))
    (hmiss : ∀ j, z j ∉ Set.Ioc (x i) (right τ x i)) :
    placement x z i = placement x z (i+1) := by
  have hb (j) := hz j (Set.mem_univ j)
  unfold placement
  rcases (Fin.le_last i).eq_or_lt with he | he
  · subst i
    have ha : (univ.filter fun j => z j ≤ x (Fin.last m)) = univ := by
      refine filter_eq_self.mpr fun j _ => ?_
      by_contra! hn
      exact hmiss j ⟨hn,by rw [right_last]; exact (hb j).2⟩
    have hc : (univ.filter fun j => z j ≤ x 0) = ∅ :=
      filter_eq_empty_iff.mpr fun j _ => (hb j).1.not_ge
    rw [Fin.last_add_one,ha,hc,card_univ,Fintype.card_fin,card_empty,
      Fin.ofNat_self,Fin.ofNat_zero]
  have hle : x i ≤ x (i+1) := by
    apply hx
    rw [Fin.le_iff_val_le_val,Fin.val_add_one_of_lt he]
    exact Nat.le_succ _
  have hf : (univ.filter fun j => z j ≤ x i) = (univ.filter fun j => z j ≤ x (i+1)) := by
    refine filter_congr fun j _ => ⟨fun h => h.trans hle,fun h => ?_⟩
    by_contra! hn
    exact hmiss j ⟨hn,by rw [right_next τ x he]; exact h⟩
  rw [hf]

theorem placement_of_eachGap {z : Point (Fin (m+1))} (hx : Monotone x)
    (hz : z ∈ eachGap x (right τ x)) : placement x z = id := by
  obtain ⟨π,hπ⟩ := (gaps_disjoint hx τ).box.mp hz
  funext i
  have he (j) : z j ≤ x i ↔ π j < i := by
    have h := hπ j (by simp)
    constructor
    · intro hle
      by_contra! hn
      exact h.1.not_ge (hle.trans (hx hn))
    exact fun hlt => h.2.trans (right_le_of_lt hx τ hlt)
  have hf : (univ.filter fun j => z j ≤ x i).card = (Iio i).card := by
    refine card_bij (fun j _ => π j)
      (fun j hj => mem_Iio.mpr ((he j).mp (mem_filter.mp hj).2))
      (fun _ _ _ _ hj => π.injective hj) ?_
    intro k hk
    refine ⟨π.symm k,mem_filter.mpr ⟨mem_univ _,(he _).mpr ?_⟩,π.apply_symm_apply k⟩
    rw [π.apply_symm_apply]
    exact mem_Iio.mp hk
  unfold placement
  rw [hf,Fin.card_Iio]
  exact Fin.ext ((Fin.val_ofNat _ _).trans (Nat.mod_eq_of_lt i.isLt))

/-- The payoff dies whenever two consecutive legs are presented to one site. -/
def AdjacentZero (g : (Fin (m+1) → Fin (n+1)) → ℝ) : Prop :=
  ∀ p i, p i = p (i+1) → g p = 0

def response (g : (Fin (m+1) → Fin (n+1)) → ℝ)
    (x : Point (Fin (m+1))) (z : Point (Fin (n+1))) : ℝ :=
  contrast (fun i => i+1) g (placement x z)

theorem response_too_many (g : (Fin (m+1) → Fin (n+1)) → ℝ)
    (hlt : m < n) (x : Point (Fin (m+1))) (z : Point (Fin (n+1))) : response g x z = 0 :=
  contrast_fewer _ _ _ (by simpa only [Fintype.card_fin] using Nat.succ_lt_succ hlt)

theorem response_too_few (g : (Fin (m+1) → Fin (n+1)) → ℝ)
    (hlt : n < m) (hg : AdjacentZero g) (hx : Monotone x)
    (hz : z ∈ cube (n+1) (x 0) (x 0 + τ)) : response g x z = 0 := by
  have hmiss : ∃ i, ∀ j, z j ∉ Set.Ioc (x i) (right τ x i) := by
    by_contra! hn
    choose f hf using hn
    have hi : Injective f := by
      intro i j he
      exact gaps_disjoint hx τ i j (z (f i)) (hf i) (by rw [he]; exact hf j)
    have hc := Fintype.card_le_of_injective f hi
    rw [Fintype.card_fin,Fintype.card_fin] at hc
    omega
  obtain ⟨i,hi⟩ := hmiss
  exact contrast_collision _ _ (placement_of_missed hx hz hi) (fun p => hg p i)

theorem response_same {z : Point (Fin (m+1))} (g : (Fin (m+1) → Fin (m+1)) → ℝ)
    (hm : Even (m+1)) (hg : AdjacentZero g) (hr : g (fun i => i+1) = g id)
    (hx : Monotone x) (hz : z ∈ cube (m+1) (x 0) (x 0 + τ)) :
    response g x z = (eachGap x (right τ x)).indicator (fun _ => 2 * g id) z := by
  by_cases hs : z ∈ eachGap x (right τ x)
  · rw [Set.indicator_of_mem hs,response,placement_of_eachGap hx hs]
    exact (fin_cycle _).contrast_full (by simpa only [Fintype.card_fin] using hm) g hr
      (fun p i _ => hg p i)
  rw [Set.indicator_of_notMem hs]
  have hmiss : ∃ i, ∀ j, z j ∉ Set.Ioc (x i) (right τ x i) := by
    by_contra! hn
    exact hs hn
  obtain ⟨i,hi⟩ := hmiss
  exact contrast_collision _ _ (placement_of_missed hx hz hi) (fun p => hg p i)

end PhasePrices.Profile
