module
public import CommutingLifts.WittLayersField

/-!
# Unknown field size and recovery from a bounded window of observations
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace WittLayers

open Finset
open scoped Classical

namespace Sample

variable {P Q R f g p : ℕ} {l m a b : List ℕ}

/-- The two coordinates are measured as log orders of images under P. -/
def recordPair (P f : ℕ) (l : List ℕ) (u : ℕ) :=
  (f * tally P l (odd u), f * tally P l (even (2*u)))

def pulse (P f : ℕ) (l : List ℕ) (u : ℕ) : Prop :=
  (recordPair P f l u).1 ≠ 0 ∧ ∀ i < u, (recordPair P f l i).1 = 0

theorem onset (hu : 0 < Q) (hP : Q ≤ P) (hf : 0 < f)
    (hl : ∀ q ∈ l, eligible Q P q) (hne : l ≠ []) :
    ∃ u ≤ P/2, pulse P f l u ∧
      decode (recordPair P f l u).1 (recordPair P f l u).2 = f := by
  let x := l.max hne
  have hx : x ∈ l := List.max_mem hne
  have he := hl x hx
  have t : Top Q P x := ⟨hu, hP, he⟩
  have h : ∀ y ∈ l, eligible Q P y ∧ y ≤ x :=
    fun y hy => ⟨hl y hy, List.le_max_of_mem hy⟩
  refine ⟨P/x, Nat.div_le_div_left he.1 (by decide), ⟨?_, ?_⟩, field_degree t h hx hf⟩
  · change f * tally P l (odd (P/x)) ≠ 0
    rw [t.first h]
    exact (Nat.mul_pos hf (List.count_pos_iff.mpr hx)).ne'
  intro i hi
  simp [recordPair, Top.before h hi]

theorem mixed_degree (hu : 0 < Q) (hv : 0 < R) (hP : Q ≤ P) (hR : R ≤ P)
    (hf : 0 < f) (hg : 0 < g)
    (hl : ∀ q ∈ l, eligible Q P q) (hm : ∀ q ∈ m, eligible R P q)
    (he : ∀ u ≤ P/2, recordPair P f l u = recordPair P g m u) (hn : l ≠ []) :
    m ≠ [] ∧ f = g := by
  obtain ⟨u, hu', ⟨ha, hb⟩, hc⟩ := onset hu hP hf hl hn
  have hm' : m ≠ [] := by
    rintro rfl
    rw [he u hu'] at ha
    simp [recordPair, tally, odd] at ha
  obtain ⟨v, hv', ⟨hd, hj⟩, hk⟩ := onset hv hR hg hm hm'
  have huv : u = v := by
    rcases lt_trichotomy u v with h | h | h
    · exact (ha (by rw [he u hu']; exact hj u h)).elim
    · exact h
    exact (hd (by rw [← he v hv']; exact hb v h)).elim
  subst v
  rw [he u hu'] at hc
  exact ⟨hm', hc.symm.trans hk⟩

/-- For a pure tuple read the number of factors from the first two
residue dimensions. The total exponent Q factors as p^r times U. -/
def calibrate (p total first second : ℕ) : ℕ :=
  let r := 1 + second / first
  first * p ^ r / (p ^ r - 1) - total

theorem pure_degree (hp : 1 < p) (hf : 0 < f) {r U : ℕ} (hr : 0 < r) (hU : 0 < U) :
    let first := f * U * (p^r - 1)
    calibrate p (f * (U * p^r - 1)) first (first * (r-1)) = f := by
  have hpow : 1 < p^r := by simpa using Nat.pow_lt_pow_right hp hr
  have hpos : 0 < p^r - 1 := by omega
  have ht := Nat.mul_pos (Nat.mul_pos hf hU) hpos
  unfold calibrate
  dsimp only
  rw [Nat.mul_div_cancel_left _ ht, show 1 + (r - 1) = r by omega,
    mul_assoc, mul_comm (p^r - 1), ← mul_assoc,
    Nat.mul_div_cancel _ hpos, Nat.mul_sub, mul_one, ← mul_assoc]
  have hh : f ≤ f * U * p ^ r := by
    simpa only [mul_one] using Nat.mul_le_mul (show f ≤ f * U by
      simpa using Nat.mul_le_mul_left f hU) hpow.le
  omega

def residue (p f r U : ℕ) :=
  let first := f * U * (p^r - 1)
  (first, first * (r-1))

/-- Equality of unit profiles, bounded high readings, and the two
mod-p dimensions in the pure case determines the field and tuple. -/
theorem identify (hp : 1 < p) (hf : 0 < f) (hg : 0 < g)
    (hQ : units p 0 (truncs p l a) = Q) (hR : units p 0 (truncs p m b) = R)
    (hP : Q ≤ P) (hP' : R ≤ P)
    (hl : ∀ q ∈ l, eligible Q P q) (hm : ∀ q ∈ m, eligible R P q)
    (ha : ∀ e ∈ a, 0 < e) (hb : ∀ e ∈ b, 0 < e)
    (unit_match : ∀ s, f * (units p s (truncs p l a) - 1) =
      g * (units p s (truncs p m b) - 1))
    (pair_match : ∀ u ≤ P/2, recordPair P f l u = recordPair P g m u)
    (pure_match : l = [] → m = [] → ∃ r t U V : ℕ,
      0 < r ∧ 0 < t ∧ 0 < U ∧ 0 < V ∧ Q = U * p^r ∧ R = V * p^t ∧
      residue p f r U = residue p g t V) :
    f = g ∧ (truncs p l a).Perm (truncs p m b) := by
  subst Q R
  have hfg : f = g := by
    by_cases hn : l = []
    · by_cases hn' : m = []
      · obtain ⟨r, t, U, V, hr, ht, hU, hV, h1, h2, h3⟩ := pure_match hn hn'
        have hm0 := unit_match 0
        rw [h1, h2] at hm0
        have hcal : calibrate p (f * (U * p^r - 1)) (residue p f r U).1
            (residue p f r U).2 = f := pure_degree hp hf hr hU
        rw [hm0, h3] at hcal
        exact hcal.symm.trans (pure_degree hp hg ht hV)
      exact ((mixed_degree (units_pos _ _ _) (units_pos _ _ _) hP' hP hg hf hm hl
        (fun u hu => (pair_match u hu).symm) hn').1 hn).elim
    exact (mixed_degree (units_pos _ _ _) (units_pos _ _ _) hP hP' hf hg hl hm pair_match hn).2
  subst g
  have un (s : ℕ) : units p s (truncs p l a) = units p s (truncs p m b) := by
    have hv := Nat.mul_left_cancel hf (unit_match s)
    have hx := units_pos p s (truncs p l a)
    have hy := units_pos p s (truncs p m b)
    omega
  rw [← un 0] at hm
  refine ⟨rfl, reconstruction hp _ _ (units_pos _ _ _) hP hl hm ha hb un ?_⟩
  intro q hq
  have eq := congrArg Prod.fst (pair_match (P/q) (Nat.div_le_div_left hq.1 (by decide)))
  exact Nat.mul_left_cancel hf eq

end Sample

end WittLayers

end
end CommutingLifts
