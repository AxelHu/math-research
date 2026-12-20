import BoundedRemainder

/-! Four exact finite interfaces. The named statements below are
checked independently of the examples. -/

open BoundedRemainder Finset

variable {Ω : Type*} {s : Finset Ω} {w : Ω → ℝ}

example (hw : ∀ x ∈ s, 0 < w x) (hn : mass s w = 1)
    {k r : ℕ} (hk : 0 < k) (hr : k ≤ r) (X : Ω → ℝ)
    (hx : ∀ x ∈ s, 0 ≤ X x ∧ X x < 1) {a C : ℝ} (ha : 0 ≤ a)
    (h : let R := ⌈(r:ℝ) / k⌉₊
         a * Real.log R - C ≤ Real.log R - entropy s w (imageGrid k R ∘ X)) :
    a * Real.log ((r:ℝ) / k) - (C + 2 * Real.log 2) ≤
      Real.log r - entropy s w (grid r ∘ X) :=
  grid_deficit hw hn hk hr X hx ha h

example (hw : ∀ x ∈ s, 0 < w x) {p p₀ m a : ℕ} (hp : 0 < p)
    (hp₀ : 0 < p₀) (hd : p₀ ∣ p) (hc : Nat.Coprime p₀ a)
    {R R' : Ω → ℕ} (Z : Ω → ℕ) (hr : ∀ x ∈ s, R x < p^m)
    (h : ∀ x ∈ s, R' x ≡ a*R x + Z x [MOD p^m])
    (hstat : SameLaw s w R R') :
    ∑ n ∈ range m, ∑ x ∈ s,
      w x * (digitProfile s w R p p₀ n x - digitProfile s w R' p p₀ n x)^2 ≤
      16 * p₀ * info s w R Z :=
  transport_moment hw hp hp₀ hd hc Z hr h hstat

example (hw : ∀ x ∈ s, 0 < w x) {p p₀ m a : ℕ} (hp : 0 < p)
    (hp₀ : 0 < p₀) (hd : p₀ ∣ p) (hc : Nat.Coprime p₀ a)
    {R R' : Ω → ℕ} (Z : Ω → ℕ) (hr : ∀ x ∈ s, R x < p^m)
    (h : ∀ x ∈ s, R' x ≡ a*R x + Z x [MOD p^m])
    (hstat : SameLaw s w R R') (E : Ω → Bool)
    {δ : ℝ} (hδ : ShiftCost (cell s E true) w R R' δ) :
    let t := cell s E true
    let F := wordProfile t w R p p₀
    ∑ n ∈ range m, ∑ x ∈ t, w x * (F n (R x) - F n (R' x))^2 ≤
      48 * p₀ * info s w R Z + 24 * p₀ * mass s w * Real.log 2 +
      3 * m * (Real.log p₀)^2 * δ :=
  word_transport hw hp hp₀ hd hc Z hr h hstat E hδ

example (hw : ∀ x ∈ s, 0 < w x) (hn : mass s w = 1)
    {p₀ p₁ q m j : ℕ} (h₀ : 1 < p₀) (h₁ : 0 < p₁)
    (hc : Nat.Coprime p₀ q) (hm : 0 < m)
    {R R' : Ω → ℕ} (Z : Ω → ℕ) (hr : ∀ x ∈ s, R x < (p₀*p₁)^m)
    (h : ∀ x ∈ s, R' x ≡ q^j*R x + Z x [MOD (p₀*p₁)^m])
    (hstat : SameLaw s w R R') :
    let K := Real.log (((p₀*p₁)^m : ℕ):ℝ)
    let L := (m:ℝ) * Real.log p₀
    let c := localInfo s w R K
    let c' := localInfo s w R' K
    L * (∑ x ∈ s, w x * |c x-c' x|) ≤
      2 * ((L + 2*K) * defect s w c + info s w R Z + Real.log 2 + 1) :=
  stability hw hn h₀ h₁ hc hm Z hr h hstat

#check BoundedRemainder.central_label
#check BoundedRemainder.ray_denominator
#check BoundedRemainder.short_run
#check BoundedRemainder.entropy_upper
#check BoundedRemainder.info_event
#check BoundedRemainder.projected_joint
#check BoundedRemainder.mismatch
#check BoundedRemainder.reverse_chain
#check BoundedRemainder.digit_transport
#check BoundedRemainder.entropy_kl
#check BoundedRemainder.profile_moment
#check BoundedRemainder.restriction_moment
#check BoundedRemainder.restricted_transport
#check BoundedRemainder.low_info_cost
#check BoundedRemainder.haar_end
#check BoundedRemainder.atom_end

#print axioms BoundedRemainder.grid_deficit
#print axioms BoundedRemainder.transport_moment
#print axioms BoundedRemainder.word_transport
#print axioms BoundedRemainder.stability
