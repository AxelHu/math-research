import CutOverlaps.HistoryFieldLattice

/-! Descending through the possible prime denominators produces
a finite tree of tests on the complex field itself. -/
noncomputable section
open Set Filter
open scoped Classical
namespace CutOverlaps.PlaceSelect.FieldTools
namespace Denominator

theorem clear_all (n m : ℕ) (pm : 0 < m) (T : Set ℂ)
    (ok : ∀ y ∈ T, ∃ x : ℚ, algebraMap ℚ ℂ x = y ∧
      ∀ p ≥ n, p.Prime → padicNorm p (m * x) ≤ 1) : Places.Narrow T := by
  induction n generalizing m T with
  | zero =>
    apply lattice pm
    intro y hy
    obtain ⟨x,rfl,loc⟩ := ok y hy
    obtain ⟨z,eq⟩ := integer (m*x) (fun p hp => loc p (Nat.zero_le _) hp)
    refine ⟨z,?_⟩
    simpa only [map_mul,map_natCast,map_intCast] using congrArg (algebraMap ℚ ℂ) eq
  | succ p ih =>
    by_cases hp : p.Prime
    · obtain ⟨v,na,e⟩ := padic p hp
      refine .cut v (Or.inl na) (fun R => ?_)
      obtain ⟨k,key⟩ := amplify p hp v e R
      apply ih (m*p^k) (Nat.mul_pos pm (pow_pos hp.pos _))
      rintro y ⟨hy,hv⟩
      obtain ⟨x,rfl,loc⟩ := ok y hy
      refine ⟨x,rfl,?_⟩
      intro q hq prime
      letI : Fact q.Prime := ⟨prime⟩
      rcases hq.eq_or_lt with eq | lt
      · subst q
        rw [Nat.cast_mul,mul_assoc,padicNorm.mul]
        exact (mul_le_of_le_one_left (padicNorm.nonneg _) (padicNorm.of_nat _)).trans (key x hv)
      rw [Nat.mul_comm,Nat.cast_mul,mul_assoc,padicNorm.mul]
      exact (mul_le_of_le_one_left (padicNorm.nonneg _) (padicNorm.of_nat _)).trans (loc q lt prime)
    apply ih m pm
    intro y hy
    obtain ⟨x,e,loc⟩ := ok y hy
    refine ⟨x,e,fun q hq prime => loc q ?_ prime⟩
    exact hq.lt_of_ne (fun f => hp (f.symm ▸ prime))

end Denominator

theorem rational (S : Set ℚ) (h : S.Finite) :
    Places.Narrow ((algebraMap ℚ ℂ) '' (↑(Subring.closure S) : Set ℚ)) := by
  obtain ⟨n,large⟩ := Denominator.outside S h
  apply Denominator.clear_all n 1 Nat.one_pos
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨x,rfl,by simpa only [Nat.cast_one,one_mul] using large x hx⟩

end CutOverlaps.PlaceSelect.FieldTools
