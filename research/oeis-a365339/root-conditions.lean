import OMAReductions.R_oeis_a365339_R1_H2_R1_H2_R1
import OMAReductions.R_oeis_a365339_R1_H2_R1_H3_R1_H1_R1

/-!
# Necessary and sufficient conditions for the Pollack–Pomerance–Treviño conjecture

The two finite inequalities are discharged by the existing lower-bound witness
at 31,957 and the new decreasing-row certificate at 50,000. The second theorem
substitutes a consequence of the published RH prime-gap estimate and of the
finite maximal-gap table for the singleton condition.
-/

namespace A365339Conditions

open OMA.S_oeis_a365339

abbrev Formula : Prop := ∀ n : ℕ, 31957 ≤ n → g n = Nat.primeCounting n + 64
abbrev FiniteValues : Prop := OMA.R_oeis_a365339_R1.H1 ∧ OMA.R_oeis_a365339_R1_H2_R1.H1
abbrev Shadow : Prop := OMA.R_oeis_a365339_R1_H2_R1_H2_R1.H1
abbrev SmallPrimeRuns : Prop := OMA.R_oeis_a365339_R1_H2_R1_H2_R1.H2
abbrev OddSingletons : Prop := OMA.R_oeis_a365339_R1_H2_R1_H3_R1.H1
abbrev ConnectedRuns : Prop := OMA.R_oeis_a365339_R1_H2_R1_H3_R1.H2

theorem four_conditions :
    Formula ↔ FiniteValues ∧ (Shadow ∧ SmallPrimeRuns) ∧ OddSingletons ∧ ConnectedRuns := by
  constructor
  · intro h
    exact ⟨⟨(h 31957 le_rfl).ge, (h 50000 (by decide)).le⟩,
      OMA.R_oeis_a365339_R1_H2_R1_H2_R1.necessary_hypotheses h,
      OMA.R_oeis_a365339_R1_H2_R1_H3_R1.necessary_hypotheses h⟩
  · rintro ⟨⟨seed, finite⟩, ⟨shadow, small⟩, odd, runs⟩
    exact OMA.R_oeis_a365339_R1.main seed (OMA.R_oeis_a365339_R1_H2_R1.main finite
      (OMA.R_oeis_a365339_R1_H2_R1_H2_R1.main shadow small)
      (OMA.R_oeis_a365339_R1_H2_R1_H3_R1.main odd runs))

/-- Equal factors are included. The cofactor bound is the explicit
one obtained from Carneiro–Milinovich–Soundararajan, Theorem 5. -/
def LargeSemiprimes : Prop := ∀ p q : ℕ, p.Prime → q.Prime → p ≤ q → Odd (p*q) →
  4*10^18 < p*q → 50000 < (p*q).totient+1 →
  (q:ℝ) ≤ (22/25:ℝ)*Real.sqrt (p*q : ℕ)*Real.log (p*q : ℕ)+2 →
  ∃ r, (p*q).totient+1 < r ∧ r < p*q ∧ r.Prime

theorem four_conditions_with_prime_gaps
    (short : OMA.R_oeis_a365339_R1_H2_R1_H3_R1_H1_R1.H1)
    (tabulated : ∀ n : ℕ, 10 ≤ n → ¬ n.Prime → n ≤ 4*10^18 →
      ∃ r, n.totient+1 < r ∧ r < n ∧ r.Prime) :
    Formula ↔ FiniteValues ∧ (Shadow ∧ SmallPrimeRuns) ∧ LargeSemiprimes ∧ ConnectedRuns := by
  rw [four_conditions]
  constructor
  · rintro ⟨finite, bulk, single, runs⟩
    refine ⟨finite, bulk, ?_, runs⟩
    intro p q pp qq _ odd _ cut _
    exact single _ cut odd (Nat.not_prime_mul pp.ne_one qq.ne_one)
  · rintro ⟨finite, bulk, semi, runs⟩
    refine ⟨finite, bulk, OMA.R_oeis_a365339_R1_H2_R1_H3_R1_H1_R1.main short ?_, runs⟩
    intro p q pp qq order odd cut bound
    by_cases large : 4*10^18 < p*q
    · exact semi p q pp qq order odd large cut bound
    · exact tabulated _ (by have := Nat.totient_le (p*q); omega)
        (Nat.not_prime_mul pp.ne_one qq.ne_one) (by omega)

end A365339Conditions

#print axioms A365339Conditions.four_conditions
#print axioms A365339Conditions.four_conditions_with_prime_gaps
