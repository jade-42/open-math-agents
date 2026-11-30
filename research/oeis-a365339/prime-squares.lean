import OMAReductions.R_oeis_a365339_R1_H2_R1

open Finset OMA.S_oeis_a365339 OMA.R_oeis_a365339_R1_H2_R1

namespace A365339Gap
/-- An exact tail would force a prime above φ(n)+1 and at most n whenever
there is room to append n to an optimum up to φ(n)+1. -/
theorem required_prime (tail : ∀ t : ℕ, 31957 ≤ t → g t = Nat.primeCounting t + 64)
    {n : ℕ} (start : 31957 ≤ n.totient + 1) (room : n.totient + 1 < n) :
    ∃ q, n.totient + 1 < q ∧ q ≤ n ∧ q.Prime := by
  let t := n.totient + 1
  let sizes := {k | ∃ A : Finset ℕ, A ⊆ Icc 1 t ∧
    MonotoneOn Nat.totient (A : Set ℕ) ∧ A.card = k}
  have nonempty : sizes.Nonempty := by
    refine ⟨0, ∅, empty_subset _, ?_, rfl⟩
    intro x hx
    simp at hx
  have bdd : BddAbove sizes := by
    refine ⟨(Icc 1 t).card, ?_⟩
    rintro k ⟨A, hA, _, rfl⟩
    exact card_le_card hA
  obtain ⟨A, hA, mono, card⟩ := Nat.sSup_mem nonempty bdd
  change A.card = g t at card
  have before {x} (hx : x ∈ A) : x ≤ n.totient + 1 := (mem_Icc.mp (hA hx)).2
  have fresh : n ∉ A := fun hn => room.not_ge (before hn)
  have sub : insert n A ⊆ Icc 1 n := by
    intro x hx
    rcases mem_insert.mp hx with rfl | ha
    · exact mem_Icc.mpr ⟨by omega, le_rfl⟩
    · exact mem_Icc.mpr ⟨(mem_Icc.mp (hA ha)).1, (before ha).trans room.le⟩
  have inc : MonotoneOn Nat.totient (↑(insert n A) : Set ℕ) := by
    intro x hx y hy le
    rcases mem_insert.mp hx with rfl | hxA
    · rcases mem_insert.mp hy with rfl | hyA
      · exact le_rfl
      · exact ((before hyA).trans_lt room |>.not_ge le).elim
    · rcases mem_insert.mp hy with rfl | hyA
      · have h := before hxA
        by_cases h2 : 1 < x
        · have hphi := Nat.totient_lt x h2
          omega
        · exact (Nat.totient_le x).trans (by omega)
      · exact mono hxA hyA le
  have grow := card_le_g sub inc
  rw [card_insert_of_notMem fresh, card, tail t start, tail n (by omega)] at grow
  have counts : Nat.count Nat.Prime (t+1) < Nat.count Nat.Prime (n+1) := by
    change Nat.primeCounting t < Nat.primeCounting n
    omega
  obtain ⟨q, hq, prime⟩ := Nat.exists_of_count_lt_count counts
  obtain ⟨l, u⟩ := hq
  exact ⟨q, l, by omega, prime⟩

/-- The prime-square case of the obstruction in Tao, section 4.1. The
explicit threshold 181 comes from 181·180+1 ≥ 31957. -/
theorem prime_before_square (tail : ∀ t : ℕ, 31957 ≤ t → g t = Nat.primeCounting t + 64)
    {p : ℕ} (hp : p.Prime) (large : 181 ≤ p) :
    ∃ q, p * (p-1) + 1 < q ∧ q < p^2 ∧ q.Prime := by
  have phi : (p^2).totient = p*(p-1) := by
    simpa using Nat.totient_prime_pow_succ hp 1
  have hcut : 31957 ≤ (p^2).totient + 1 := by
    rw [phi]
    have mul := Nat.mul_le_mul large (show 180 ≤ p-1 by omega)
    omega
  have hroom : (p^2).totient + 1 < p^2 := by
    rw [phi, pow_two]
    have eq : p*(p-1) + p = p*p := by
      conv_rhs => arg 2; rw [show p = (p-1)+1 by omega]
      rw [Nat.mul_add, Nat.mul_one]
    omega
  obtain ⟨q, l, u, prime⟩ := required_prime tail hcut hroom
  rw [phi] at l
  have ne : q ≠ p^2 := by
    rintro rfl
    exact (Nat.Prime.not_prime_pow (by decide : 2 ≤ 2)) prime
  exact ⟨q, l, by omega, prime⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- For all primes p ≥ 3, the exact tail would imply the lower half of
Oppermann's conjecture at p. Small prime squares use explicit witnesses. -/
theorem oppermann_at_primes
    (tail : ∀ t : ℕ, 31957 ≤ t → g t = Nat.primeCounting t + 64)
    {p : ℕ} (hp : p.Prime) (lower : 3 ≤ p) :
    ∃ q, p*(p-1) < q ∧ q < p^2 ∧ q.Prime := by
  by_cases large : 181 ≤ p
  · obtain ⟨q, l, h, prime⟩ := prime_before_square tail hp large
    exact ⟨q, by omega, h, prime⟩
  let small : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179]
  have complete : (List.range 181).all (fun a => !(decide (3 ≤ a ∧ a.Prime)) ||
      small.contains a) = true := by decide +kernel
  have member := List.all_eq_true.mp complete p (List.mem_range.mpr (by omega))
  simp only [lower, hp, and_self, decide_true, Bool.not_true, Bool.false_or,
    List.contains_iff_mem, small, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨7, by decide, by decide, by norm_num⟩
  · exact ⟨23, by decide, by decide, by norm_num⟩
  · exact ⟨43, by decide, by decide, by norm_num⟩
  · exact ⟨113, by decide, by decide, by norm_num⟩
  · exact ⟨157, by decide, by decide, by norm_num⟩
  · exact ⟨277, by decide, by decide, by norm_num⟩
  · exact ⟨347, by decide, by decide, by norm_num⟩
  · exact ⟨509, by decide, by decide, by norm_num⟩
  · exact ⟨821, by decide, by decide, by norm_num⟩
  · exact ⟨937, by decide, by decide, by norm_num⟩
  · exact ⟨1361, by decide, by decide, by norm_num⟩
  · exact ⟨1657, by decide, by decide, by norm_num⟩
  · exact ⟨1811, by decide, by decide, by norm_num⟩
  · exact ⟨2179, by decide, by decide, by norm_num⟩
  · exact ⟨2767, by decide, by decide, by norm_num⟩
  · exact ⟨3433, by decide, by decide, by norm_num⟩
  · exact ⟨3671, by decide, by decide, by norm_num⟩
  · exact ⟨4423, by decide, by decide, by norm_num⟩
  · exact ⟨4973, by decide, by decide, by norm_num⟩
  · exact ⟨5261, by decide, by decide, by norm_num⟩
  · exact ⟨6163, by decide, by decide, by norm_num⟩
  · exact ⟨6823, by decide, by decide, by norm_num⟩
  · exact ⟨7841, by decide, by decide, by norm_num⟩
  · exact ⟨9319, by decide, by decide, by norm_num⟩
  · exact ⟨10103, by decide, by decide, by norm_num⟩
  · exact ⟨10513, by decide, by decide, by norm_num⟩
  · exact ⟨11351, by decide, by decide, by norm_num⟩
  · exact ⟨11777, by decide, by decide, by norm_num⟩
  · exact ⟨12659, by decide, by decide, by norm_num⟩
  · exact ⟨16007, by decide, by decide, by norm_num⟩
  · exact ⟨17033, by decide, by decide, by norm_num⟩
  · exact ⟨18637, by decide, by decide, by norm_num⟩
  · exact ⟨19183, by decide, by decide, by norm_num⟩
  · exact ⟨22063, by decide, by decide, by norm_num⟩
  · exact ⟨22651, by decide, by decide, by norm_num⟩
  · exact ⟨24499, by decide, by decide, by norm_num⟩
  · exact ⟨26407, by decide, by decide, by norm_num⟩
  · exact ⟨27733, by decide, by decide, by norm_num⟩
  · exact ⟨29759, by decide, by decide, by norm_num⟩
  · exact ⟨31873, by decide, by decide, by norm_num⟩

/- No single even index at least six can violate the necessary prime condition. -/
private theorem even_totient_bound {m : ℕ} (hm : 3 ≤ m) :
    (2*m).totient ≤ m ∧ (3 ∣ m → (2*m).totient < m) := by
  let odds := (range m).image (fun k => 2*k+1)
  let units := (range (2*m)).filter (fun x => (2*m).Coprime x)
  have cardOdds : odds.card = m := by
    rw [show odds = (range m).image (fun k => 2*k+1) by rfl,
      card_image_of_injective _ (fun a b eq => by omega), card_range]
  have sub : units ⊆ odds := by
    intro x hx
    obtain ⟨ix, cop⟩ := mem_filter.mp hx
    have bound := mem_range.mp ix
    have two : ¬ 2 ∣ x := fun hx => Nat.not_coprime_of_dvd_of_dvd
      (by decide : 1 < 2) (dvd_mul_right 2 m) hx cop
    exact mem_image.mpr ⟨x/2, mem_range.mpr (by omega), by omega⟩
  change units.card ≤ m ∧ (3 ∣ m → units.card < m)
  constructor
  · exact (card_le_card sub).trans cardOdds.le
  intro three
  have inOdds : 3 ∈ odds := mem_image.mpr ⟨1, mem_range.mpr (by omega), rfl⟩
  have no : 3 ∉ units := fun h => Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 3)
    (three.trans (dvd_mul_left m 2)) (dvd_refl 3) (mem_filter.mp h).2
  exact (card_lt_card (show units ⊂ odds from ⟨sub, fun h => no (h inOdds)⟩)).trans_le cardOdds.le

private theorem cannot_divide_prime {d q : ℕ} (prime : q.Prime) (proper : 1 < d ∧ d < q) :
    ¬ d ∣ q := by
  intro divides
  rcases (Nat.dvd_prime prime).mp divides with h | h <;> omega

/-- Every even n ≥ 6 has a prime strictly between φ(n)+1 and n.
Bertrand at n/2 suffices except for a possible endpoint, where a second
application and divisibility by three rule out both remaining endpoints. -/
theorem prime_before_even {n : ℕ} (even : Even n) (large : 6 ≤ n) :
    ∃ q, n.totient + 1 < q ∧ q < n ∧ q.Prime := by
  obtain ⟨m, rfl⟩ := even
  rw [← two_mul] at large ⊢
  obtain ⟨bound, strict⟩ := even_totient_bound (m := m) (by omega)
  obtain ⟨q, prime, lower, upper⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
  have e : q ≠ 2*m := by
    rintro rfl
    exact cannot_divide_prime prime (d := 2) (by omega) (dvd_mul_right 2 m)
  by_cases good : (2*m).totient + 1 < q
  · exact ⟨q, good, by omega, prime⟩
  have eq : q = m+1 := by omega
  have nd : ¬ 3 ∣ m := fun hm => by have := strict hm; omega
  have nq : ¬ 3 ∣ q := cannot_divide_prime prime (by omega)
  have nd' : m % 3 ≠ 0 := fun h => nd (Nat.dvd_of_mod_eq_zero h)
  have nq' : (m+1) % 3 ≠ 0 := fun h => nq (eq ▸ Nat.dvd_of_mod_eq_zero h)
  have residue : m % 3 = 1 := by omega
  have divides : 3 ∣ 2*m+1 := by
    refine ⟨2*(m/3)+1, ?_⟩
    omega
  obtain ⟨r, pr, lo, hi⟩ := Nat.exists_prime_lt_and_le_two_mul (m+1) (by omega)
  have nr2 := cannot_divide_prime pr (d := 2) (by omega)
  have nr3 := cannot_divide_prime pr (d := 3) (by omega)
  exact ⟨r, by omega, by omega, pr⟩

end A365339Gap

#print axioms A365339Gap.oppermann_at_primes
