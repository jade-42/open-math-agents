import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Nat.Prime.Factorial

/-!
A consequence for OEIS A365339 of the finite maximal-prime-gap table in
Oliveira e Silva, Herzog and Pardi, Mathematics of Computation 83 (2014), Table 8.
https://doi.org/10.1090/S0025-5718-2013-02787-1
-/
open Finset
namespace A365339FiniteGaps

/-- All multiples of d below d·m are excluded from the totient count. -/
theorem totient_plus_cofactor {d m : ℕ} (hd : 2 ≤ d) :
    (d*m).totient + m ≤ d*m := by
  let U := (range (d*m)).filter (fun x => (d*m).Coprime x)
  let V := (range m).image (fun k => d*k)
  have cardV : V.card = m := by
    rw [show V = (range m).image (fun k => d*k) by rfl,
      card_image_of_injective _ (fun _ _ eq => Nat.eq_of_mul_eq_mul_left (by omega) eq), card_range]
  have dis : Disjoint U V := disjoint_left.mpr (by
    intro x unit v
    obtain ⟨k, _, rfl⟩ := mem_image.mp v
    exact Nat.not_coprime_of_dvd_of_dvd (show 1 < d by omega)
      (dvd_mul_right d m) (dvd_mul_right d k) (mem_filter.mp unit).2)
  have sub : U ∪ V ⊆ range (d*m) := by
    intro x hx
    rcases mem_union.mp hx with u | v
    · exact (mem_filter.mp u).1
    · obtain ⟨k, hk, rfl⟩ := mem_image.mp v
      exact mem_range.mpr (Nat.mul_lt_mul_of_pos_left (mem_range.mp hk) (by omega))
  have count := card_le_card sub
  rw [card_range, card_union_of_disjoint dis, cardV] at count
  exact count

/-- A finite upper bound on prime gaps. The hypotheses specify the part of
the published table that is used in each application. -/
def FinitePrimeGaps (D G : ℕ) : Prop :=
  ∀ a : ℕ, 2 ≤ a → a+G ≤ D → ∃ r, a < r ∧ r ≤ a+G ∧ r.Prime

theorem count_prime_between {a q b : ℕ} (lo : a < q) (hi : q ≤ b) (prime : q.Prime) :
    Nat.primeCounting a + 1 ≤ Nat.primeCounting b := by
  change Nat.count Nat.Prime (a+1) + 1 ≤ Nat.count Nat.Prime (b+1)
  have l := Nat.count_monotone Nat.Prime (show a+1 ≤ q by omega)
  have u := Nat.count_monotone Nat.Prime (show q+1 ≤ b+1 by omega)
  rw [Nat.count_succ_eq_succ_count prime] at u
  omega

private theorem large_cofactor {n p m : ℕ} (big : 2 ≤ n) (prime : p.Prime)
    (composite : ¬ n.Prime) (product : p*m=n) : 2 ≤ m := by
  by_contra! small
  have choices : m=0 ∨ m=1 := by omega
  rcases choices with z | one
  · rw [z, Nat.mul_zero] at product
    omega
  · rw [one, Nat.mul_one] at product
    exact composite (product ▸ prime)

/-- Every composite n has a cofactor at least √n, all of whose multiples of
the complementary divisor miss the totient count. -/
theorem room_for_composite {n w : ℕ} (big : 2 ≤ n) (composite : ¬ n.Prime) (room : w^2 ≤ n) :
    n.totient + w ≤ n := by
  let p := n.minFac
  let m := n/p
  have prime : p.Prime := Nat.minFac_prime (by omega)
  have product : p*m=n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  have mlarge := large_cofactor big prime composite product
  have mdvd : m ∣ n := product ▸ dvd_mul_left m p
  have order : p ≤ m := Nat.minFac_le_of_dvd mlarge mdvd
  have msq : n ≤ m^2 := by simpa [← product, pow_two] using Nat.mul_le_mul_right m order
  have bound : w ≤ m := by
    by_contra! small
    exact (not_lt_of_ge (room.trans msq)) (Nat.pow_lt_pow_left small (by decide : 2 ≠ 0))
  have count : n.totient+m ≤ n := product ▸ totient_plus_cofactor (m:=m) prime.two_le
  omega

theorem primes_from_finite_gaps {D G : ℕ} (gaps : FinitePrimeGaps D G) (k : ℕ) {a b : ℕ}
    (start : 2 ≤ a) (top : b ≤ D) (room : a+G*k ≤ b) :
    Nat.primeCounting a+k ≤ Nat.primeCounting b := by
  induction k generalizing a with
  | zero => exact Nat.monotone_primeCounting (by simpa using room)
  | succ k ih =>
    rw [Nat.mul_succ] at room
    obtain ⟨q, lo, hi, prime⟩ := gaps a start (by omega)
    have afterwards := ih (a:=q) (by omega) (by omega)
    have first := count_prime_between lo le_rfl prime
    omega

/-- If the smallest composite can pay for k indices, the end of the run
may even lie beyond the range of the recorded gap table. -/
theorem run_from_finite_gaps {D G s t k : ℕ} (gaps : FinitePrimeGaps D G)
    (big : 2 ≤ s) (composite : ¬s.Prime) (within : s ≤ D) (st : s ≤ t)
    (room : (1+G*k)^2 ≤ s) :
    k+Nat.primeCounting (s.totient+1) ≤ Nat.primeCounting t := by
  have pay := room_for_composite big composite room
  have positive := Nat.totient_pos.mpr (show 0 < s by omega)
  have early := primes_from_finite_gaps gaps k (a:=s.totient+1) (b:=s) (by omega) within (by omega)
  have late := Nat.monotone_primeCounting st
  omega

theorem singleton_from_finite_gaps {D G n : ℕ} (gaps : FinitePrimeGaps D G)
    (big : 2 ≤ n) (composite : ¬ n.Prime) (top : n ≤ D) (room : (1+G)^2 ≤ n) :
    ∃ r, n.totient+1 < r ∧ r < n ∧ r.Prime := by
  have positive := Nat.totient_pos.mpr (show 0<n by omega)
  have pay := room_for_composite big composite room
  obtain ⟨r, lo, hi, prime⟩ := gaps (n.totient+1) (by omega) (by omega)
  have ne : r ≠ n := fun h => composite (h ▸ prime)
  exact ⟨r, lo, by omega, prime⟩

private theorem checked_prime_small {q : ℕ} (bound : q < 400)
    (passed : (([2,3,5,7,11,13,17,19] : List ℕ).contains q ||
      (decide (20 < q) && (q.gcd 2432902008176640000 == 1))) = true) : q.Prime := by
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.contains_iff_mem] at passed
  rcases passed with mem | ⟨big, cop⟩
  · have all : ([2,3,5,7,11,13,17,19] : List ℕ).all (fun k => decide k.Prime) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp all q mem)
  · have eq : (20:ℕ).factorial = 2432902008176640000 := by decide +kernel
    rw [← eq] at cop
    change q.Coprime (Nat.factorial 20) at cop
    rw [Nat.coprime_factorial_iff (by omega)] at cop
    by_contra no
    have sq := Nat.minFac_sq_le_self (by omega : 0<q) no
    have lb : 21^2 ≤ q.minFac^2 := Nat.pow_le_pow_left (by omega) 2
    omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem initial_singletons {n : ℕ} (lo : 10 ≤ n) (hi : n < 400) (comp : ¬n.Prime) :
    ∃ r, n.totient+1 < r ∧ r < n ∧ r.Prime := by
  let prime (x : ℕ) := ([2,3,5,7,11,13,17,19] : List ℕ).contains x ||
    (decide (20 < x) && (x.gcd 2432902008176640000 == 1))
  let stop (i : ℕ) := decide (400 ≤ i)
  let step (b : ℕ × ℕ) (tail : ℕ → Bool) (i : ℕ) :=
    (if b.1 = 0 then prime i else
      decide (2 ≤ b.1 ∧ b.1*(i/b.1) = i ∧ i+1 < b.2+i/b.1 ∧ b.2 < i) && prime b.2)
      && tail (i+1)
  have sound (rows : List (ℕ × ℕ)) (i : ℕ) (left : i ≤ n)
      (valid : rows.foldr step stop i = true) : ∃ r, n.totient+1 < r ∧ r < n ∧ r.Prime := by
    induction rows generalizing i with
    | nil => simp only [List.foldr_nil, stop, decide_eq_true_eq] at valid; omega
    | cons b rest ih =>
      obtain ⟨d,q⟩ := b
      simp only [List.foldr_cons, step, Bool.and_eq_true] at valid
      obtain ⟨row, more⟩ := valid
      by_cases eq : i=n
      · subst i
        by_cases zero : d=0
        · have isprime : prime n = true := by simpa [zero] using row
          exact (comp (checked_prime_small hi isprime)).elim
        · simp only [zero, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at row
          obtain ⟨⟨hd, prod, near, before⟩, qp⟩ := row
          have count := totient_plus_cofactor (m:=n/d) hd
          rw [prod] at count
          exact ⟨q, by omega, before, checked_prime_small (by omega) qp⟩
      · exact ih (i+1) (by omega) more
  let rows : List (ℕ × ℕ) := [(2,7), (0,0), (2,11), (0,0), (2,13), (3,13), (2,13), (0,0), (2,17),
    (0,0), (2,19), (3,19), (2,19), (0,0), (2,23), (5,23), (2,23), (3,23),
    (2,23), (0,0), (2,29), (0,0), (2,31), (3,31), (2,31), (5,31), (2,31),
    (0,0), (2,37), (3,37), (2,37), (0,0), (2,41), (0,0), (2,43), (3,43),
    (2,43), (0,0), (2,47), (7,47), (2,47), (3,47), (2,47), (0,0), (2,53),
    (5,53), (2,53), (3,53), (2,53), (0,0), (2,59), (0,0), (2,61), (3,61),
    (2,61), (5,61), (2,61), (0,0), (2,67), (3,67), (2,67), (0,0), (2,71),
    (0,0), (2,73), (3,73), (2,73), (7,73), (2,73), (0,0), (2,79), (3,79),
    (2,79), (0,0), (2,83), (5,83), (2,83), (3,83), (2,83), (0,0), (2,89),
    (7,89), (2,89), (3,89), (2,89), (5,89), (2,89), (0,0), (2,97), (3,97),
    (2,97), (0,0), (2,101), (0,0), (2,103), (3,103), (2,103), (0,0), (2,107),
    (0,0), (2,109), (3,109), (2,109), (0,0), (2,113), (5,113), (2,113), (3,113),
    (2,113), (7,113), (2,113), (11,113), (2,113), (3,113), (2,113), (5,113), (2,113),
    (0,0), (2,127), (3,127), (2,127), (0,0), (2,131), (7,131), (2,131), (3,131),
    (2,131), (0,0), (2,137), (0,0), (2,139), (3,139), (2,139), (11,139), (2,139),
    (5,139), (2,139), (3,139), (2,139), (0,0), (2,149), (0,0), (2,151), (3,151),
    (2,151), (5,151), (2,151), (0,0), (2,157), (3,157), (2,157), (7,157), (2,157),
    (0,0), (2,163), (3,163), (2,163), (0,0), (2,167), (13,167), (2,167), (3,167),
    (2,167), (0,0), (2,173), (5,173), (2,173), (3,173), (2,173), (0,0), (2,179),
    (0,0), (2,181), (3,181), (2,181), (5,181), (2,181), (11,181), (2,181), (3,181),
    (2,181), (0,0), (2,191), (0,0), (2,193), (3,193), (2,193), (0,0), (2,197),
    (0,0), (2,199), (3,199), (2,199), (7,199), (2,199), (5,199), (2,199), (3,199),
    (2,199), (11,199), (2,199), (0,0), (2,211), (3,211), (2,211), (5,211), (2,211),
    (7,211), (2,211), (3,211), (2,211), (13,211), (2,211), (0,0), (2,223), (3,223),
    (2,223), (0,0), (2,227), (0,0), (2,229), (3,229), (2,229), (0,0), (2,233),
    (5,233), (2,233), (3,233), (2,233), (0,0), (2,239), (0,0), (2,241), (3,241),
    (2,241), (5,241), (2,241), (13,241), (2,241), (3,241), (2,241), (0,0), (2,251),
    (11,251), (2,251), (3,251), (2,251), (0,0), (2,257), (7,257), (2,257), (3,257),
    (2,257), (0,0), (2,263), (5,263), (2,263), (3,263), (2,263), (0,0), (2,269),
    (0,0), (2,271), (3,271), (2,271), (5,271), (2,271), (0,0), (2,277), (3,277),
    (2,277), (0,0), (2,281), (0,0), (2,283), (3,283), (2,283), (7,283), (2,283),
    (17,283), (2,283), (3,283), (2,283), (0,0), (2,293), (5,293), (2,293), (3,293),
    (2,293), (13,293), (2,293), (7,293), (2,293), (3,293), (2,293), (5,293), (2,293),
    (0,0), (2,307), (3,307), (2,307), (0,0), (2,311), (0,0), (2,313), (3,313),
    (2,313), (0,0), (2,317), (11,317), (2,317), (3,317), (2,317), (17,317), (2,317),
    (5,317), (2,317), (3,317), (2,317), (7,317), (2,317), (0,0), (2,331), (3,331),
    (2,331), (5,331), (2,331), (0,0), (2,337), (3,337), (2,337), (11,337), (2,337),
    (7,337), (2,337), (3,337), (2,337), (0,0), (2,347), (0,0), (2,349), (3,349),
    (2,349), (0,0), (2,353), (5,353), (2,353), (3,353), (2,353), (0,0), (2,359),
    (19,359), (2,359), (3,359), (2,359), (5,359), (2,359), (0,0), (2,367), (3,367),
    (2,367), (7,367), (2,367), (0,0), (2,373), (3,373), (2,373), (13,373), (2,373),
    (0,0), (2,379), (3,379), (2,379), (0,0), (2,383), (5,383), (2,383), (3,383),
    (2,383), (0,0), (2,389), (17,389), (2,389), (3,389), (2,389), (5,389), (2,389),
    (0,0), (2,397), (3,397)]
  exact sound rows 10 lo (by decide +kernel)

private theorem prime_below_square {q : ℕ} (two : 2 ≤ q) (bound : q < 22201)
    (cop : q.gcd (Nat.factorial 149) = 1) : q.Prime := by
  change q.Coprime (Nat.factorial 149) at cop
  rw [Nat.coprime_factorial_iff (by omega)] at cop
  by_contra no
  have sq := Nat.minFac_sq_le_self (by omega : 0 < q) no
  have lb : 150^2 ≤ q.minFac^2 := Nat.pow_le_pow_left (by omega) 2
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem small_singletons {n : ℕ} (lo : 400 ≤ n) (hi : n < 22201) (comp : ¬n.Prime) :
    ∃ r, n.totient+1 < r ∧ r < n ∧ r.Prime := by
  let fact : ℕ := 380892263763056972698595524350736933545970238573408427883655838887865527498969322620843829924502074302514052524979028027751108334657896696442372994639480443832950613971571859528835715269633083149369445271480789636247481797836800000000000000000000000000000000000
  have exactFact : (149:ℕ).factorial = fact := by decide +kernel
  let stop (i : ℕ) := decide (22201 ≤ i)
  let step (b : ℕ × ℕ) (tail : ℕ → Bool) (i : ℕ) :=
    decide (2 ≤ b.1 ∧ b.1 < i ∧ (b.2-b.1+1)^2 ≤ i) && (b.1.gcd fact == 1) && tail b.2
  have sound (bands : List (ℕ × ℕ)) (i : ℕ) (left : i ≤ n)
      (valid : bands.foldr step stop i = true) : ∃ r, n.totient+1 < r ∧ r < n ∧ r.Prime := by
    induction bands generalizing i with
    | nil => simp only [List.foldr_nil, stop, decide_eq_true_eq] at valid; omega
    | cons b rest ih =>
      obtain ⟨q, cut⟩ := b
      simp only [List.foldr_cons, step, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at valid
      obtain ⟨⟨⟨two, before, square⟩, cop⟩, more⟩ := valid
      have prime := prime_below_square two (by omega) (by rwa [exactFact])
      by_cases inside : n < cut
      · have room := room_for_composite (by omega : 2≤n) comp (square.trans left)
        exact ⟨q, by omega, by omega, prime⟩
      · exact ih cut (by omega) more
  let bands : List (ℕ × ℕ) := [(397,416), (409,428), (421,440), (439,458), (457,477), (467,487), (479,500),
    (499,520), (509,530), (523,545), (541,563), (557,579), (577,600), (599,622),
    (619,642), (641,665), (661,685), (683,708), (701,726), (719,744), (743,769),
    (761,787), (773,800), (797,824), (823,850), (839,867), (863,891), (887,915),
    (911,940), (937,966), (953,983), (977,1007), (997,1027), (1021,1052), (1051,1082),
    (1069,1100), (1097,1129), (1123,1155), (1153,1185), (1181,1214), (1213,1246), (1237,1271),
    (1259,1293), (1291,1325), (1321,1356), (1327,1362), (1361,1396), (1381,1417), (1409,1445),
    (1439,1476), (1471,1508), (1499,1536), (1531,1569), (1567,1605), (1601,1640), (1637,1676),
    (1669,1708), (1699,1739), (1733,1773), (1759,1800), (1789,1830), (1823,1864), (1861,1903),
    (1901,1943), (1933,1976), (1973,2016), (2011,2054), (2053,2097), (2089,2133), (2131,2176),
    (2161,2206), (2203,2248), (2243,2289), (2287,2333), (2311,2358), (2357,2404), (2399,2447),
    (2441,2489), (2477,2525), (2521,2570), (2557,2606), (2593,2643), (2633,2683), (2677,2727),
    (2719,2770), (2767,2818), (2803,2855), (2851,2903), (2897,2949), (2939,2992), (2971,3024),
    (3023,3076), (3067,3121), (3119,3173), (3169,3224), (3221,3276), (3271,3327), (3323,3379),
    (3373,3430), (3413,3470), (3469,3526), (3517,3575), (3571,3629), (3623,3682), (3677,3736),
    (3733,3793), (3779,3839), (3833,3893), (3889,3950), (3947,4008), (4007,4069), (4057,4119),
    (4111,4174), (4159,4222), (4219,4282), (4273,4337), (4327,4391), (4373,4438), (4423,4488),
    (4483,4548), (4547,4613), (4603,4669), (4663,4730), (4729,4796), (4793,4861), (4831,4899),
    (4889,4957), (4951,5020), (5011,5080), (5077,5147), (5119,5189), (5179,5250), (5237,5308),
    (5303,5374), (5351,5423), (5419,5491), (5483,5556), (5531,5604), (5591,5664), (5659,5733),
    (5717,5791), (5783,5858), (5857,5932), (5927,6003), (5987,6063), (6053,6129), (6121,6198),
    (6197,6274), (6271,6349), (6343,6421), (6397,6476), (6473,6552), (6551,6630), (6619,6699),
    (6691,6771), (6763,6844), (6841,6922), (6917,6999), (6997,7079), (7069,7152), (7151,7234),
    (7229,7313), (7309,7393), (7369,7453), (7451,7536), (7529,7614), (7607,7693), (7691,7777),
    (7759,7846), (7841,7928), (7927,8015), (8011,8099), (8093,8181), (8179,8268), (8263,8352),
    (8329,8419), (8389,8479), (8467,8558), (8543,8634), (8629,8720), (8719,8811), (8807,8899),
    (8893,8986), (8971,9064), (9059,9153), (9151,9245), (9241,9336), (9323,9418), (9413,9509),
    (9497,9593), (9587,9683), (9679,9776), (9769,9866), (9859,9957), (9949,10047), (10039,10138),
    (10133,10232), (10223,10323), (10321,10421), (10399,10500), (10499,10600), (10597,10698), (10691,10793),
    (10789,10891), (10889,10992), (10987,11090), (11087,11191), (11177,11281), (11279,11384), (11383,11488),
    (11483,11589), (11587,11693), (11689,11796), (11789,11896), (11887,11995), (11987,12095), (12073,12181),
    (12163,12272), (12269,12378), (12377,12487), (12479,12589), (12583,12694), (12689,12800), (12799,12911),
    (12907,13019), (13009,13122), (13121,13234), (13229,13343), (13339,13453), (13451,13565), (13553,13668),
    (13649,13764), (13763,13879), (13877,13993), (13967,14084), (14083,14200), (14197,14315), (14303,14421),
    (14419,14538), (14537,14656), (14653,14773), (14771,14891), (14887,15008), (14983,15104), (15101,15222),
    (15217,15339), (15331,15453), (15451,15574), (15569,15692), (15683,15807), (15803,15927), (15923,16048),
    (16033,16158), (16141,16267), (16253,16379), (16369,16495), (16493,16620), (16619,16746), (16741,16869),
    (16843,16971), (16963,17092), (17077,17206), (17203,17333), (17327,17457), (17449,17580), (17579,17710),
    (17707,17839), (17837,17969), (17959,18092), (18089,18222), (18217,18350), (18341,18475), (18461,18595),
    (18593,18728), (18719,18854), (18839,18975), (18973,19109), (19087,19224), (19219,19356), (19333,19471),
    (19469,19607), (19603,19742), (19739,19878), (19867,20006), (19997,20137), (20129,20269), (20261,20402),
    (20399,20540), (20533,20675), (20663,20805), (20789,20932), (20929,21072), (21067,21211), (21193,21337),
    (21323,21468), (21467,21612), (21611,21757), (21751,21897), (21893,22039), (22037,22184), (22171,22201)]
  exact sound bands 400 lo (by decide +kernel)

/-- Table 8 of Oliveira e Silva, Herzog and Pardi gives maximal gap 148
through 2,200,000 and 1476 through 4·10¹⁸. From these published finite
bounds every composite in the stated range satisfies the singleton condition. -/
theorem singleton_through_four_quintillion (small : FinitePrimeGaps 2200000 148)
    (large : FinitePrimeGaps (4*10^18) 1476) {n : ℕ} (lo : 10 ≤ n)
    (composite : ¬ n.Prime) (top : n ≤ 4*10^18) :
    ∃ r, n.totient+1 < r ∧ r < n ∧ r.Prime := by
  by_cases early : n < 400
  · exact initial_singletons lo early composite
  by_cases low : n < 22201
  · exact small_singletons (by omega) low composite
  by_cases first : n ≤ 2200000
  · exact singleton_from_finite_gaps small (by omega) composite first (by norm_num; omega)
  · exact singleton_from_finite_gaps large (by omega) composite top (by norm_num; omega)

/-- The only exceptions among composite indices from 4 through 4·10¹⁸. -/
theorem singleton_exceptions (small : FinitePrimeGaps 2200000 148)
    (large : FinitePrimeGaps (4*10^18) 1476) {n : ℕ} (lo : 4 ≤ n)
    (composite : ¬n.Prime) (top : n ≤ 4*10^18) :
    (¬∃ r, n.totient+1 < r ∧ r < n ∧ r.Prime) ↔ n=4 ∨ n=9 := by
  constructor
  · intro bad
    have h : n < 10 := by
      by_contra! big
      exact bad (singleton_through_four_quintillion small large big composite top)
    interval_cases n
    · exact Or.inl rfl
    · exact (composite (by decide)).elim
    · exact (bad ⟨5, by decide, by decide, by decide⟩).elim
    · exact (composite (by decide)).elim
    · exact (bad ⟨7, by decide, by decide, by decide⟩).elim
    · exact Or.inr rfl
  · rintro (rfl|rfl) ⟨r, low, high, prime⟩
    · rw [show (4:ℕ).totient=2 by decide] at low
      omega
    · rw [show (9:ℕ).totient=6 by decide] at low
      have : r=8 := by omega
      subst r
      exact (by decide : ¬ Nat.Prime 8) prime

end A365339FiniteGaps

#print axioms A365339FiniteGaps.singleton_exceptions
#print axioms A365339FiniteGaps.run_from_finite_gaps
