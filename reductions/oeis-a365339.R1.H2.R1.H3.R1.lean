import OMAReductions.R_oeis_a365339_R1_H2_R1

/-!
# Bounding runs of nonprimes by primes in overlapping intervals

Credit: @jade-42

For a selected composite c, the primes q with φ(c)+1 < q < c cannot join
the same monotone subsequence. Consecutive composites whose intervals have
no prime in common can be treated independently. Even singletons always
contain a forbidden prime by Bertrand’s postulate.
-/

namespace OMA.R_oeis_a365339_R1_H2_R1_H3_R1

open Finset

/-- The singleton condition for odd nonprimes. The even case follows from
Bertrand's postulate and is proved below. -/
def H1 : Prop := ∀ n : ℕ, 50000 < n.totient + 1 → Odd n → ¬ n.Prime →
  ∃ q, n.totient + 1 < q ∧ q < n ∧ q.Prime

/-- Consider a monotone run of at least two nonprimes. Consecutive members
x < y must have a prime in the overlap of their forbidden-prime intervals.
Only these runs need to be bounded. -/
def H2 : Prop := ∀ (C : Finset ℕ) (s t : ℕ), s ∈ C → t ∈ C → C ⊆ Icc s t →
  1 < C.card → 50000 < s.totient + 1 →
  (∀ c ∈ C, ¬ c.Prime) → MonotoneOn Nat.totient (C : Set ℕ) →
  (∀ x ∈ C, ∀ y ∈ C, x < y → (∀ z ∈ C, x < z → y ≤ z) →
    Nat.primeCounting (y.totient + 1) < Nat.primeCounting x) →
  C.card + Nat.primeCounting (s.totient+1) ≤ Nat.primeCounting t

/- No single even index at least six can violate the necessary prime condition. -/
theorem even_totient_bound {m : ℕ} (hm : 3 ≤ m) :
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

theorem cannot_divide_prime {d q : ℕ} (prime : q.Prime) (proper : 1 < d ∧ d < q) :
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

theorem count_prime_between {a q b : ℕ} (lo : a < q) (hi : q ≤ b) (prime : q.Prime) :
    Nat.primeCounting a + 1 ≤ Nat.primeCounting b := by
  change Nat.count Nat.Prime (a+1) + 1 ≤ Nat.count Nat.Prime (b+1)
  have l := Nat.count_monotone Nat.Prime (show a+1 ≤ q by omega)
  have u := Nat.count_monotone Nat.Prime (show q+1 ≤ b+1 by omega)
  rw [Nat.count_succ_eq_succ_count prime] at u
  omega

/-- Split at a pair with disjoint prime intervals. The left and right runs
then charge their lengths to disjoint sets of primes. -/
theorem run_bound (odd : H1) (connected : H2) (C : Finset ℕ) (s t : ℕ)
    (hs : s ∈ C) (ht : t ∈ C) (bounds : C ⊆ Icc s t)
    (cut : 50000 < s.totient+1) (composite : ∀ c ∈ C, ¬ c.Prime)
    (mono : MonotoneOn Nat.totient (C : Set ℕ)) :
    C.card + Nat.primeCounting (s.totient+1) ≤ Nat.primeCounting t := by
  classical
  induction C using Finset.strongInductionOn generalizing s t with
  | _ C ih =>
    by_cases small : C.card ≤ 1
    · have eq : s = t := (Finset.card_le_one.mp small) s hs t ht
      have large : 6 ≤ s := by have := Nat.totient_le s; omega
      obtain ⟨q, l, u, pr⟩ : ∃ q, s.totient+1 < q ∧ q < s ∧ q.Prime := by
        rcases Nat.even_or_odd s with e | o
        · exact prime_before_even e large
        · exact odd s cut o (composite s hs)
      have cost := count_prime_between l u.le pr
      rw [← eq]
      omega
    by_cases overlap : ∀ x ∈ C, ∀ y ∈ C, x < y → (∀ z ∈ C, x < z → y ≤ z) →
        Nat.primeCounting (y.totient+1) < Nat.primeCounting x
    · exact connected C s t hs ht bounds (by omega) cut composite mono overlap
    push Not at overlap
    obtain ⟨x, hx, y, hy, xy, adj, gap⟩ := overlap
    let L := C.filter (fun a => a ≤ x)
    let R := C.filter (fun a => y ≤ a)
    have lsub : L ⊆ C := filter_subset _ _
    have rsub : R ⊆ C := filter_subset _ _
    have lx : x ∈ L := mem_filter.mpr ⟨hx, le_rfl⟩
    have ry : y ∈ R := mem_filter.mpr ⟨hy, le_rfl⟩
    have lproper : L ⊂ C := ⟨lsub, fun sub => xy.not_ge (mem_filter.mp (sub hy)).2⟩
    have rproper : R ⊂ C := ⟨rsub, fun sub => xy.not_ge (mem_filter.mp (sub hx)).2⟩
    have sx := (mem_Icc.mp (bounds hx)).1
    have yt := (mem_Icc.mp (bounds hy)).2
    have left := ih L lproper s x (mem_filter.mpr ⟨hs, sx⟩) lx
      (by intro a ha; exact mem_Icc.mpr ⟨(mem_Icc.mp (bounds (lsub ha))).1, (mem_filter.mp ha).2⟩)
      cut (fun c hc => composite c (lsub hc)) (mono.mono (by intro a ha; exact lsub ha))
    have sy := mono hs hy (mem_Icc.mp (bounds hy)).1
    have right := ih R rproper y t ry (mem_filter.mpr ⟨ht, yt⟩)
      (by intro a ha; exact mem_Icc.mpr ⟨(mem_filter.mp ha).2, (mem_Icc.mp (bounds (rsub ha))).2⟩)
      (by omega) (fun c hc => composite c (rsub hc)) (mono.mono (by intro a ha; exact rsub ha))
    have union : L ∪ R = C := by
      apply Subset.antisymm (union_subset lsub rsub)
      intro a ha
      by_cases less : a ≤ x
      · exact mem_union_left _ (mem_filter.mpr ⟨ha, less⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨ha, adj a ha (by omega)⟩)
    have disjoint : Disjoint L R := disjoint_left.mpr (by
      intro a la ra
      exact xy.not_ge ((mem_filter.mp ra).2.trans (mem_filter.mp la).2))
    have total := card_union_of_disjoint disjoint
    rw [union] at total
    omega

/-- Conversely, a violation of a run bound really would refute the proposed
exact tail. Append the entire run to an optimum ending by φ(s)+1. -/
theorem necessary_run
    (formula : ∀ n : ℕ, 31957 ≤ n → OMA.S_oeis_a365339.g n = Nat.primeCounting n + 64)
    (C : Finset ℕ) {s t : ℕ} (hs : s ∈ C) (bounds : C ⊆ Icc s t)
    (cut : 31957 ≤ s.totient+1) (composite : ¬ s.Prime)
    (mono : MonotoneOn Nat.totient (C : Set ℕ)) :
    C.card + Nat.primeCounting (s.totient+1) ≤ Nat.primeCounting t := by
  let k := s.totient+1
  have large : 2 ≤ s := by have := Nat.totient_le s; omega
  have separated : k < s := by
    have below := Nat.totient_lt s (by omega)
    have ne := (Nat.totient_eq_iff_prime (show 0 < s by omega)).not.mpr composite
    dsimp [k]
    omega
  have st := (mem_Icc.mp (bounds hs)).2
  let sizes := {j | ∃ A : Finset ℕ, A ⊆ Icc 1 k ∧
    MonotoneOn Nat.totient (A : Set ℕ) ∧ A.card = j}
  have nonempty : sizes.Nonempty := by
    refine ⟨0, ∅, empty_subset _, ?_, rfl⟩
    intro x hx
    simp at hx
  have bdd : BddAbove sizes := by
    refine ⟨(Icc 1 k).card, ?_⟩
    rintro j ⟨A, ha, _, rfl⟩
    exact card_le_card ha
  obtain ⟨A, sub, earlier, size⟩ := Nat.sSup_mem nonempty bdd
  change A.card = OMA.S_oeis_a365339.g k at size
  have left {x} (h : x ∈ A) : x ≤ k := (mem_Icc.mp (sub h)).2
  have right {x} (h : x ∈ C) : s ≤ x := (mem_Icc.mp (bounds h)).1
  have dis : Disjoint A C := disjoint_left.mpr (fun x l r =>
    ((left l).trans_lt separated).not_ge (right r))
  have range : A ∪ C ⊆ Icc 1 t := by
    intro x hx
    rcases mem_union.mp hx with ha | hc
    · exact mem_Icc.mpr ⟨(mem_Icc.mp (sub ha)).1, (left ha).trans (separated.le.trans st)⟩
    · exact mem_Icc.mpr ⟨by have := right hc; omega, (mem_Icc.mp (bounds hc)).2⟩
  have monotone : MonotoneOn Nat.totient (↑(A ∪ C) : Set ℕ) := by
    intro x hx y hy xy
    rcases mem_union.mp hx with xa | xc <;> rcases mem_union.mp hy with ya | yc
    · exact earlier xa ya xy
    · apply le_trans _ (mono hs yc (right yc))
      have xk : x ≤ s.totient+1 := left xa
      by_cases big : 1 < x
      · have := Nat.totient_lt x big
        omega
      · exact (Nat.totient_le x).trans (by omega)
    · exact (((left ya).trans_lt separated).not_ge ((right xc).trans xy)).elim
    · exact mono xc yc xy
  have grow := OMA.R_oeis_a365339_R1_H2_R1.card_le_g range monotone
  have kt : 31957 ≤ t := cut.trans (separated.le.trans st)
  rw [card_union_of_disjoint dis, size, formula k cut, formula t kt] at grow
  change C.card + Nat.primeCounting k ≤ Nat.primeCounting t
  omega

theorem necessary_hypotheses
    (formula : ∀ n : ℕ, 31957 ≤ n → OMA.S_oeis_a365339.g n = Nat.primeCounting n + 64) :
    H1 ∧ H2 := by
  constructor
  · intro n cut _ composite
    have price := necessary_run formula {n} (s := n) (t := n) (by simp) (by simp)
      (by omega) composite (by simp)
    rw [card_singleton] at price
    have less : Nat.count Nat.Prime (n.totient+1+1) < Nat.count Nat.Prime (n+1) := by
      change Nat.primeCounting (n.totient+1) < Nat.primeCounting n
      omega
    obtain ⟨q, hq, pr⟩ := Nat.exists_of_count_lt_count less
    obtain ⟨l, u⟩ := hq
    have ne : q ≠ n := fun e => composite (e ▸ pr)
    exact ⟨q, l, by omega, pr⟩
  · intro C s t hs _ bounds _ cut composite mono _
    exact necessary_run formula C hs bounds (by omega) (composite s hs) mono

theorem main : H1 → H2 → OMA.R_oeis_a365339_R1_H2_R1.H3 := by
  intro odd connected p N big _ hp C sub composite mono eligible _
  by_cases h : C.Nonempty
  · let s := C.min' h
    let t := C.max' h
    have hs : s ∈ C := C.min'_mem h
    have ht : t ∈ C := C.max'_mem h
    have left := eligible s hs
    have price := run_bound odd connected C s t hs ht
      (by intro a ha; exact mem_Icc.mpr ⟨C.min'_le a ha, C.le_max' a ha⟩)
      (by omega) composite mono
    have l := Nat.monotone_primeCounting left
    have u := Nat.monotone_primeCounting (mem_Ioc.mp (sub ht)).2
    omega
  · have empty := Finset.not_nonempty_iff_eq_empty.mp h
    simpa [empty] using Nat.monotone_primeCounting hp

end OMA.R_oeis_a365339_R1_H2_R1_H3_R1
