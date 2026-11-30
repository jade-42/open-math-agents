import OMAReductions.R_oeis_a365339_R1_H2_R1

/-!
# Nonprime competitors and the primes up to 50,000

Credit: @jade-42

Pollack, Pomerance and Treviño's Table 9.1 counts the largest monotone set
of nonprime indices. Such a set always admits the primes 2 and 3. When a
larger prime p can be inserted, the indices after p form a nonprime run and
the prefix has length at most g(p). Both requirements below follow from the
original conjecture, by adjoining 2 and 3 or by adjoining an optimum at p.
-/

namespace OMA.R_oeis_a365339_R1_H2_R1_H2_R1

open Finset OMA.S_oeis_a365339

/-- The purely nonprime maximum must leave space for two primes. -/
def H1 : Prop := ∀ N : ℕ, 50000 < N → ∀ C : Finset ℕ, C ⊆ Icc 1 N →
  (∀ c ∈ C, ¬ c.Prime) → MonotoneOn Nat.totient (C : Set ℕ) →
  C.card + 2 ≤ Nat.primeCounting N + 64

/-- A prime p between 5 and 50,000 fixes the starting allowance g(p). -/
def H2 : Prop := ∀ p N : ℕ, 3 < p → p ≤ 50000 → p.Prime → 50000 < N →
  ∀ C : Finset ℕ, C ⊆ Ioc p N → (∀ c ∈ C, ¬ c.Prime) →
    MonotoneOn Nat.totient (C : Set ℕ) → (∀ c ∈ C, p ≤ c.totient+1) →
    g p + C.card ≤ Nat.primeCounting N + 64

theorem add_compatible_primes {C P : Finset ℕ} (mono : MonotoneOn Nat.totient (C : Set ℕ))
    (nonprime : ∀ n ∈ C, ¬ n.Prime) (prime : ∀ p ∈ P, p.Prime)
    (compatible : ∀ p ∈ P, ∀ n ∈ C, p < n → p ≤ n.totient+1) :
    MonotoneOn Nat.totient (↑(C ∪ P) : Set ℕ) := by
  intro x hx y hy xy
  rcases mem_union.mp hx with xc | xp <;> rcases mem_union.mp hy with yc | yp
  · exact mono xc yc xy
  · have ne : x ≠ y := fun eq => nonprime x xc (eq ▸ prime y yp)
    have bound := Nat.totient_le x
    rw [Nat.totient_prime (prime y yp)]
    omega
  · have ne : x ≠ y := fun eq => nonprime y yc (eq ▸ prime x xp)
    have bound := compatible x xp y yc (by omega)
    rw [Nat.totient_prime (prime x xp)]
    omega
  · rw [Nat.totient_prime (prime x xp), Nat.totient_prime (prime y yp)]
    omega

theorem prefix_optimum (p : ℕ) : ∃ A : Finset ℕ, A ⊆ Icc 1 p ∧
    MonotoneOn Nat.totient (A : Set ℕ) ∧ A.card = g p := by
  let sizes := {k | ∃ A : Finset ℕ, A ⊆ Icc 1 p ∧ MonotoneOn Nat.totient (A : Set ℕ) ∧ A.card=k}
  have nonempty : sizes.Nonempty := by
    refine ⟨0, ∅, empty_subset _, ?_, rfl⟩
    intro x hx
    simp at hx
  have bounded : BddAbove sizes := by
    refine ⟨(Icc 1 p).card, ?_⟩
    rintro k ⟨A, sub, _, rfl⟩
    exact card_le_card sub
  exact Nat.sSup_mem nonempty bounded

theorem necessary_hypotheses
    (formula : ∀ n : ℕ, 31957 ≤ n → g n = Nat.primeCounting n + 64) : H1 ∧ H2 := by
  constructor
  · intro N big C sub comp mono
    let P : Finset ℕ := {2,3}
    have pair {p : ℕ} (h : p ∈ P) : p=2 ∨ p=3 := by simpa [P] using h
    have prime : ∀ p ∈ P, p.Prime := by
      intro p hp
      rcases pair hp with rfl | rfl <;> decide
    have dis : Disjoint C P := disjoint_left.mpr (fun p hc hp => comp p hc (prime p hp))
    have both : C ∪ P ⊆ Icc 1 N := by
      intro p hp
      rcases mem_union.mp hp with hc | h
      · exact sub hc
      · rcases pair h with rfl | rfl <;> apply mem_Icc.mpr <;> omega
    have mon := add_compatible_primes mono comp prime (by
      intro p hp n _ lt
      have hpos := Nat.totient_pos.mpr (show 0 < n by have := (prime p hp).pos; omega)
      rcases pair hp with rfl | rfl
      · omega
      · have ne : n.totient ≠ 1 := fun h => by rcases Nat.totient_eq_one_iff.mp h with eq | eq <;> omega
        omega)
    have bound := OMA.R_oeis_a365339_R1_H2_R1.card_le_g both mon
    rw [card_union_of_disjoint dis, show P.card = 2 by decide, formula N (by omega)] at bound
    exact bound
  · intro p N hp small _ big C sub _ mono eligible
    obtain ⟨A, subA, early, size⟩ := prefix_optimum p
    have ap {x} (h : x ∈ A) : x ≤ p := (mem_Icc.mp (subA h)).2
    have pc {x} (h : x ∈ C) : p < x := (mem_Ioc.mp (sub h)).1
    have dis : Disjoint A C := disjoint_left.mpr (fun x ha hc => (pc hc).not_ge (ap ha))
    have both : A ∪ C ⊆ Icc 1 N := by
      intro x hx
      rcases mem_union.mp hx with ha | hc
      · exact mem_Icc.mpr ⟨(mem_Icc.mp (subA ha)).1, by have := ap ha; omega⟩
      · exact mem_Icc.mpr ⟨by have := pc hc; omega, (mem_Ioc.mp (sub hc)).2⟩
    have mon : MonotoneOn Nat.totient (↑(A ∪ C) : Set ℕ) := by
      intro x hx y hy xy
      rcases mem_union.mp hx with xa | xc <;> rcases mem_union.mp hy with ya | yc
      · exact early xa ya xy
      · have ex := ap xa
        have ey := eligible y yc
        by_cases one : 1 < x
        · have := Nat.totient_lt x one
          omega
        · have := Nat.totient_le x
          omega
      · exact ((ap ya).not_gt ((pc xc).trans_le xy)).elim
      · exact mono xc yc xy
    have bound := OMA.R_oeis_a365339_R1_H2_R1.card_le_g both mon
    rwa [card_union_of_disjoint dis, size, formula N (by omega)] at bound

theorem main : H1 → H2 → OMA.R_oeis_a365339_R1_H2_R1.H2 := by
  classical
  intro nonprime tail N large C sub comp mono _
  let P := (Nat.primesLE 50000).filter (fun p => ∀ c ∈ C, p < c → p ≤ c.totient+1)
  change C.card + P.card ≤ _
  have prime {q : ℕ} (hq : q ∈ P) : q.Prime := (Nat.mem_primesLE.mp (mem_filter.mp hq).1).2
  by_cases has : ∃ a ∈ P, 3 < a
  · obtain ⟨a, ha, big⟩ := has
    let p := P.max' ⟨a, ha⟩
    have hp : p ∈ P := P.max'_mem _
    have pbig : 3 < p := big.trans_le (P.le_max' _ ha)
    have small := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).1
    let L := C.filter (fun c => c ≤ p)
    let R := C.filter (fun c => p < c)
    have lsub : L ⊆ C := filter_subset _ _
    have rsub : R ⊆ C := filter_subset _ _
    have dis : Disjoint L P := disjoint_left.mpr (fun x hl hx => comp x (lsub hl) (prime hx))
    have lm := mono.mono (show (L : Set ℕ) ⊆ C by intro x h; exact lsub h)
    have localmono := add_compatible_primes (P:=P) lm (fun x hl => comp x (lsub hl))
      (fun _ h => prime h) (fun _ hp x hl le => (mem_filter.mp hp).2 x (lsub hl) le)
    have localrange : L ∪ P ⊆ Icc 1 p := by
      intro x hx
      rcases mem_union.mp hx with hl | h
      · exact mem_Icc.mpr ⟨(mem_Icc.mp (sub (lsub hl))).1, (mem_filter.mp hl).2⟩
      · exact mem_Icc.mpr ⟨(prime h).pos, P.le_max' _ h⟩
    have left := OMA.R_oeis_a365339_R1_H2_R1.card_le_g localrange localmono
    rw [card_union_of_disjoint dis] at left
    have right := tail p N pbig small (prime hp) large R
      (by intro c h; exact mem_Ioc.mpr ⟨(mem_filter.mp h).2, (mem_Icc.mp (sub (rsub h))).2⟩)
      (fun c h => comp c (rsub h)) (mono.mono (by intro c h; exact rsub h))
      (fun c h => (mem_filter.mp hp).2 c (rsub h) (mem_filter.mp h).2)
    have cover : C ⊆ L ∪ R := by
      intro c h
      rcases le_or_gt c p with left | right
      · exact mem_union_left _ (mem_filter.mpr ⟨h, left⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨h, right⟩)
    have size := (card_le_card cover).trans (card_union_le _ _)
    omega
  · have subset : P ⊆ ({2,3}:Finset ℕ) := by
      intro p hp
      have small : p ≤ 3 := Nat.le_of_not_gt (fun big => has ⟨p, hp, big⟩)
      have two := (prime hp).two_le
      have eq : p=2 ∨ p=3 := by omega
      simpa using eq
    have size := card_le_card subset
    rw [show ({2,3}:Finset ℕ).card=2 by decide] at size
    have bound := nonprime N large C sub comp mono
    omega

end OMA.R_oeis_a365339_R1_H2_R1_H2_R1
