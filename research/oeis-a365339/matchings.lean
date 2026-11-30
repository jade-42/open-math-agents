import OMAReductions.R_oeis_a365339_R1_H2_R1

open Finset OMA.S_oeis_a365339 OMA.R_oeis_a365339_R1_H2_R1

namespace A365339Gap
/-- A prime q is blocked by c when inserting q before c would decrease φ. -/
noncomputable def blocked (N : ℕ) (C : Finset ℕ) : Finset ℕ := by
  classical
  exact (Nat.primesLE N).filter (fun q => ∃ c ∈ C, q < c ∧ c.totient + 1 < q)

private theorem mem_blocked {q N : ℕ} {C : Finset ℕ} :
    q ∈ blocked N C ↔ q ∈ Nat.primesLE N ∧ ∃ c ∈ C, q < c ∧ c.totient + 1 < q := by
  classical
  exact mem_filter

private theorem blocked_subset (N : ℕ) (C : Finset ℕ) : blocked N C ⊆ Nat.primesLE N :=
  fun _ h => (mem_blocked.mp h).1

/-- For each monotone set of nonprimes, insert every compatible prime at once.
This characterizes any upper bound on the excess, including zero. -/
theorem excess_bound_iff (N K : ℕ) :
    g N ≤ Nat.primeCounting N + K ↔
    ∀ C : Finset ℕ, C ⊆ Icc 1 N → (∀ c ∈ C, ¬ c.Prime) →
      MonotoneOn Nat.totient (C : Set ℕ) → C.card ≤ (blocked N C).card + K := by
  classical
  constructor
  · intro bound C sub composite mono
    let P := Nat.primesLE N \ blocked N C
    have eligible {q : ℕ} (hq : q ∈ P) : q ∈ Nat.primesLE N := (mem_sdiff.mp hq).1
    have prime {q : ℕ} (hq : q ∈ P) : q.Prime := (Nat.mem_primesLE.mp (eligible hq)).2
    have both : C ∪ P ⊆ Icc 1 N := by
      intro x hx
      rcases mem_union.mp hx with hc | hq
      · exact sub hc
      · exact mem_Icc.mpr ⟨(prime hq).pos, (Nat.mem_primesLE.mp (eligible hq)).1⟩
    have dis : Disjoint C P := disjoint_left.mpr (fun x hc hq => composite x hc (prime hq))
    have increasing : MonotoneOn Nat.totient (↑(C ∪ P) : Set ℕ) := by
      intro x hx y hy le
      rcases mem_union.mp hx with xc | xp <;> rcases mem_union.mp hy with yc | yp
      · exact mono xc yc le
      · have ne : x ≠ y := fun eq => composite _ xc (eq ▸ prime yp)
        have h := Nat.totient_le x
        rw [Nat.totient_prime (prime yp)]
        omega
      · have ne : x ≠ y := fun eq => composite _ yc (eq ▸ prime xp)
        have good : ¬ y.totient + 1 < x := fun bad => (mem_sdiff.mp xp).2
          (mem_blocked.mpr ⟨eligible xp, y, yc, by omega, bad⟩)
        rw [Nat.totient_prime (prime xp)]
        omega
      · rw [Nat.totient_prime (prime xp), Nat.totient_prime (prime yp)]
        omega
    have size := card_le_g both increasing
    rw [card_union_of_disjoint dis] at size
    have parts := card_sdiff_add_card_eq_card (blocked_subset N C)
    change P.card + (blocked N C).card = _ at parts
    rw [Nat.primesLE_card_eq_primeCounting] at parts
    omega
  · intro bound
    unfold g
    apply csSup_le
    · refine ⟨0, ∅, empty_subset _, ?_, rfl⟩
      intro x hx
      simp at hx
    rintro k ⟨A, sub, mono, rfl⟩
    let C := A.filter (fun c => ¬ c.Prime)
    have subC : C ⊆ A := filter_subset _ _
    have cost := bound C (subC.trans sub) (fun _ hc => (mem_filter.mp hc).2)
      (mono.mono (by intro x hx; exact subC hx))
    let P := Nat.primesLE N \ blocked N C
    have cover : A ⊆ C ∪ P := by
      intro x hx
      by_cases px : x.Prime
      · apply mem_union_right
        apply mem_sdiff.mpr
        refine ⟨Nat.mem_primesLE.mpr ⟨(mem_Icc.mp (sub hx)).2, px⟩, ?_⟩
        intro bad
        obtain ⟨_, c, hc, xc, down⟩ := mem_blocked.mp bad
        have ord := mono hx (subC hc) xc.le
        rw [Nat.totient_prime px] at ord
        omega
      · exact mem_union_left _ (mem_filter.mpr ⟨hx, px⟩)
    have size := (card_le_card cover).trans (card_union_le C P)
    have parts := card_sdiff_add_card_eq_card (blocked_subset N C)
    change P.card + (blocked N C).card = _ at parts
    rw [Nat.primesLE_card_eq_primeCounting] at parts
    omega

/-- With the established seed lower bound, the original conjecture is
equivalent to allowing at most 64 more nonprimes than the primes they block. -/
theorem exact_tail_iff (seed : OMA.R_oeis_a365339_R1.H1) :
    (∀ n : ℕ, 31957 ≤ n → g n = Nat.primeCounting n + 64) ↔
    ∀ (N : ℕ) (C : Finset ℕ), C ⊆ Icc 1 N → (∀ c ∈ C, ¬ c.Prime) →
      MonotoneOn Nat.totient (C : Set ℕ) → C.card ≤ (blocked N C).card + 64 := by
  constructor
  · intro exactTail N
    apply (excess_bound_iff N 64).mp
    by_cases large : 31957 ≤ N
    · exact (exactTail N large).le
    · have h := OMA.R_oeis_a365339_R1.prime_excess_monotone (show N ≤ 31957 by omega)
      rw [exactTail 31957 le_rfl] at h
      omega
  · intro cost N large
    exact le_antisymm ((excess_bound_iff N 64).mpr (cost N))
      (OMA.R_oeis_a365339_R1.lower_bound_from_seed seed N large)

/-- A nonprime c can be charged to a prime that it prevents us from using,
or to one of K exceptions shared by all indices. -/
noncomputable def choices (K c : ℕ) : Finset (ℕ ⊕ Fin K) := by
  classical
  exact ((Nat.primesLE c).filter (fun q => q < c ∧ c.totient+1 < q)).disjSum univ

theorem prime_choice {K c q : ℕ} :
    Sum.inl q ∈ choices K c ↔ q.Prime ∧ q < c ∧ c.totient+1 < q := by
  classical
  simp only [choices, inl_mem_disjSum, mem_filter, Nat.mem_primesLE]
  exact ⟨fun ⟨⟨_, prime⟩, lt, down⟩ => ⟨prime, lt, down⟩,
    fun ⟨prime, lt, down⟩ => ⟨⟨lt.le, prime⟩, lt, down⟩⟩

/-- Hall's theorem gives a matching formulation for infinite sets as well.
Every nonprime can be assigned its own blocked prime, apart from at most
64 indices on the entire set. -/
theorem exact_tail_iff_matchings (seed : OMA.R_oeis_a365339_R1.H1) :
    (∀ n : ℕ, 31957 ≤ n → g n = Nat.primeCounting n + 64) ↔
    ∀ S : Set ℕ, (∀ c ∈ S, 0 < c ∧ ¬c.Prime) → MonotoneOn Nat.totient S →
      ∃ f : S → ℕ ⊕ Fin 64, Function.Injective f ∧ ∀ c : S, f c ∈ choices 64 (c : ℕ) := by
  classical
  rw [exact_tail_iff seed]
  constructor
  · intro upper S allowed mono
    apply (all_card_le_biUnion_card_iff_exists_injective (fun c : S => choices 64 c)).mp
    intro U
    by_cases nonempty : U.Nonempty
    · let C := U.image (fun c : S => (c : ℕ))
      have cnon : C.Nonempty := nonempty.image _
      let n := C.max' cnon
      have inS {c : ℕ} (hc : c ∈ C) : c ∈ S := by
        obtain ⟨i, _, rfl⟩ := mem_image.mp hc
        exact i.property
      have bound := upper n C
        (by intro c hc; exact mem_Icc.mpr ⟨(allowed c (inS hc)).1, C.le_max' c hc⟩)
        (fun c hc => (allowed c (inS hc)).2) (mono.mono (by intro c hc; exact inS hc))
      let slots := (blocked n C).disjSum (univ : Finset (Fin 64))
      have incl : slots ⊆ U.biUnion (fun c : S => choices 64 c) := by
        intro z hz
        cases z with
        | inl q =>
          obtain ⟨qp, c, hc, qc, down⟩ := mem_blocked.mp (inl_mem_disjSum.mp hz)
          obtain ⟨i, hi, rfl⟩ := mem_image.mp hc
          exact mem_biUnion.mpr ⟨i, hi, prime_choice.mpr ⟨(Nat.mem_primesLE.mp qp).2, qc, down⟩⟩
        | inr j =>
          obtain ⟨i, hi⟩ := nonempty
          exact mem_biUnion.mpr ⟨i, hi, by simp [choices]⟩
      calc
        U.card = C.card := (card_image_of_injective U Subtype.val_injective).symm
        _ ≤ (blocked n C).card + 64 := bound
        _ = slots.card := by simp [slots]
        _ ≤ _ := card_le_card incl
    · simp [not_nonempty_iff_eq_empty.mp nonempty]
  · intro matching n C sub comp mono
    obtain ⟨f, inj, hf⟩ := matching (C : Set ℕ)
      (fun c hc => ⟨(mem_Icc.mp (sub hc)).1, comp c hc⟩) mono
    let slots := (blocked n C).disjSum (univ : Finset (Fin 64))
    have maps : Set.MapsTo f (univ : Finset C) slots := by
      intro c _
      have choice := hf c
      cases eq : f c with
      | inl q =>
        rw [eq] at choice
        obtain ⟨pr, lt, down⟩ := prime_choice.mp choice
        apply inl_mem_disjSum.mpr
        exact mem_blocked.mpr ⟨Nat.mem_primesLE.mpr ⟨lt.le.trans (mem_Icc.mp (sub c.property)).2, pr⟩,
          c, c.property, lt, down⟩
      | inr j => simp [slots]
    have count := card_le_card_of_injOn f maps inj.injOn
    simpa [slots] using count

end A365339Gap

#print axioms A365339Gap.exact_tail_iff_matchings
