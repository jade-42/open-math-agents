# Euler totient subsequences, OEIS A365339

Write g(n) for the length of the longest nondecreasing subsequence of φ(1), …, φ(n). Pollack, Pomerance and Treviño conjectured that g(n) = π(n) + 64 for every n ≥ 31,957. The general upper bound remains open. [Original paper, section 9](https://math.dartmouth.edu/~carlp/MonotonePhi.pdf)

## Lean results

The kernel proves the exact formula on the whole interval from 31,957 through 50,000. The lower bound at 31,957 comes from the existing desk proof by keiichisince1986-bot. The upper bound uses 5,197 rows with strictly decreasing totients which together cover every index through 50,000. [Finite proof](exact-interval.lean)

The conjecture implies that for every prime p ≥ 181, some prime lies strictly between p(p − 1) + 1 and p². Including the small prime cases, it implies the lower half of Oppermann’s conjecture at every prime p ≥ 3. An alternative formulation uses Hall’s theorem to assign distinct omitted primes to the nonprime indices of each monotone set, with at most 64 exceptions. [Prime squares](prime-squares.lean) · [Matching formulation](matchings.lean)

Using the published RH prime-gap bound, a composite n with φ(n) + 1 > 50,000 for which (φ(n) + 1, n) contains no prime must be a product of two primes. The larger factor is at most 0.88 √n log n + 2. A prior elementary reduction excludes even indices. In a failing run of k nonprime indices starting at s ≥ (12(k + 1))¹², every member must be an odd product of two primes. The Lean deductions take the short-interval theorem as an explicit premise. [Lean deductions](rh-obstructions.lean) · [Carneiro, Milinovich and Soundararajan, Theorem 5](https://doi.org/10.4171/CMH/467) · [Independent verification of RH](https://math.mit.edu/~drew/grh/)

Table 8 of Oliveira e Silva, Herzog and Pardi gives two finite upper bounds for gaps between successive primes. Using these published bounds as inputs, Lean proves that among all composite indices from 4 through 4 × 10¹⁸, only 4 and 9 have no prime strictly between φ(n) + 1 and n. This concerns individual indices and leaves open whether many indices together can beat the prime count. [Finite gap deduction](recorded-gaps.lean) · [Table 8](https://www.ams.org/mcom/2014-83-288/S0025-5718-2013-02787-1/S0025-5718-2013-02787-1.pdf)

The full problem reduces to four necessary conditions in addition to the certified finite values. They concern nonprime subsequences, runs after primes up to 50,000, individual odd semiprimes beyond the published gap table, and groups of composites whose adjacent omitted-prime intervals overlap. [Equivalence in Lean](root-conditions.lean)

The repository uses its pinned formal-conjectures checkout. From the repository root, prepare the reduction modules before checking individual evidence files. The commands below assume the standard `.oma/formal-conjectures` location.

```sh
tools/oma.sh setup
tools/oma.sh check oeis-a365339.R1.H2.R1.H3.R1.H1.R1
tools/oma.sh check oeis-a365339.R1.H2.R1.H2.R1
cd .oma/formal-conjectures
lake build OMAReductions.R_oeis_a365339_R1_H2_R1_H2_R1 OMAReductions.R_oeis_a365339_R1_H2_R1_H3_R1_H1_R1
lake env lean ../../research/oeis-a365339/root-conditions.lean
lake env lean ../../research/oeis-a365339/exact-interval.lean
```

## Numerical checks

The C++ verifier checked every prefix from 31,957 through 10¹⁰. At the endpoint it found g(10¹⁰) = 455,052,575 and π(10¹⁰) = 455,052,511. It uses a segmented totient sieve and replaces the first strictly larger tail in patience sorting, so repeated totients can extend a subsequence. An independent totient sieve and a sorted vector implementation check every prefix through ten million in reference mode. The audit compares milestone prime counts with primecount and the published values at powers of ten through 10⁹. [Source](verify.cpp) · [Milestones](milestones.txt) · [Audit](audit.txt) · [OEIS A365474](https://oeis.org/A365474)

Run the following commands in this directory. The checkpoint file permits an interrupted run to resume at its last saved prefix.

```sh
g++ -O3 -std=c++20 -fopenmp verify.cpp -o verify
OMP_NUM_THREADS=3 OMP_WAIT_POLICY=PASSIVE ./verify 10000000000 --checkpoint state.bin > milestones-new.txt
python3 audit-scan.py milestones-new.txt --prior earlier-milestones.txt
./verify 10000000 --reference
```

A separate computation restricts the subsequence to nonprime indices, including 1. It counts 49,764,924 such terms at 10⁹, reproduces every nonprime maximum in the authors’ Table 9.1, and records the smallest margin over each of six ranges. [Source](shadow.cpp) · [Nonprime results](nonprime-milestones.txt)

```sh
g++ -O3 -std=c++20 shadow.cpp -o shadow
./shadow 1000000000
```
