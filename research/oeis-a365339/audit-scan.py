"""Cross-check the A365339 verifier's milestone log against primecount and OEIS."""
import argparse
from pathlib import Path
import re
import subprocess

MILESTONE = re.compile(r"n=(\d+) g=(\d+) pi=(\d+)")
# OEIS A365474 at 10^0 through 10^9.
POWERS_OF_TEN = (1, 7, 34, 193, 1276, 9656, 78562, 664643, 5761519, 50847598)


def read_milestones(path):
    entries = {}
    for line in path.read_text().splitlines():
        match = MILESTONE.fullmatch(line)
        if match is None:
            raise ValueError(f"non-milestone line in {path}: {line}")
        n, longest, primes = map(int, match.groups())
        if n in entries:
            raise ValueError(f"repeated milestone in {path}: {n}")
        entries[n] = longest, primes
    return entries


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("log", type=Path)
    parser.add_argument("--primecount", default="primecount")
    parser.add_argument("--through", type=int, default=10_000_000_000)
    parser.add_argument("--prior", type=Path)
    args = parser.parse_args()

    data = read_milestones(args.log)
    expected = {10**i for i in range(11) if 10**i <= args.through}
    expected.update(range(100_000_000, args.through + 1, 100_000_000))
    expected.update((31_957, args.through))
    if set(n for n in data if n <= args.through) != expected:
        raise ValueError("milestone coverage differs from the expected schedule")

    for n in sorted(expected):
        longest, primes = data[n]
        independent = int(subprocess.check_output([args.primecount, str(n), "--threads=1"]))
        if primes != independent:
            raise ValueError(f"prime count disagrees at {n}: {primes} versus {independent}")
        if n >= 31_957 and longest != primes + 64:
            raise ValueError(f"excess differs from 64 at {n}")

    for i, value in enumerate(POWERS_OF_TEN):
        if 10**i <= args.through and data[10**i][0] != value:
            raise ValueError(f"disagrees with OEIS A365474 at 10^{i}")

    if args.prior:
        prior = read_milestones(args.prior)
        common = sorted(expected.intersection(prior))
        for n in common:
            if data[n] != prior[n]:
                raise ValueError(f"disagrees with earlier run at {n}")
        print(f"Earlier run agreed at {len(common)} shared milestones through {max(common):,}.")
    print(f"primecount agreed at all {len(expected)} milestones through {args.through:,}.")
    print("All available OEIS A365474 values through 10^9 agreed.")
    longest, primes = data[args.through]
    print(f"g({args.through:,}) = {longest:,}, pi({args.through:,}) = {primes:,}.")


if __name__ == "__main__":
    main()
