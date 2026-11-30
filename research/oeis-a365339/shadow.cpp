// Longest nondecreasing totient subsequence restricted to nonprime indices.
// Usage: g++ -O3 -std=c++20 shadow.cpp -o shadow && ./shadow 1000000000
#include <algorithm>
#include <array>
#include <charconv>
#include <cstdint>
#include <iostream>
#include <limits>
#include <string_view>
#include <vector>

struct Minimum {
    std::uint32_t start;
    std::int64_t excess = std::numeric_limits<std::int64_t>::max();
    std::uint32_t first = 0;
};

int main(int argc, char** argv) {
    std::uint32_t limit = 0;
    if (argc != 2) return 2;
    std::string_view arg(argv[1]);
    auto end = arg.data() + arg.size();
    auto parsed = std::from_chars(arg.data(), end, limit);
    if (parsed.ec != std::errc{} || parsed.ptr != end || limit < 50000 || limit > 1000000000)
        return 2;

    std::vector<std::uint32_t> small;
    for (std::uint32_t n = 2; std::uint64_t(n) * n <= limit; ++n) {
        bool prime = true;
        for (auto p : small) {
            if (p * p > n) break;
            if (n % p == 0) { prime = false; break; }
        }
        if (prime) small.push_back(n);
    }
    constexpr std::uint32_t block = 1u << 16;
    std::vector<std::uint32_t> phi(block), remainder(block), tails;
    std::array<Minimum, 6> minima{{{31957}, {50000}, {100000}, {1000000}, {10000000}, {100000000}}};
    const std::vector<std::uint32_t> sample{10000,11776,20000,30000,31956,31957,40000,
        44350,50000,100000,1000000,10000000,100000000,1000000000};
    std::uint32_t pi = 0, done = 0;
    while (done < limit) {
        auto size = std::min(block, limit - done);
        for (std::uint32_t i = 0; i < size; ++i) phi[i] = remainder[i] = done+1+i;
        for (auto p : small) {
            if (std::uint64_t(p) * p > done + size) break;
            for (auto i = (p-(done+1)%p)%p; i < size; i += p) {
                phi[i] -= phi[i] / p;
                do { remainder[i] /= p; } while (remainder[i] % p == 0);
            }
        }
        for (std::uint32_t i = 0; i < size; ++i) {
            auto n = done+1+i;
            auto v = phi[i];
            if (remainder[i] > 1) v -= v / remainder[i];
            if (n >= 2 && v == n-1) ++pi;
            else {
                auto it = std::upper_bound(tails.begin(), tails.end(), v);
                if (it == tails.end()) tails.push_back(v);
                else *it = v;
            }
            auto difference = std::int64_t(pi) + 64 - std::int64_t(tails.size());
            for (auto& minimum : minima) {
                if (n >= minimum.start && difference < minimum.excess) {
                    minimum.excess = difference;
                    minimum.first = n;
                }
            }
            if (std::binary_search(sample.begin(), sample.end(), n) || n == limit || n % 100000000 == 0)
                std::cout << "n=" << n << " M2=" << tails.size() << " pi=" << pi << std::endl;
        }
        done += size;
    }
    for (const auto& minimum : minima) {
        if (minimum.first)
            std::cout << "min(pi+64-M2) on [" << minimum.start << ',' << limit << "] = "
                      << minimum.excess << " (first at " << minimum.first << ")\n";
    }
}
