// Exact prefix check for OEIS A365339. Compile with g++ -O3 -std=c++20 -fopenmp.
// Usage: ./verify LIMIT [--reference] [--checkpoint FILE] [--stop-at N].
// A checkpoint stores a completed run prefix and can be resumed with the same LIMIT.
// The reference compares every prefix
// with ordinary patience sorting and an independent full totient sieve.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <filesystem>
#include <fstream>
#include <limits>
#include <utility>
#include <cstdlib>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

using U = std::uint64_t;

static void put(std::ostream& f, U value) {
    f.write(reinterpret_cast<const char*>(&value), sizeof value);
}
static U get(std::istream& f) {
    U value = 0;
    f.read(reinterpret_cast<char*>(&value), sizeof value);
    return value;
}

class Tails {
    // Every totient is either 1 or even: dividing by two preserves their order.
    // Each bit marks a value present in the sorted multiset of minimal tails.
    std::vector<std::vector<U>> levels;
    std::vector<U> at_least_two;
    std::unordered_map<U, unsigned> beyond_two;
    // Each higher bitmap indexes the nonempty words of the preceding one.
    // Looking up the next value takes O(log_64(limit)) even across a large gap.
    static constexpr U none = UINT64_MAX;
    U successor(unsigned level, U key) const {
        const auto& words = levels[level];
        U word = key / 64;
        U available = words[word] & (~U(1) << (key % 64)) & ~ (U(1) << (key % 64));
        if (!available) {
            if (level + 1 == levels.size()) return none;
            word = successor(level+1, word);
            if (word == none) return none;
            available = words[word];
        }
        return 64*word + std::countr_zero(available);
    }
    void mark(U key) {
        for (auto& words : levels) {
            U& w = words[key/64];
            bool already_nonempty = (w != 0);
            w |= U(1) << (key%64);
            if (already_nonempty) break;
            key /= 64;
        }
    }
    void unmark(U key) {
        for (auto& words : levels) {
            U& w = words[key/64];
            w &= ~(U(1) << (key%64));
            if (w) break;
            key /= 64;
        }
    }
public:
    U length = 0;
    explicit Tails(U limit) : at_least_two(limit/128 + 1) {
        for (U n = at_least_two.size(); ; n = (n+63)/64) {
            levels.emplace_back(n);
            if (n == 1) break;
        }
    }
    void save(const std::string& path, U limit, U n, U pi) const {
        const std::string temporary = path + ".tmp";
        std::ofstream f(temporary, std::ios::binary | std::ios::trunc);
        f.exceptions(std::ios::failbit | std::ios::badbit);
        put(f, 0x4133363533333901ULL);
        put(f, limit); put(f, n); put(f, pi); put(f, length);
        U used = n / 128 + 1;
        auto write = [&](const auto& words) {
            f.write(reinterpret_cast<const char*>(words.data()), used * sizeof(U));
        };
        write(at_least_two);
        for (const auto& level : levels) {
            write(level);
            used = (used + 63) / 64;
        }
        put(f, beyond_two.size());
        for (const auto& [key, extra] : beyond_two) { put(f, key); put(f, extra); }
        put(f, 0x656e646f6672756eULL);
        f.close();
        std::filesystem::rename(temporary, path);
    }
    std::pair<U,U> restore(const std::string& path, U limit) {
        std::ifstream f(path, std::ios::binary);
        f.exceptions(std::ios::failbit | std::ios::badbit);
        if (get(f) != 0x4133363533333901ULL || get(f) != limit)
            throw std::runtime_error("incompatible checkpoint");
        U n = get(f), pi = get(f);
        length = get(f);
        if (n > limit || pi > length || length > n) throw std::runtime_error("invalid checkpoint");
        U used = n / 128 + 1;
        auto read = [&](auto& words) {
            f.read(reinterpret_cast<char*>(words.data()), used * sizeof(U));
        };
        read(at_least_two);
        auto pop = [&](const auto& words) {
            U count = 0;
            for (U i = 0; i < used; ++i) count += std::popcount(words[i]);
            return count;
        };
        U total = pop(at_least_two);
        for (unsigned level = 0; level < levels.size(); ++level) {
            read(levels[level]);
            if (level == 0) total += pop(levels[0]);
            used = (used + 63) / 64;
        }
        U entries = get(f);
        for (U i = 0; i < entries; ++i) {
            U key = get(f), extra = get(f);
            if (key > n/2 || !extra || extra > std::numeric_limits<unsigned>::max() ||
                !beyond_two.emplace(key, unsigned(extra)).second)
                throw std::runtime_error("invalid multiplicity");
            total += extra;
        }
        if (get(f) != 0x656e646f6672756eULL || total != length)
            throw std::runtime_error("incomplete checkpoint");
        return {n, pi};
    }
    void update(U value) {
        U key = value / 2, word = key / 64, bit = U(1) << (key % 64);
        U next_key = successor(0, key);
        if (next_key != none) {
            U next_word = next_key / 64, next_bit = U(1) << (next_key % 64);
            if (!(at_least_two[next_word] & next_bit)) unmark(next_key);
            else {
                auto it = beyond_two.find(next_key);
                if (it == beyond_two.end()) at_least_two[next_word] ^= next_bit;
                else if (!--it->second) beyond_two.erase(it);
            }
        } else ++length;
        if (!(levels[0][word] & bit)) mark(key);
        else if (!(at_least_two[word] & bit)) at_least_two[word] |= bit;
        else ++beyond_two[key];
    }
};


struct SmallPrime {
    U p, reciprocal;
    explicit SmallPrime(U p) : p(p), reciprocal((__uint128_t(1) << 64) / p) {}
    U divide(U x) const {
        // Rounding the reciprocal down underestimates the quotient by at most one.
        U q = (__uint128_t(x) * reciprocal) >> 64;
        return q + (x - q*p >= p);
    }
};

static void totients(U lo, unsigned size, U* phi, const std::vector<SmallPrime>& primes) {
    thread_local std::vector<U> remainder;
    remainder.resize(size);
    for (unsigned j = 0; j < size; ++j) remainder[j] = phi[j] = lo+j;
    for (const SmallPrime& d : primes) {
        if (d.p*d.p > lo+size-1) break;
        for (unsigned j = (d.p-lo%d.p)%d.p; j < size; j += d.p) {
            phi[j] -= d.divide(phi[j]);
            U r = d.divide(remainder[j]), q = d.divide(r);
            while (q*d.p == r) { r=q; q=d.divide(r); }
            remainder[j] = r;
        }
    }
    for (unsigned j = 0; j < size; ++j)
        if (remainder[j] > 1) phi[j] -= phi[j]/remainder[j];
}

int main(int argc, char** argv) {
    if (argc < 2) return 2;
    const U limit = std::stoull(argv[1]);
    if (!limit || limit > 10000000000ULL) return 2;
    U stop = limit;
    bool reference = false;
    std::string checkpoint;
    for (int i=2; i<argc; ++i) {
        std::string option = argv[i];
        if (option == "--reference") reference = true;
        else if (option == "--checkpoint" && i+1<argc) checkpoint=argv[++i];
        else if (option == "--stop-at" && i+1<argc) stop=std::stoull(argv[++i]);
        else return 2;
    }
    if (stop>limit || !stop || (reference && limit>10000000)) return 2;
    std::vector<SmallPrime> primes;
    for (U n=2; n*n<=limit; ++n) {
        bool isPrime=true;
        for (const auto& d: primes) {
            if (d.p*d.p>n) break;
            if (n%d.p==0) { isPrime=false; break; }
        }
        if (isPrime) primes.emplace_back(n);
    }
    Tails piles(limit);
    U done=0, pi=0, power=1;
    if (!checkpoint.empty() && std::filesystem::exists(checkpoint)) {
        auto restored=piles.restore(checkpoint,limit);
        done=restored.first; pi=restored.second;
        if (done>stop) throw std::runtime_error("stop precedes checkpoint");
        std::fprintf(stderr,"Resumed at n=%llu, length=%llu, pi=%llu\n",
            (unsigned long long)done,(unsigned long long)piles.length,(unsigned long long)pi);
        while (power<=done) power*=10;
    }
    std::vector<unsigned> phiRef, tailsRef;
    if (reference) {
        phiRef.resize(limit+1);
        for (unsigned j=0;j<=limit;++j) phiRef[j]=j;
        for (unsigned p=2;p<=limit;++p) if (phiRef[p]==p)
            for (U j=p;j<=limit;j+=p) phiRef[j]-=phiRef[j]/p;
        for (U n=1;n<=done;++n) {
            auto it=std::upper_bound(tailsRef.begin(),tailsRef.end(),phiRef[n]);
            if (it==tailsRef.end()) tailsRef.push_back(phiRef[n]); else *it=phiRef[n];
        }
        if (piles.length!=tailsRef.size()) throw std::runtime_error("bad restored length");
    }
    constexpr unsigned block=1<<15, segments=12;
    constexpr U checkpointInterval=250000000;
    std::vector<U> values(block*segments);
    while (done<stop) {
        U high=std::min<U>(stop,done+block*segments);
        if (!checkpoint.empty()) high=std::min(high,(done/checkpointInterval+1)*checkpointInterval);
        unsigned count=high-done;
        #pragma omp parallel for schedule(static)
        for (int s=0;s<int((count+block-1)/block);++s) {
            unsigned offset=s*block;
            totients(done+offset+1,std::min<unsigned>(block,count-offset),values.data()+offset,primes);
        }
        for (unsigned j=0;j<count;++j) {
            U n=done+1+j,v=values[j];
            piles.update(v);
            pi += n>=2 && v==n-1;
            if (reference) {
                if (v!=phiRef[n]) throw std::runtime_error("totient disagreement");
                auto it=std::upper_bound(tailsRef.begin(),tailsRef.end(),v);
                if (it==tailsRef.end()) tailsRef.push_back(v); else *it=v;
                if (piles.length!=tailsRef.size()) throw std::runtime_error("LNDS disagreement");
            }
            if (n>=31957 && piles.length!=pi+64) {
                std::printf("exception n=%llu g=%llu pi=%llu\n",(unsigned long long)n,
                    (unsigned long long)piles.length,(unsigned long long)pi);
                return 1;
            }
            if (n==power || n==31957 || n==stop || n%100000000==0) {
                std::printf("n=%llu g=%llu pi=%llu\n",(unsigned long long)n,
                    (unsigned long long)piles.length,(unsigned long long)pi);
                std::fflush(stdout);
                if (n==power) power*=10;
            }
        }
        done=high;
        if (!checkpoint.empty() && (done%checkpointInterval==0 || (done==stop && stop<limit)))
            piles.save(checkpoint,limit,done,pi);
    }
}
