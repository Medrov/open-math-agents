#pragma once
// Construct exact primality signatures and compare opposite-parity rows.
// Signature coordinates are present in both shifted parity blocks, on either side.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <unordered_map>
#include <vector>

using u64 = std::uint64_t;
using bits = std::array<u64, 8>;
constexpr int chunk_bits = 16, groups = 32, patterns = 1 << chunk_bits;
constexpr int partner_count = 512, max_partner = 2 * partner_count + 1;
static_assert(groups * chunk_bits == partner_count);
using std::vector;

u64 power_mod(u64 a, u64 e, u64 p) {
  u64 r = 1;
  while (e) {
    if (e % 2) r = (u64)((__uint128_t)r*a % p);
    a = (u64)((__uint128_t)a*a % p);
    e /= 2;
  }
  return r;
}
struct PrimeRoot { int p, root; };
struct Sieve {
  vector<bool> prime;
  vector<PrimeRoot> roots;
  explicit Sieve(int limit) : prime(limit+1, true) {
    prime[0] = prime[1] = false;
    for (int p = 2; p <= limit; ++p) if (prime[p]) {
      if (u64(p)*p <= u64(limit))
        for (int j = p*p; j <= limit; j+=p) prime[j] = false;
      if (p == 2) continue;
      int root = 0;
      if (p%4 == 1) {
        int z=2;
        while (power_mod(z,(p-1)/2,p) == 1) ++z;
        root = power_mod(z,(p-1)/4,p);
        assert(u64(root)*root%p == u64(p-1));
      }
      roots.push_back({p,root});
    }
  }
  // Exact trial division for the rare candidates on all columns.
  bool norm_prime(int x, int y) const {
    const u64 norm = u64(x)*x + u64(y)*y;
    if (norm < prime.size()) return prime[norm];
    if ((norm & 1) == 0) return false;
    for (auto [p,root] : roots) {
      if (u64(p)*p > norm) return true;
      if (norm%p == 0) return false;
    }
    std::abort();  // The caller must supply primes through sqrt(2)*max(x,y).
  }
};

// Mark the opposite-parity y for which an odd prime divides x²+y².
// Callers consult the primality table separately when the norm may equal its divisor.
void mark_opposite_norms(int x, int limit, const Sieve& sieve, vector<char>& marked) {
    std::fill(marked.begin(), marked.end(), 0);
    auto mark = [&](int residue, int p) {
      int y=residue;
      if (y==0) y=p;
      if ((x+y)%2 == 0) y+=p;
      for (; y<=limit; y+=2*p) marked[y]=1;
    };
    const u64 largest = u64(limit)*limit + u64(x)*x;
    for (const auto& [p,root] : sieve.roots) {
      if (u64(p)*p>largest) break;
      if (x%p==0) mark(0,p);
      else if (root) {
        int r=u64(root)*x%p;
        mark(r,p); mark(p-r,p);
      }
    }
}

vector<bits> signatures(int limit, int parity, const Sieve& sieve) {
  const int first = parity == 1 ? 1 : 2;
  const int count = (limit-first)/2+1;
  vector<bits> rows(count);
  vector<char> marked(limit+1);
  for (int j=0; j<partner_count; ++j) {
    int x = 2*j+(parity == 1 ? 2 : 3);
    mark_opposite_norms(x, limit, sieve, marked);
    for (int i=0; i<count; ++i) {
      int y=first+2*i;
      u64 norm=u64(x)*x+u64(y)*y;
      if (norm < sieve.prime.size() ? sieve.prime[norm] : !marked[y])
        rows[i][j/64] |= u64(1) << (j%64);
    }
  }
  return rows;
}
int chunk(const bits& row, int g) { return (row[g/4] >> (16*(g%4))) & 65535; }
bool subset(const bits& a, const bits& c) {
  for (size_t j=0;j<a.size();++j) if (a[j] & ~c[j]) return false;
  return true;
}
struct Hash {
  size_t operator()(const bits& a) const {
    u64 h=0;
    for (auto w:a) h=h*0xd6e8feb86659fd93ULL+w;
    return h;
  }
};
