// Output the m+1 physical odd rows and m even columns shared by both Sun blocks.
#include "../sparse-kernels/prime_window.hpp"
#include <fstream>
#include <string>

int main(int argc, char** argv) {
    if (argc != 3) return 2;
    const int m = std::stoi(argv[1]);
    if (m < 15 || m > 100000) return 2;
    const int last = 2 * m;
    const Sieve sieve(3 * m + 3);
    std::ofstream output(argv[2], std::ios::binary);
    if (!output) return 2;
    vector<char> marked(last + 1);
    vector<unsigned char> row((m + 7) / 8);
    for (int i = 0; i <= m; ++i) {
        const int odd = 2 * i + 1;
        mark_opposite_norms(odd, last, sieve, marked);
        std::fill(row.begin(), row.end(), 0);
        for (int j = 0; j < m; ++j) {
            const int even = 2 * j + 2;
            const u64 norm = u64(odd) * odd + u64(even) * even;
            const bool prime = norm < sieve.prime.size() ? sieve.prime[norm] : !marked[even];
            if (prime) row[j / 8] |= 1u << (j % 8);
        }
        output.write(reinterpret_cast<const char*>(row.data()), row.size());
    }
    output.close();
    return output ? 0 : 1;
}
