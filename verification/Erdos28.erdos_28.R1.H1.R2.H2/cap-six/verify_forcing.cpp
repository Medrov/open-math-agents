#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>

// This checker counts ordered pairs directly. It splits on all membership
// patterns in [6,20] and uses forced future elements in each surviving case.
class ForcingSearch {
public:
    static constexpr int largest_target = 600;

    ForcingSearch(int target, int cap_limit) : target(target), cap_limit(cap_limit) {}

    bool start(int mask) {
        for (int x = 0; x <= 20; ++x) {
            if (x < 6 || ((mask >> (x - 6)) & 1)) {
                if (!admissible(x)) return false;
                add(x);
            } else {
                excluded[x] = true;
            }
        }
        for (int t = 0; t <= 20; ++t) {
            if (ordered[t] == 0) return false;
        }
        return true;
    }

    struct Totals {
        std::uint64_t nodes = 0;
        std::uint64_t forced = 0;
        std::uint64_t binary = 0;
    } totals;

    bool run() { return extend(21, 0); }
    std::vector<int> witness;

private:
    int target, cap_limit;
    std::array<std::uint16_t, 2 * largest_target + 1> ordered{};
    std::array<bool, largest_target + 1> present{}, excluded{}, cached_value{};
    std::array<std::uint64_t, largest_target + 1> cached_at{};
    std::uint64_t epoch = 0;
    std::vector<int> selected;

    bool admissible(int x) const {
        if (present[x] || excluded[x]) return false;
        if (2 * x <= cap_limit && ordered[2 * x] + 1 > 6) return false;
        for (int b : selected) {
            if (x + b <= cap_limit && ordered[x + b] + 2 > 6) return false;
        }
        return true;
    }

    bool cached_admissible(int x) {
        if (cached_at[x] != epoch) {
            cached_at[x] = epoch;
            cached_value[x] = admissible(x);
        }
        return cached_value[x];
    }

    void add(int x) {
        for (int b : selected) ordered[x + b] += 2;
        ++ordered[2 * x];
        present[x] = true;
        selected.push_back(x);
    }

    void undo() {
        int x = selected.back();
        selected.pop_back();
        present[x] = false;
        --ordered[2 * x];
        for (int b : selected) ordered[x + b] -= 2;
    }

    // Any unassigned element of a possible extension is at least minimum.
    // Forced elements already in selected may lie on either side of minimum.
    bool extend(int minimum, int hole) {
        ++totals.nodes;
        const auto original_size = selected.size();
        int first = -1, second = -1;
        bool impossible = false, found = false;

        while (true) {
            while (hole <= target && ordered[hole] != 0) ++hole;
            if (hole > target) {
                witness = selected;
                found = true;
                break;
            }
            while (minimum <= hole && !admissible(minimum)) ++minimum;
            if (minimum > hole) {
                impossible = true;
                break;
            }

            ++epoch;
            first = second = -1;
            bool inserted = false;
            const int last_test = std::min({target, 2 * minimum - 1, hole + 50});
            for (int t = hole; t <= last_test; ++t) {
                if (ordered[t] != 0) continue;
                int count = 0, one = -1, two = -1;
                for (int b : selected) {
                    int x = t - b;
                    if (x < minimum || !cached_admissible(x)) continue;
                    ++count;
                    if (count == 1) one = x;
                    if (count == 2) two = x;
                    if (count == 3) break;
                }
                if (count == 0) {
                    impossible = true;
                    break;
                }
                if (count == 1) {
                    add(one);
                    ++totals.forced;
                    inserted = true;
                    break;
                }
                if (count == 2 && first < 0) {
                    first = one;
                    second = two;
                }
            }
            if (impossible || !inserted) break;
        }

        if (!impossible && !found) {
            if (first >= 0) {
                ++totals.binary;
                add(first);
                found = extend(minimum, hole);
                undo();
                if (!found) {
                    excluded[first] = true;
                    add(second);
                    found = extend(minimum, hole);
                    undo();
                    excluded[first] = false;
                }
            } else {
                for (int x = hole; x >= minimum; --x) {
                    if (!admissible(x)) continue;
                    add(x);
                    found = extend(x + 1, hole);
                    undo();
                    if (found) break;
                }
            }
        }

        while (selected.size() > original_size) undo();
        return found;
    }
};

int main(int argc, char **argv) {
    int target = argc >= 2 ? std::atoi(argv[1]) : 270;
    if (argc > 4 || target < 20 || target > ForcingSearch::largest_target) return 2;
    int cap_limit = argc >= 3 ? std::atoi(argv[2]) : 2 * target;
    if (cap_limit < target || cap_limit > 2 * target) return 2;
    int first_mask = argc == 4 ? std::atoi(argv[3]) : 0;
    int last_mask = argc == 4 ? first_mask : (1 << 15) - 1;
    if (first_mask < 0 || last_mask >= (1 << 15)) return 2;
    int valid_masks = 0, feasible_masks = 0;
    ForcingSearch::Totals totals;
    for (int mask = first_mask; mask <= last_mask; ++mask) {
        ForcingSearch search(target, cap_limit);
        if (!search.start(mask)) continue;
        ++valid_masks;
        if (search.run()) {
            ++feasible_masks;
            std::sort(search.witness.begin(), search.witness.end());
            std::printf("mask=%d witness=", mask);
            for (int x : search.witness) std::printf("%d,", x);
            std::printf("\n");
        }
        totals.nodes += search.totals.nodes;
        totals.forced += search.totals.forced;
        totals.binary += search.totals.binary;
    }
    std::printf("cap=6 initial=0..5 target=%d cap_limit=%d valid_masks=%d feasible_masks=%d "
                "nodes=%llu forced=%llu binary=%llu\n", target, cap_limit, valid_masks, feasible_masks,
                static_cast<unsigned long long>(totals.nodes),
                static_cast<unsigned long long>(totals.forced),
                static_cast<unsigned long long>(totals.binary));
    return feasible_masks == 0 ? 0 : 1;
}
