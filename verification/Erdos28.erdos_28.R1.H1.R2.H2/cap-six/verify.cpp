#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>

// The cap on the number of ordered representations is six. Equivalently,
// each sum has at most three unordered representations, including diagonals.
class Search {
public:
    Search(int target, int cap_limit)
        : target(target), cap_limit(cap_limit), unordered_count(2 * target + 1, 0) {}

    bool run() {
        for (int x = 0; x <= 5; ++x) add(x);
        return extend(6, 0);
    }

    std::uint64_t nodes = 0;
    int max_used_sum = 0;

private:
    int target, cap_limit;
    std::vector<unsigned int> unordered_count;
    std::vector<int> selected;

    // A positive return value is the least sum that would exceed the cap.
    int blocking_sum(int x) const {
        for (int b : selected) {
            if (x + b > cap_limit) break;
            if (unordered_count[x + b] == 3) return x + b;
        }
        if (2 * x <= cap_limit && unordered_count[2 * x] == 3) return 2 * x;
        return 0;
    }

    void add(int x) {
        for (int b : selected) ++unordered_count[b + x];
        ++unordered_count[2 * x];
        selected.push_back(x);
    }

    void undo() {
        int x = selected.back();
        selected.pop_back();
        --unordered_count[2 * x];
        for (int b : selected) --unordered_count[b + x];
    }

    bool extend(int minimum, int hole) {
        ++nodes;
        while (hole <= target && unordered_count[hole] != 0) ++hole;
        if (hole > target) return true;

        // For a missing t < 2*minimum, a representation uses exactly one
        // selected element and one individually admissible future element.
        int last_test = std::min({target, hole + 10, 2 * minimum - 1});
        for (int t = hole; t <= last_test; ++t) {
            if (unordered_count[t] != 0) continue;
            bool possible = false;
            int row_limit = 0;
            for (int b : selected) {
                if (t - b < minimum) break;
                int blocker = blocking_sum(t - b);
                if (blocker == 0) {
                    possible = true;
                    break;
                }
                row_limit = std::max(row_limit, blocker);
            }
            if (!possible) {
                max_used_sum = std::max(max_used_sum, row_limit);
                return false;
            }
        }

        // Any completion covering hole has a least future element <= hole.
        for (int x = hole; x >= minimum; --x) {
            int blocker = blocking_sum(x);
            if (blocker != 0) {
                max_used_sum = std::max(max_used_sum, blocker);
                continue;
            }
            add(x);
            bool found = extend(x + 1, hole);
            undo();
            if (found) return true;
        }
        return false;
    }
};

int main(int argc, char **argv) {
    int target = argc >= 2 ? std::atoi(argv[1]) : 270;
    if (argc > 3 || target < 5 || target > 100000) return 2;
    int cap_limit = argc == 3 ? std::atoi(argv[2]) : 2 * target;
    if (cap_limit < target || cap_limit > 2 * target) return 2;
    Search search(target, cap_limit);
    bool found = search.run();
    std::printf("cap=6 initial=0..5 target=%d cap_limit=%d outcome=%s nodes=%llu "
                "max_used_sum=%d\n", target, cap_limit, found ? "SAT" : "UNSAT",
                static_cast<unsigned long long>(search.nodes), search.max_used_sum);
    return found ? 1 : 0;
}
