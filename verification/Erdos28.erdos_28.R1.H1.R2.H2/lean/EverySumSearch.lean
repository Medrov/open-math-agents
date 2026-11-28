import Lean

/-! Exhaustive search on the digits of a base-256 generating function.
Each coefficient test is computed by kernel reduction. The proof relating
the extracted digit to the representation count is in EverySum. -/

namespace Astra.Erdos28.EverySum.Search

def allowed (g mask n place : Nat) : Bool :=
  let count := (mask * mask) / place % 256
  decide (count ≤ g) && (decide (n < 5) || decide (6 ≤ count))

def survives (g : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => true
  | k+1, n, mask, place =>
    let take := mask + place
    (allowed g mask n place && survives g k (n+1) mask (place*256)) ||
    (allowed g take n place && survives g k (n+1) take (place*256))

private theorem split_empty {g k n mask place : Nat}
    (drop : allowed g mask n place = false ∨ survives g k (n+1) mask (place*256) = false)
    (take : allowed g (mask+place) n place = false ∨
      survives g k (n+1) (mask+place) (place*256) = false) :
    survives g (k+1) n mask place = false := by
  rcases drop with h | h <;> rcases take with j | j <;> simp [survives, h, j]

/-- Split a few early membership choices so each kernel computation fits in memory. -/
local macro "check_branches" depth:num : tactic => do
  let rec make : Nat → Lean.MacroM (Lean.TSyntax `tactic)
    | 0 => `(tactic| as_aux_lemma => decide +kernel)
    | n+1 => do
      let child ← make n
      `(tactic| (apply split_empty <;> first | (left; decide +kernel) | (right; $child:tactic)))
  make depth.getNat

set_option maxRecDepth 2000 in
set_option maxHeartbeats 4000000 in
theorem empty_eight : survives 8 39 0 0 1 = false := by check_branches 11

set_option maxRecDepth 4000 in
set_option maxHeartbeats 24000000 in
theorem empty_nine : survives 9 66 0 0 1 = false := by check_branches 17

end Astra.Erdos28.EverySum.Search
