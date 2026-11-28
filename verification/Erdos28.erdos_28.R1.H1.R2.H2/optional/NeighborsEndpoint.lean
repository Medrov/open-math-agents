import Neighbors
import NeighborsKernel

/-! The sharp endpoint for a neighbour of every occupied positive position. -/

namespace Astra.Erdos28.Neighbors

open AdditiveCombinatorics

set_option maxRecDepth 8192 in
private theorem from_scan {bias mask p b : ℕ}
    (h : scan bias mask 225 p b true true=false)
    (biasEq : 119*units 231=bias) (maskEq : 128*units 231=mask)
    (seedEq : PrefixEight.packed (Finset.range 6)=p) (placeEq : 256^6=b) :
    possible 230=false := by
  unfold possible
  change scan (119*units 231) (128*units 231) 225
    (PrefixEight.packed (Finset.range 6)) (256^6) true true=false
  subst bias; subst mask; subst p; subst b
  exact h

set_option maxRecDepth 8192 in
private theorem failed_230 : possible 230=false :=
  from_scan NeighborsKernel.scan_230 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- Any prefix with the initial six points and ordered representation counts
between one and eight on `[0,230]` already has an isolated point strictly
between 5 and 230. Its two neighbours both fall inside the tested prefix. -/
theorem isolated_before_230 {A : Set ℕ} (seed : ∀ a ≤ 5, a ∈ A)
    (rows : ∀ n ≤ 230, 1 ≤ sumRep A n ∧ sumRep A n ≤ 8) :
    ∃ a, 5 < a ∧ a < 230 ∧ a ∈ A ∧ a-1 ∉ A ∧ a+1 ∉ A := by
  classical
  by_contra none
  have adj : AdjacentBelow A 230 := by
    intro a _ lt ha
    by_cases left : a-1 ∈ A
    · exact Or.inl left
    · right
      by_contra right
      have above : 5<a := by
        by_contra! small
        exact left (seed _ (by omega))
      exact none ⟨a,above,lt,ha,left,right⟩
  have survives := possible_of_adjacent (by decide : 6≤230) (by decide) seed rows adj
  exact Bool.false_ne_true (failed_230.symm.trans survives)

/-- The exact endpoint, uniformly over all sets of natural numbers. -/
theorem forcing_iff (L : ℕ) :
    (∀ A : Set ℕ, (∀ a ≤ 5, a ∈ A) →
      (∀ n ≤ L, 1 ≤ sumRep A n ∧ sumRep A n ≤ 8) →
      ∃ a, 5 < a ∧ a < L ∧ a ∈ A ∧ a-1 ∉ A ∧ a+1 ∉ A) ↔ 230 ≤ L := by
  constructor
  · intro forced
    by_contra! short
    obtain ⟨T,seed,adj,rows⟩ := witness_229
    obtain ⟨a,lo,hi,mem,left,right⟩ := forced (T : Set ℕ) seed
      (fun n hn => rows n (by omega))
    exact (adj a (by omega) (by omega) mem).elim left right
  · intro bound A seed rows
    obtain ⟨a,lo,hi,mem,left,right⟩ := isolated_before_230 seed
      (fun n hn => rows n (hn.trans bound))
    exact ⟨a,lo,hi.trans_le bound,mem,left,right⟩

end Astra.Erdos28.Neighbors
