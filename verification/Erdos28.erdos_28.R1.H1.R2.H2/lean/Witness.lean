import PrefixEight

/-! An explicit finite witness for the density, coverage and cap conditions at
larger endpoints of the original H2. The ordered coefficients are verified by
kernel reduction of the square of the base-256 generating polynomial. -/

namespace Astra.Erdos28.CappedWindows.Witness

open Finset AdditiveCombinatorics
open scoped Classical

def horizon : ℕ := 881

def digits : List ℕ :=
  [0,1,2,3,4,5,9,11,12,14,17,18,20,31,34,40,
   45,49,55,61,74,80,82,100,104,116,118,125,142,157,172,181,
   189,209,217,233,256,275,289,299,300,321,323,347,374,409,419,435,
   442,465,483,496,509,535,539,557,568,593,627,645,669,699,711,719,
   743,758,766,802,820,841,862]

def witness : Finset ℕ := digits.toFinset

private def word : ℕ := (digits.map (fun a => 256^a)).sum ^ 2

private def scan : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, w => decide (0 < w%256 ∧ w%256 ≤ 8) && scan k (w/256)

private theorem scan_sound {k w i : ℕ} (ok : scan k w = true) (short : i < k) :
    0 < w/256^i%256 ∧ w/256^i%256 ≤ 8 := by
  induction k generalizing w i with
  | zero => omega
  | succ k ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    cases i with
    | zero => simpa using of_decide_eq_true head
    | succ i =>
      rw [pow_succ',← Nat.div_div_eq_div_mul]
      exact ih tail (by omega)

set_option maxRecDepth 8192 in
private theorem checked : scan (horizon+1) word = true := by decide +kernel

private theorem digit {n : ℕ} (hn : n < 2*horizon+1) :
    word/256^n%256 = sumRep (witness : Set ℕ) n := by
  simpa only [word,witness,sq] using PrefixEight.list_square_digit
    (l := digits) (d := horizon) (n := n) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hn

theorem profile (n : ℕ) (hn : n ≤ horizon) :
    0 < sumRep (witness : Set ℕ) n ∧ sumRep (witness : Set ℕ) n ≤ 8 := by
  rw [← digit (by omega : n < 2*horizon+1)]
  exact scan_sound checked (by omega)

theorem next_count : sumRep (witness : Set ℕ) (horizon+1) = 10 := by
  rw [← digit (by decide : horizon+1 < 2*horizon+1)]
  decide +kernel

private theorem cover_of_positive {A : Set ℕ} {n : ℕ} (h : 0 < sumRep A n) :
    ∃ a ∈ A, ∃ b ∈ A, a+b=n := by
  rw [sumRep_def] at h
  obtain ⟨⟨a,b⟩,mem⟩ := card_pos.mp h
  obtain ⟨diag,ha,hb⟩ := mem_filter.mp mem
  exact ⟨a,ha,b,hb,HasAntidiagonal.mem_antidiagonal.mp diag⟩

/-- Every endpoint between K and the verified horizon fails the original H2
predicate for every g at least 8 and every starting index K at least 6. -/
theorem cutoff_lower {g K L : ℕ} (hg : 8 ≤ g) (hK : 6 ≤ K) (hKL : K ≤ L)
    (hL : L ≤ horizon) : ¬ CutoffWorks g K L := by
  let S := witness ∩ Iic L
  have agree (n : ℕ) (hn : n ≤ L) :
      sumRep (S : Set ℕ) n = sumRep (witness : Set ℕ) n :=
    OMA.Erdos28DensityTransfer.count_prefix _ _ n (fun x hx => by simp [S,hx.trans hn])
  have cover (n : ℕ) (hn : n ≤ L) : ∃ a ∈ S, ∃ b ∈ S, a+b=n := by
    apply cover_of_positive (A := (S : Set ℕ))
    rw [agree n hn]
    exact (profile n (hn.trans hL)).1
  have seed : Iic 5 ⊆ witness := by decide +kernel
  have start : Iic 5 ⊆ S := fun a ha => mem_inter.mpr
    ⟨seed ha,mem_Iic.mpr ((mem_Iic.mp ha).trans (by omega))⟩
  have small : L ≤ 1024*(g+3)^4 := calc
    L ≤ horizon := hL
    _ ≤ 1024*11^4 := by decide
    _ ≤ 1024*(g+3)^4 := by gcongr; omega
  have dense := (PrefixEight.density_iff_initial (hK.trans hKL) small S).mpr start
  intro succeeds
  obtain ⟨n,hn,big⟩ := succeeds S inter_subset_right cover
    (fun N hKN hNL => dense N (hK.trans hKN) hNL)
  rw [agree n hn] at big
  exact big.not_ge ((profile n (hn.trans hL)).2.trans hg)

end Astra.Erdos28.CappedWindows.Witness
