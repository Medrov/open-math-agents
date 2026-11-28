import CapSixBridge

/-! An explicit set with a globally bounded ordered sum count and first gap 266.
The base-256 coefficient identity comes from the task's PrefixEight module.
The membership list was found by the forcing search in changes/cap-six. -/

namespace Astra.Erdos28.CapSixWitness

open Finset AdditiveCombinatorics

def digits : List ℕ :=
  [0,1,2,3,4,5,8,10,11,14,22,24,31,35,38,47,52,64,74,79,87,97,105,119,
   125,134,144,159,177,183,195,217,232,243,257]

def witness : Finset ℕ := digits.toFinset

private def scan : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k+1, c, w => decide ((0<c → 0<w%256) ∧ w%256≤6) && scan k (c-1) (w/256)

private theorem scan_sound {k c w i : ℕ} (verified : scan k c w=true) (short : i<k) :
    (i<c → 0<w/256^i%256) ∧ w/256^i%256≤6 := by
  induction k generalizing c w i with
  | zero => omega
  | succ k ih =>
    obtain ⟨here,tail⟩ := Bool.and_eq_true_iff.mp verified
    cases i with
    | zero => simpa using of_decide_eq_true here
    | succ i =>
      rw [pow_succ',← Nat.div_div_eq_div_mul]
      obtain ⟨pos,cap⟩ := ih tail (by omega : i<k)
      exact ⟨fun h => pos (by omega),cap⟩

private def word : ℕ :=
  (digits.map (fun a => 256^a)).sum * (digits.map (fun a => 256^a)).sum

set_option maxRecDepth 8192 in
private theorem inspected : scan 515 266 word=true := by decide +kernel

private theorem degree : witness ⊆ Iic 257 := by decide +kernel

private theorem coeff {n : ℕ} (hn : n<515) :
    word/256^n%256=sumRep (witness : Set ℕ) n :=
  PrefixEight.list_square_digit (l := digits) (d := 257) (n := n) (by decide +kernel)
    degree (by decide +kernel) hn

/-- All ordered representation counts, including those above the first gap. -/
theorem global_cap (n : ℕ) : sumRep (witness : Set ℕ) n ≤ 6 := by
  by_cases h : n<515
  · rw [← coeff h]
    exact (scan_sound inspected h).2
  · rw [CapSixBridge.rep_zero_above_double degree (by omega)]
    decide

/-- Every target below 266 is covered, and 266 is the first missing target. -/
theorem first_gap :
    (∀ n < 266, 0 < sumRep (witness : Set ℕ) n) ∧ sumRep (witness : Set ℕ) 266 = 0 := by
  constructor
  · intro n hn
    rw [← coeff (by omega)]
    exact (scan_sound inspected (by omega : n<515)).1 hn
  · rw [← coeff (by decide)]
    decide +kernel

private theorem cover_of_positive {A : Set ℕ} {n : ℕ} (pos : 0 < sumRep A n) :
    ∃ a ∈ A, ∃ b ∈ A, a+b=n := by
  classical
  rw [sumRep_def] at pos
  obtain ⟨p,hp⟩ := card_pos.mp pos
  obtain ⟨diag,ha,hb⟩ := mem_filter.mp hp
  exact ⟨p.1,ha,p.2,hb,HasAntidiagonal.mem_antidiagonal.mp diag⟩

private theorem lower_from_profile {T : Finset ℕ} {H g K L : ℕ}
    (start : Iic 5 ⊆ T) (bounded : ∀ n≤H, 0 < sumRep (T : Set ℕ) n ∧ sumRep (T : Set ℕ) n≤6)
    (hSmall : H≤1024*9^4) (hg : 6≤g) (hK : 6≤K) (hKL : K≤L) (hL : L≤H) :
    ¬ CutoffWorks g K L := by
  classical
  let S := T ∩ Iic L
  have agree (n : ℕ) (hn : n≤L) : sumRep (S : Set ℕ) n = sumRep (T : Set ℕ) n :=
    OMA.Erdos28DensityTransfer.count_prefix _ _ n (fun x hx => by simp [S,hx.trans hn])
  have cover (n : ℕ) (hn : n≤L) : ∃ a ∈ S, ∃ b ∈ S, a+b=n := by
    apply cover_of_positive (A := (S : Set ℕ))
    rw [agree n hn]
    exact (bounded n (hn.trans hL)).1
  have incl : Iic 5 ⊆ S := fun _ hx => mem_inter.mpr ⟨start hx,mem_Iic.mpr (by
    have h := mem_Iic.mp hx
    omega)⟩
  have short : L≤1024*(g+3)^4 := calc
    L ≤ H := hL
    _ ≤ 1024*9^4 := hSmall
    _ ≤ 1024*(g+3)^4 := by gcongr; omega
  have dense := (PrefixEight.density_iff_initial (hK.trans hKL) short S).mpr incl
  intro works
  obtain ⟨n,hn,big⟩ := works S inter_subset_right cover (fun N hKN hNL => dense N (hK.trans hKN) hNL)
  rw [agree n hn] at big
  exact big.not_ge ((bounded n (hn.trans hL)).2.trans hg)

/-- This witness works for every starting index at least six and every cap
at least six, as long as the endpoint is at most 265. -/
theorem cutoff_lower {g K L : ℕ} (hg : 6≤g) (hK : 6≤K) (hKL : K≤L) (hL : L≤265) :
    ¬ CutoffWorks g K L :=
  lower_from_profile (T := witness) (by decide +kernel)
    (fun n hn => ⟨first_gap.1 n (by omega),global_cap n⟩) (by decide) hg hK hKL hL

/-- The endpoint up to which the following local witness covers every target
under the cap. Both the coverage and the cap here have this same endpoint. -/
def localHorizon : ℕ := 313

def localDigits : List ℕ :=
  [0,1,2,3,4,5,9,10,12,21,22,28,33,37,45,51,60,67,75,82,96,104,118,131,135,
   144,157,170,183,196,209,222,235,249,263,281,294,307]

private def localWord :=
  (localDigits.map (fun a => 256^a)).sum * (localDigits.map (fun a => 256^a)).sum

set_option maxRecDepth 8192 in
private theorem localVerified : scan (localHorizon+1) (localHorizon+1) localWord=true := by
  decide +kernel

theorem local_profile (n : ℕ) (hn : n≤localHorizon) :
    0 < sumRep (localDigits.toFinset : Set ℕ) n ∧ sumRep (localDigits.toFinset : Set ℕ) n≤6 := by
  have digit : localWord/256^n%256 = sumRep (localDigits.toFinset : Set ℕ) n :=
    PrefixEight.list_square_digit (l := localDigits) (d := localHorizon) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by omega)
  obtain ⟨lower,upper⟩ := scan_sound localVerified (by omega : n<localHorizon+1)
  rw [← digit]
  exact ⟨lower (by omega),upper⟩

theorem local_cutoff_lower {g K L : ℕ} (hg : 6≤g) (hK : 6≤K) (hKL : K≤L)
    (hL : L≤localHorizon) : ¬ CutoffWorks g K L :=
  lower_from_profile (T := localDigits.toFinset) (by decide +kernel) local_profile
    (by decide +kernel) hg hK hKL hL

/-- Combining the explicit lower witness with an independently established
upper obstruction identifies the least endpoint of the literal H2 predicate. -/
theorem least_of_bounded_search
    (test : CapSixBridge.BoundedObstruction 6 (localHorizon+1) (localHorizon+1)) :
    IsLeast {L : ℕ | 6≤L ∧ CutoffWorks 6 6 L} (localHorizon+1) := by
  refine ⟨⟨by decide,CapSixBridge.cutoff_of_bounded_obstruction (by decide) le_rfl test⟩,?_⟩
  intro L hL
  obtain ⟨start,works⟩ := hL
  by_contra! low
  exact local_cutoff_lower le_rfl le_rfl start (by omega) works

end Astra.Erdos28.CapSixWitness
