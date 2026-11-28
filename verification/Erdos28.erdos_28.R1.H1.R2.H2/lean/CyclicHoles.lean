import Equivalence
import ModularLifts

/-!
# Natural sums at moduli with a covering cyclic prefix

We use the least nonnegative representatives of the actual prefix of a single set.
The last residue has a natural representation at every covering modulus. A missing
residue below it must be represented with a carry. These two facts give criteria
using syndetic moduli and difference sets, respectively.
-/

namespace Astra.Erdos28.CyclicHoles

open AdditiveCombinatorics Finset ModularLifts

/-- An ordinary representation by two nonnegative members of the set. -/
def Represents (A : Set ℕ) (n : ℕ) : Prop :=
  ∃ a ∈ A, ∃ b ∈ A, a + b = n

/-- Every residue has between one and `C` ordered representations using the
canonical prefix at the positive modulus `M`. -/
def Good (A : Set ℕ) (C M : ℕ) : Prop :=
  ∃ hm : 0 < M, let _ : NeZero M := ⟨hm.ne'⟩
                 ∀ r : ZMod M, 1 ≤ sumCount (prefixResidues A M) r ∧
                   sumCount (prefixResidues A M) r ≤ C

/-- Every interval of `d + 1` consecutive positive integers contains a good modulus. -/
def SyndeticPrefixes (A : Set ℕ) (C d : ℕ) : Prop :=
  ∀ x, ∃ M, x < M ∧ M ≤ x + d + 1 ∧ Good A C M

private theorem lifts {A : Set ℕ} {M h : ℕ} [NeZero M] (lt : h < M)
    (cover : 1 ≤ sumCount (prefixResidues A M) (h : ZMod M)) :
    ∃ a ∈ A, ∃ b ∈ A, a < M ∧ b < M ∧ (a + b = h ∨ a + b = h + M) := by
  classical
  obtain ⟨⟨a,b⟩, hp⟩ := Finset.card_pos.mp cover
  obtain ⟨mem, eq⟩ := mem_filter.mp hp
  obtain ⟨ma,mb⟩ := mem_product.mp mem
  refine ⟨a.val, (mem_filter.mp ma).2, b.val, (mem_filter.mp mb).2,
    a.val_lt, b.val_lt, ?_⟩
  change a + b = (h : ZMod M) at eq
  have target : (a+b).val = h := by
    rw [eq, ZMod.val_natCast, Nat.mod_eq_of_lt lt]
  by_cases sm : a.val + b.val < M
  · exact Or.inl ((ZMod.val_add_of_lt sm).symm.trans target)
  · have eq' := ZMod.val_add_val_of_le (a := a) (b := b) (Nat.le_of_not_gt sm)
    rw [target] at eq'
    exact Or.inr eq'

/-- A missing residue can only be covered with a carry, by two terms in
the strictly higher part of the canonical prefix. -/
theorem carry_in_top {A : Set ℕ} {M h : ℕ} [NeZero M] (lt : h < M)
    (cover : 1 ≤ sumCount (prefixResidues A M) (h : ZMod M)) (hole : ¬Represents A h) :
    ∃ a ∈ A, ∃ b ∈ A, h < a ∧ a < M ∧ h < b ∧ b < M ∧ a + b = h + M := by
  obtain ⟨a,ha,b,hb,am,bm,eq | eq⟩ := lifts lt cover
  · exact (hole ⟨a,ha,b,hb,eq⟩).elim
  · exact ⟨a,ha,b,hb,by omega,am,by omega,bm,eq⟩

/-- If a canonical cyclic prefix covers a missing ordinary target `h`, then
`h + M` has an ordinary representation. -/
theorem carry_of_hole {A : Set ℕ} {C M h : ℕ} (good : Good A C M) (lt : h < M)
    (hole : ¬Represents A h) : Represents A (h + M) := by
  obtain ⟨hm, bounds⟩ := good
  let _ : NeZero M := ⟨hm.ne'⟩
  obtain ⟨a,ha,b,hb,_,_,_,_,eq⟩ := carry_in_top lt (bounds _).1 hole
  exact ⟨a,ha,b,hb,eq⟩

/-- At the last residue a carry is too large for the prefix. -/
theorem last_residue {A : Set ℕ} {C M : ℕ} (good : Good A C M) : Represents A (M-1) := by
  obtain ⟨hm,bounds⟩ := good
  let _ : NeZero M := ⟨hm.ne'⟩
  obtain ⟨a,ha,b,hb,am,bm,eq | eq⟩ := lifts (h := M-1) (by omega) (bounds _).1
  · exact ⟨a,ha,b,hb,eq⟩
  · omega

/-- Each ordered ordinary representation below the modulus gives a distinct
representation by the canonical cyclic prefix. -/
theorem nat_le_cyclic {A : Set ℕ} {M n : ℕ} [NeZero M] (lt : n < M) :
    sumRep A n ≤ sumCount (prefixResidues A M) (n : ZMod M) := by
  classical
  rw [sumRep_def]
  apply card_le_card_of_injOn
    (fun p : ℕ × ℕ => ((p.1 : ZMod M), (p.2 : ZMod M)))
  · rintro ⟨a,b⟩ hp
    obtain ⟨diag, ha, hb⟩ := mem_filter.mp hp
    have eq : a+b=n := HasAntidiagonal.mem_antidiagonal.mp diag
    have cast_mem {w : ℕ} (small : w < M) (mem : w ∈ A) : (w : ZMod M) ∈ prefixResidues A M := by
      simpa [prefixResidues, ZMod.val_natCast, Nat.mod_eq_of_lt small] using mem
    refine mem_filter.mpr ⟨mem_product.mpr ⟨cast_mem (by omega) ha,cast_mem (by omega) hb⟩,?_⟩
    change (a : ZMod M) + (b : ZMod M) = (n : ZMod M)
    rw [← Nat.cast_add, eq]
  · rintro ⟨a,b⟩ hp ⟨u,v⟩ hq e
    have hab : a+b=n := HasAntidiagonal.mem_antidiagonal.mp (mem_filter.mp hp).1
    have huv : u+v=n := HasAntidiagonal.mem_antidiagonal.mp (mem_filter.mp hq).1
    have h₁ := congrArg (fun p : ZMod M × ZMod M => p.1.val) e
    have h₂ := congrArg (fun p : ZMod M × ZMod M => p.2.val) e
    apply Prod.ext
    · simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt (show a < M by omega),
        Nat.mod_eq_of_lt (show u < M by omega)] using h₁
    · simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt (show b < M by omega),
        Nat.mod_eq_of_lt (show v < M by omega)] using h₂

/-- A uniform cyclic cap on unboundedly many canonical prefixes bounds every
ordinary representation count by the same number. -/
theorem ordinary_cap {A : Set ℕ} {C : ℕ} (unbounded : ∀ x, ∃ M > x, Good A C M)
    (n : ℕ) : sumRep A n ≤ C := by
  obtain ⟨M,lt,hm,bounds⟩ := unbounded n
  let _ : NeZero M := ⟨hm.ne'⟩
  exact (nat_le_cyclic lt).trans (bounds _).2

/-- Bounded gaps between good moduli supply an exact basis after adding bounded
shifts and a finite initial segment. -/
theorem bounded_basis_of_syndetic {A : Set ℕ} {C d : ℕ} (syn : SyndeticPrefixes A C d) :
    ∃ B : Set ℕ, (∀ n, Represents B n) ∧
      ∀ n, sumRep B n ≤ (d+1)^2*C + 2*d := by
  let B := ((range d : Finset ℕ) : Set ℕ) ∪ thicken A d
  refine ⟨B, ?_, ?_⟩
  · intro n
    by_cases small : n < d
    · exact ⟨0,Or.inl (mem_range.mpr (by omega)),n,Or.inl (mem_range.mpr small),Nat.zero_add n⟩
    · obtain ⟨M,gap,upper,good⟩ := syn (n-d)
      obtain ⟨a,ha,b,hb,ab⟩ := last_residue good
      have hi : n-(M-1) ≤ d := by omega
      exact ⟨a+(n-(M-1)), Or.inr ⟨a,ha,_,hi,rfl⟩,
        b, Or.inr ⟨b,hb,0,Nat.zero_le _,Nat.add_zero b⟩, by omega⟩
  · intro n
    have unbounded (x : ℕ) : ∃ M > x, Good A C M := by
      obtain ⟨M,lt,_,good⟩ := syn x
      exact ⟨M,lt,good⟩
    have upper := thicken_upper (d := d) (n := n) (fun m _ => ordinary_cap unbounded m)
    simpa only [B, card_range] using
      (finite_edit_bound (thicken A d) (range d) n).trans (Nat.add_le_add_right upper _)

/-- A bounded exact basis exists if and only if the actual prefixes of one set
are bounded cyclic bases for a syndetic family of moduli. -/
theorem exact_basis_iff_syndetic_prefixes :
    (∃ (A : Set ℕ) (g : ℕ), (∀ n, Represents A n) ∧ ∀ n, sumRep A n ≤ g) ↔
    ∃ (A : Set ℕ) (C d : ℕ), SyndeticPrefixes A C d := by
  constructor
  · rintro ⟨A,g,cover,cap⟩
    refine ⟨A,2*g,0,?_⟩
    intro x
    refine ⟨x+1,by omega,by omega,Nat.zero_lt_succ x,?_⟩
    let _ : NeZero (x+1) := ⟨by omega⟩
    dsimp only
    intro r
    obtain ⟨a,ha,b,hb,ab⟩ := cover r.val
    have pos : 0 < sumRep A r.val := by
      classical
      rw [sumRep_def]
      exact card_pos.mpr ⟨(a,b),mem_filter.mpr ⟨HasAntidiagonal.mem_antidiagonal.mpr ab,ha,hb⟩⟩
    refine ⟨?_,prefix_cap A (x+1) g cap r⟩
    simpa only [ZMod.natCast_zmod_val] using Nat.succ_le_of_lt (pos.trans_le (nat_le_cyclic r.val_lt))
  · rintro ⟨A,C,d,syn⟩
    obtain ⟨B,cover,cap⟩ := bounded_basis_of_syndetic syn
    exact ⟨B,_,cover,cap⟩

open Filter
open scoped Pointwise

/-- The syndetic-prefix criterion for failure of the literal H2. The compactness
step is the published OMA infinite-counterexample lemma. -/
theorem not_h2_iff_syndetic_prefixes :
    (¬ OMA.R_Erdos28_erdos_28_R1_H1_R2.H2) ↔
      ∃ (A : Set ℕ) (C d : ℕ), SyndeticPrefixes A C d := by
  classical
  rw [← exact_basis_iff_syndetic_prefixes]
  constructor
  · intro failed
    by_contra none
    apply failed
    intro g K
    have obstruction : ∃ M : ℕ, ∀ S : Finset ℕ, S ⊆ Iic M →
        (∀ n ≤ M, ∃ a ∈ S, ∃ b ∈ S, a+b=n) → ∃ n ≤ M, g < sumRep (S : Set ℕ) n := by
      by_contra bad
      obtain ⟨A,cover,cap⟩ := OMA.Erdos28DensityTransfer.infinite_counterexample g bad
      exact none ⟨A,g,cover,cap⟩
    obtain ⟨M,obs⟩ := obstruction
    exact ⟨max K M, le_max_left .., cutoff_of_unconditional_bound K obs⟩
  · rintro ⟨A,g,cover,cap⟩ statement
    have full : A+A = Set.univ := Set.eq_univ_of_forall cover
    have top := card_iff_conjecture.mp statement A (by simp [full])
    have upper : limsup (fun n => (sumRep A n : ℕ∞)) atTop ≤ (g : ℕ∞) :=
      limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall (fun n => by exact_mod_cast cap n))
    rw [top] at upper
    exact (ENat.natCast_lt_top g).not_ge upper

/-- If the good moduli meet the positive differences of every infinite
increasing sequence, the original set represents every sufficiently large integer. -/
theorem cofinite_of_difference_intersection {A : Set ℕ} {C : ℕ}
    (meets : ∀ f : ℕ → ℕ, StrictMono f → ∃ i j, i < j ∧ Good A C (f j - f i)) :
    ∃ N, ∀ n ≥ N, Represents A n := by
  classical
  by_contra! gaps
  choose next lo missing using gaps
  let f : ℕ → ℕ := Nat.rec (next 0) (fun _ v => next (2*v+1))
  have step (j : ℕ) : 2*f j < f (j+1) := by
    change 2*f j < next (2*f j+1)
    exact lo _
  have mono : StrictMono f := strictMono_nat_of_lt_succ fun j => by
    have := step j
    omega
  have holes (j : ℕ) : ¬Represents A (f j) := by
    cases j with
    | zero => exact missing 0
    | succ j => exact missing (2*f j+1)
  obtain ⟨i,j,ij,good⟩ := meets f mono
  have far := (step i).trans_le (mono.monotone (Nat.succ_le_of_lt ij))
  have carry := carry_of_hole good (h := f i) (by omega) (holes i)
  rw [show f i + (f j - f i) = f j by omega] at carry
  exact holes j carry

end Astra.Erdos28.CyclicHoles
