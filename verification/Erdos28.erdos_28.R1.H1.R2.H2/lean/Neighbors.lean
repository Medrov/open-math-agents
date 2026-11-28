import PrefixEight
import NeighborsScan

/-!
# Finite prefixes under a nearest-neighbour condition

The scan permits the right endpoint to acquire a neighbour outside the prefix.
Every surviving insertion is tested simultaneously against all the ordered
representation counts through the endpoint.
-/

namespace Astra.Erdos28.Neighbors

open Finset AdditiveCombinatorics

/-- Every selected positive coordinate below the right endpoint has a neighbour.
The first six coordinates are specified separately. -/
def AdjacentBelow (A : Set ℕ) (L : ℕ) : Prop :=
  ∀ a, 0 < a → a < L → a ∈ A → a-1 ∈ A ∨ a+1 ∈ A

-- Byte-lane induction as in CappedWindows.EndMasks.zero_lane. The source
-- word may have unrestricted high digits, which are discarded by the mask.
private theorem zero_lane {c x y : ℕ} (hc : c < 128) (h : (x &&& y) = 0) :
    ((c+256*x) &&& (128+256*y)) = 0 := by
  have small : ∀ a : Fin 128, (a.val &&& 128) = 0 := by decide +kernel
  have h₀ := small ⟨c,hc⟩
  have h₁ : ((c+256*x) &&& (128+256*y)) % 256 = 0 := calc
    _ = ((c+256*x)%256) &&& ((128+256*y)%256) := Nat.and_mod_two_pow (n:=8)
    _ = 0 := by simpa [Nat.mod_eq_of_lt (show c<256 by omega)] using h₀
  have h₂ : ((c+256*x) &&& (128+256*y)) / 256 = 0 := calc
    _ = ((c+256*x)/256) &&& ((128+256*y)/256) := Nat.and_div_two_pow (n:=8)
    _ = 0 := by
      rw [Nat.add_mul_div_left _ _ (by decide : 0<256),
        Nat.add_mul_div_left _ _ (by decide : 0<256),Nat.div_eq_of_lt (show c<256 by omega)]
      simpa using h
  omega

private theorem capTest_complete (k word : ℕ) (small : ∀ n<k,word/256^n%256≤8) :
    capTest (119*units k) (128*units k) word=true := by
  apply beq_iff_eq.mpr
  induction k generalizing word with
  | zero => simp [units]
  | succ k ih =>
    have tail := ih (word/256) (fun n hn => by
      convert small (n+1) (by omega) using 1
      rw [Nat.div_div_eq_div_mul,pow_succ'])
    have top : word%256+119 < 128 := by have := small 0 (by omega); simp at this; omega
    have eqw : word=word%256+256*(word/256) := (Nat.mod_add_div _ _).symm
    change ((word+119*(1+256*units k)) &&& (128*(1+256*units k)))=0
    rw [show word+119*(1+256*units k) = (word%256+119)+256*(word/256+119*units k) by omega,
      show 128*(1+256*units k)=128+256*(128*units k) by ring]
    exact zero_lane top tail

private theorem sub_count {A : Set ℕ} {F : Finset ℕ} (sub : ∀ x∈F,x∈A) (n : ℕ) :
    sumRep (F:Set ℕ) n ≤ sumRep A n := by
  exact OMA.R_Erdos28_erdos_28_R1.monotone_count (fun x h => sub x h) n

private theorem scan_complete (A : Set ℕ) (L : ℕ) (tiny : L<255)
    (rows : ∀ n≤L, 1 ≤ sumRep A n ∧ sumRep A n≤8) (neighbors : AdjacentBelow A L)
    (k n : ℕ) (F : Finset ℕ) (left last : Bool) (endAt : n+k = L+1) (start : 2≤n)
    (old : ∀ a, a∈F ↔ a<n ∧ a∈A)
    (hl : left=true ↔ n-2∈A) (hr : last=true ↔ n-1∈A) :
    scan (119*units (L+1)) (128*units (L+1)) k (PrefixEight.packed F) (256^n)
      left last=true := by
  classical
  induction k generalizing n F left last with
  | zero => rfl
  | succ k ih =>
    have nl : n≤L := by omega
    have near : n+1-2=n-1 := by omega
    have nextPlace : 256^(n+1)=256*256^n := pow_succ' _ _
    by_cases hn : n∈A
    · let G := insert n F
      have newOld (a : ℕ) : a∈G ↔ a<n+1 ∧ a∈A := by
        change a∈insert n F ↔ _
        rw [mem_insert,old]
        constructor
        · rintro (rfl | ⟨lt,ha⟩)
          · exact ⟨by omega,hn⟩
          · exact ⟨by omega,ha⟩
        · rintro ⟨lt,ha⟩
          by_cases eq : a=n
          · exact Or.inl eq
          · exact Or.inr ⟨by omega,ha⟩
      have deg : G ⊆ Iic L := fun a ha => mem_Iic.mpr (by have := (newOld a).1 ha; omega)
      have sm : G.card<256 := lt_of_le_of_lt (card_le_card deg) (by simp; omega)
      have tested := capTest_complete (L+1) (PrefixEight.packed G*PrefixEight.packed G)
        (fun j hj => by
          rw [PrefixEight.coeff_of_square deg sm (by omega)]
          exact (sub_count (fun a ha => ((newOld a).1 ha).2) j).trans (rows j (by omega)).2)
      have fresh : n∉F := fun h => (Nat.lt_irrefl n) ((old n).1 h).1
      have packed : PrefixEight.packed G=PrefixEight.packed F+256^n := by
        simp [G,PrefixEight.packed,fresh,add_comm]
      have next := ih (n+1) G last true (by omega) (by omega) newOld
        (by rwa [near]) (by simpa using hn)
      rw [packed,nextPlace] at next
      rw [packed] at tested
      simp [scan,tested,next]
    · have same (a : ℕ) : a∈F ↔ a<n+1 ∧ a∈A := by
        rw [old]
        by_cases eq : a=n
        · subst a; simp [hn]
        · have e : a<n ↔ a<n+1 := by omega
          rw [e]
      have noSingle : (!(last && !left))=true := by
        cases l : left <;> cases r : last <;> simp
        have prev := hr.mp r
        rcases neighbors (n-1) (by omega) (by omega) prev with yes | yes
        · rw [show n-1-1=n-2 by omega] at yes
          have := hl.mpr yes
          simp_all
        · rw [show n-1+1=n by omega] at yes
          contradiction
      have deg : F ⊆ Iic L := fun a ha => mem_Iic.mpr (by have := (old a).1 ha; omega)
      have sm : F.card<256 := lt_of_le_of_lt (card_le_card deg) (by simp; omega)
      have row : sumRep (F:Set ℕ) n=sumRep A n :=
        OMA.Erdos28DensityTransfer.count_prefix _ _ n (fun a ha => by
          change a∈F ↔ a∈A
          rw [same]; simp [show a<n+1 by omega])
      have covered : 0<PrefixEight.packed F*PrefixEight.packed F/256^n%256 := by
        rw [PrefixEight.coeff_of_square deg sm (by omega),row]
        exact (rows n nl).1
      have next := ih (n+1) F last false (by omega) (by omega) same
        (by rwa [near]) (by simpa using hn)
      rw [nextPlace] at next
      simp [scan,skipTest,noSingle,covered,next]

/-- This bit scan starts after the six required initial points. -/
def possible (L : ℕ) : Bool :=
  scan (119*units (L+1)) (128*units (L+1)) (L-5) (PrefixEight.packed (range 6))
    (256^6) true true

theorem possible_of_adjacent {A : Set ℕ} {L : ℕ} (start : 6≤L) (tiny : L<255)
    (seed : ∀ a≤5,a∈A) (rows : ∀ n≤L, 1 ≤ sumRep A n ∧ sumRep A n≤8)
    (neighbors : AdjacentBelow A L) : possible L=true := by
  unfold possible
  apply scan_complete A L tiny rows neighbors (L-5) 6 (range 6) true true (by omega) (by omega)
  · intro a
    simp only [mem_range]
    exact ⟨fun h => ⟨h,seed _ (by omega)⟩,And.left⟩
  · simp [seed]
  · simp [seed]

private def witness : Finset ℕ :=
  {0,1,2,3,4,5,7,8,13,14,16,17,33,34,36,37,51,52,61,62,75,76,92,93,
    114,115,133,134,155,156,157,178,179,197,198,220,221}

private theorem checked_digit {k word : ℕ}
    (h : PrefixEight.Data.checkDigits k word=true) (n : ℕ) (hn : n<k) :
    1≤word/256^n%256 ∧ word/256^n%256≤8 := by
  induction k generalizing word n with
  | zero => omega
  | succ k ih =>
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp h
    cases n with
    | zero => simpa using of_decide_eq_true first
    | succ n =>
      rw [pow_succ',←Nat.div_div_eq_div_mul]
      exact ih rest n (by omega)

private def word : ℕ := 0x10100000000000000000000000000000000000000000001010000000000000000000000000000000000010100000000000000000000000000000000000000000101010000000000000000000000000000000000000000010100000000000000000000000000000000000101000000000000000000000000000000000000000001010000000000000000000000000000000101000000000000000000000000010100000000000000000101000000000000000000000000000101000101000000000000000000000000000000010100010100000000010100010101010101

private theorem witness_packed : PrefixEight.packed witness=word := by decide +kernel

set_option maxRecDepth 4096 in
private theorem checked_229 : PrefixEight.Data.checkDigits 230 (word*word)=true := by
  decide +kernel

/-- An isolated point is avoidable throughout the prefix ending at 229. -/
theorem witness_229 :
    ∃ T : Finset ℕ, (∀ a≤5,a∈T) ∧ AdjacentBelow (T:Set ℕ) 229 ∧
      ∀ n≤229, 1 ≤ sumRep (T:Set ℕ) n ∧ sumRep (T:Set ℕ) n≤8 := by
  refine ⟨witness,?_,?_,?_⟩
  · have h : ∀ a : Fin 6, a.val∈witness := by decide +kernel
    exact fun a ha => h ⟨a,by omega⟩
  · have h : ∀ a∈witness, 0<a → a-1∈witness ∨ a+1∈witness := by decide +kernel
    exact fun a hpos _ usingA => h a usingA hpos
  · have hi : witness⊆Iic 229 := by decide +kernel
    have size : witness.card<256 := by decide +kernel
    intro n hn
    rw [←PrefixEight.coeff_of_square hi size (by omega : n<2*229+1), witness_packed]
    exact checked_digit checked_229 n (by omega)

end Astra.Erdos28.Neighbors
