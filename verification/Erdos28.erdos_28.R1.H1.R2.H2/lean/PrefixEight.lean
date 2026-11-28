import Equivalence
import PrefixData

/-! The density test at 6 forces the entire initial interval through 5.
The finite witness is checked by multiplying its base-256 generating polynomial.
Prefix agreement uses @anmolspace's lemma from Left to Solve PR 6953. -/

namespace Astra.Erdos28.PrefixEight

open Finset AdditiveCombinatorics

private theorem full_five {S : Finset ℕ} (h : Iic 5 ⊆ S) :
    sumRep (S : Set ℕ) 5 = 6 := by
  rw [OMA.Erdos28DensityTransfer.count_prefix (S : Set ℕ) Set.univ 5
    (fun x hx => ⟨fun _ => Set.mem_univ _, fun _ => h (mem_Iic.mpr hx)⟩)]
  simp [sumRep_def]

private theorem forced_five {A : Set ℕ} (rich : 6 ≤ sumRep A 5) :
    ∀ a ≤ 5, a ∈ A := by
  classical
  rw [sumRep_def] at rich
  have whole : ((antidiagonal 5).filter (fun p => p.1 ∈ A ∧ p.2 ∈ A)) =
      antidiagonal 5 := eq_of_subset_of_card_le (filter_subset ..) (by simpa using rich)
  intro a aLe
  have mem : (a,5-a) ∈ antidiagonal 5 := HasAntidiagonal.mem_antidiagonal.mpr (by dsimp; omega)
  rw [← whole] at mem
  exact (mem_filter.mp mem).2.1

private theorem rep_le_succ (A : Set ℕ) (n : ℕ) : sumRep A n ≤ n+1 := by
  classical
  rw [sumRep_def, ← Nat.card_antidiagonal n]
  exact card_filter_le _ _

/-- Up to the multiplier in H2, the exact density condition starting at 6
reduces to the presence of the six initial summands. -/
theorem density_iff_initial {g L : ℕ} (hL : 6 ≤ L) (short : L ≤ 1024*(g+3)^4)
    (S : Finset ℕ) :
    (∀ N, 6 ≤ N → N ≤ L → N ≤ 1024*(g+3)^4 *
      ((range N).filter (fun n => 6 ≤ sumRep (S : Set ℕ) n)).card) ↔ Iic 5 ⊆ S := by
  classical
  constructor
  · intro dense
    have at6 := dense 6 le_rfl hL
    have nonempty : ((range 6).filter (fun n => 6 ≤ sumRep (S : Set ℕ) n)).Nonempty := by
      by_contra! empty
      rw [empty, card_empty, Nat.mul_zero] at at6
      omega
    obtain ⟨n,hn⟩ := nonempty
    obtain ⟨lt,rich⟩ := mem_filter.mp hn
    have nlt := mem_range.mp lt
    have atMost := rep_le_succ (S : Set ℕ) n
    have eq : n = 5 := by omega
    subst n
    exact fun a ha => forced_five rich a (mem_Iic.mp ha)
  · intro all N hn hNL
    have positive : 0 < ((range N).filter (fun n => 6 ≤ sumRep (S : Set ℕ) n)).card :=
      card_pos.mpr ⟨5, mem_filter.mpr ⟨mem_range.mpr (by omega), (full_five all).ge⟩⟩
    exact (hNL.trans short).trans (Nat.le_mul_of_pos_right _ positive)

/-- Base-256 encoding of the indicator polynomial of a finite set. -/
def packed (S : Finset ℕ) : ℕ := ∑ a ∈ S, 256^a

private lemma digit_of_sum (c : ℕ → ℕ) {m n : ℕ} (hn : n < m) (small : ∀ i < m, c i < 256) :
    (∑ i ∈ range m, c i * 256^i) / 256^n % 256 = c n := by
  induction m generalizing n c with
  | zero => omega
  | succ m ih =>
    have expand : (∑ i ∈ range (m+1), c i * 256^i) =
        c 0 + 256 * (∑ i ∈ range m, c (i+1) * 256^i) := by
      rw [sum_range_succ', mul_sum]
      simp only [pow_zero, mul_one, pow_succ]
      ring_nf
    rw [expand]
    have c0 := small 0 (by omega)
    cases n with
    | zero => simp [Nat.mod_eq_of_lt c0]
    | succ n =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by decide : 0 < 256),
        Nat.div_eq_of_lt c0, zero_add]
      exact ih (fun i => c (i+1)) (by omega) (fun i hi => small _ (by omega))

private theorem rep_le_card_of_first (A : Set ℕ) (S : Finset ℕ) (n : ℕ)
    (first : ∀ a ∈ A, a ∈ S) : sumRep A n ≤ S.card := by
  classical
  rw [sumRep_def]
  apply card_le_card_of_injOn Prod.fst
  · intro p hp
    exact first _ (mem_filter.mp hp).2.1
  · rintro ⟨a,b⟩ hp ⟨c,d⟩ hq e
    have e₁ : a+b=n := HasAntidiagonal.mem_antidiagonal.mp (mem_filter.mp hp).1
    have e₂ : c+d=n := HasAntidiagonal.mem_antidiagonal.mp (mem_filter.mp hq).1
    change a=c at e
    exact Prod.ext e (by change b=d; omega)

theorem coeff_of_square {S : Finset ℕ} {d n : ℕ} (deg : S ⊆ Iic d)
    (small : S.card < 256) (hn : n < 2*d+1) :
    (packed S * packed S) / 256^n % 256 = sumRep (S : Set ℕ) n := by
  classical
  let I := range (2*d+1)
  let f (p : ℕ × ℕ) := p.1+p.2
  have maps : ∀ p ∈ S ×ˢ S, f p ∈ I := by
    intro p hp
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    have h₁ := mem_Iic.mp (deg ha)
    have h₂ := mem_Iic.mp (deg hb)
    apply mem_range.mpr
    dsimp [f]
    omega
  have fiber (j : ℕ) : ((S ×ˢ S).filter (fun p => f p = j)).card = sumRep (S : Set ℕ) j := by
    rw [sumRep_def]
    congr 1
    ext p
    simp only [mem_filter, mem_product, HasAntidiagonal.mem_antidiagonal, mem_coe, f]
    tauto
  have expansion : packed S * packed S = ∑ j ∈ I, sumRep (S : Set ℕ) j * 256^j := by
    calc
      _ = ∑ p ∈ S ×ˢ S, 256^(f p) := by
        rw [sum_product]
        simp only [packed, f, pow_add, sum_mul, mul_sum, mul_comm]
      _ = ∑ j ∈ I, ∑ _ ∈ (S ×ˢ S).filter (fun p => f p = j), 256^j :=
        (sum_fiberwise_of_maps_to' maps (fun j => 256^j)).symm
      _ = _ := by simp only [sum_const, smul_eq_mul, fiber]
  rw [expansion]
  exact digit_of_sum _ hn (fun j _ => (rep_le_card_of_first (S : Set ℕ) S j (fun _ h => h)).trans_lt small)

private abbrev checkDigits := Data.checkDigits

/-- With distinct exponents and fewer than 256 summands, each byte of the
square of the encoded polynomial is the corresponding ordered sum count. -/
theorem list_square_digit {l : List ℕ} {d n : ℕ} (unique : l.Nodup)
    (degree : l.toFinset ⊆ Iic d) (small : l.toFinset.card < 256) (hn : n < 2*d+1) :
    ((l.map (fun a => 256^a)).sum * (l.map (fun a => 256^a)).sum) / 256^n % 256 =
      sumRep (l.toFinset : Set ℕ) n := by
  simpa only [packed,List.sum_toFinset _ unique] using (coeff_of_square degree small hn)

private theorem checkDigits_sound {k word i : ℕ} (h : checkDigits k word = true) (hi : i < k) :
    1 ≤ word / 256^i % 256 ∧ word / 256^i % 256 ≤ 8 := by
  induction k generalizing word i with
  | zero => omega
  | succ k ih =>
    obtain ⟨here,tail⟩ := Bool.and_eq_true_iff.mp h
    cases i with
    | zero => simpa using of_decide_eq_true here
    | succ i =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
      exact ih tail (by omega)

abbrev horizon : ℕ := Data.horizon

private def witness : Finset ℕ := Data.digits.toFinset

private theorem check_list (l : List ℕ) {k : ℕ} (unique : l.Nodup)
    (h : checkDigits k ((l.map (fun a => 256^a)).sum * (l.map (fun a => 256^a)).sum) = true) :
    checkDigits k (packed l.toFinset * packed l.toFinset) = true := by
  simpa only [packed, List.sum_toFinset _ unique] using h

set_option exponentiation.threshold 4096 in
private theorem checked : checkDigits (horizon+1) (packed witness * packed witness) = true :=
  check_list Data.digits (by decide +kernel) Data.checked

private theorem witness_bounds (n : ℕ) (hn : n ≤ horizon) :
    1 ≤ sumRep (witness : Set ℕ) n ∧ sumRep (witness : Set ℕ) n ≤ 8 := by
  have maximum : witness.sup id ≤ horizon := by decide +kernel
  have degree : witness ⊆ Iic horizon := fun _ ha =>
    mem_Iic.mpr ((Finset.le_sup (f := id) ha).trans maximum)
  have small : witness.card < 256 := by decide +kernel
  rw [← coeff_of_square degree small (by omega : n < 2*horizon+1)]
  exact checkDigits_sound checked (by omega)

private theorem cover_of_rep {A : Set ℕ} {n : ℕ} (pos : 0 < sumRep A n) :
    ∃ a ∈ A, ∃ b ∈ A, a+b=n := by
  classical
  rw [sumRep_def] at pos
  obtain ⟨p,hp⟩ := card_pos.mp pos
  obtain ⟨diag,ha,hb⟩ := mem_filter.mp hp
  exact ⟨p.1,ha,p.2,hb,HasAntidiagonal.mem_antidiagonal.mp diag⟩

/-- No endpoint through the certified horizon can serve as the H2 witness
for any cap at least eight and any starting index at least six. -/
theorem cutoff_lower {g K L : ℕ} (hg : 8 ≤ g) (hK : 6 ≤ K) (hKL : K ≤ L)
    (hL : L ≤ horizon) : ¬ CutoffWorks g K L := by
  classical
  let S := witness.filter (· ≤ L)
  have sub : S ⊆ Iic L := fun _ h => mem_Iic.mpr (mem_filter.mp h).2
  have agreeRep (n : ℕ) (hn : n ≤ L) : sumRep (S : Set ℕ) n = sumRep (witness : Set ℕ) n :=
    OMA.Erdos28DensityTransfer.count_prefix _ _ n (fun x hx => by simp [S, hx.trans hn])
  have cover (n : ℕ) (hn : n ≤ L) : ∃ a ∈ S, ∃ b ∈ S, a+b=n := by
    apply cover_of_rep (A := (S : Set ℕ))
    rw [agreeRep n hn]
    exact (witness_bounds n (hn.trans hL)).1
  have init : Iic 5 ⊆ witness := by decide +kernel
  have all : Iic 5 ⊆ S := fun a ha =>
    mem_filter.mpr ⟨init ha, (mem_Iic.mp ha).trans (by omega)⟩
  have short : L ≤ 1024*(g+3)^4 := calc
    L ≤ horizon := hL
    _ ≤ 1024*11^4 := by decide
    _ ≤ 1024*(g+3)^4 := by gcongr; omega
  have dense := (density_iff_initial (hK.trans hKL) short S).mpr all
  intro works
  obtain ⟨n,hn,big⟩ := works S sub cover (fun N hKN hNL => dense N (hK.trans hKN) hNL)
  rw [agreeRep n hn] at big
  exact (Nat.not_lt_of_ge ((witness_bounds n (hn.trans hL)).2.trans hg)) big

end Astra.Erdos28.PrefixEight
