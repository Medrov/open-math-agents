import RootMoments
import LiteralScale
import ForcedPairs

/-! A lower bound on the number of uniquely represented off-diagonal sums in
each finite covered prefix under a cap of nine ordered representations. -/

namespace Astra.Erdos28.UniqueSums

open Finset AdditiveCombinatorics
open scoped Classical

noncomputable def twice (A : Set ℕ) (N : ℕ) : Finset ℕ :=
  (range N).filter (fun n => sumRep A n = 2)

/-- The first half of the coefficient range uses only the lower half of the
summands. All losses from cutting off larger summands fit in the geometric tail. -/
theorem two_count (S : Finset ℕ) {N : ℕ} (large : 67108864≤N)
    (bounds : ∀ n < N, 1 ≤ sumRep (S:Set ℕ) n ∧ sumRep (S:Set ℕ) n ≤ 9) :
    N ≤ 768*(twice (S:Set ℕ) N).card := by
  let T := S.filter (fun a => 2*a<N)
  let q : ℝ := 16/(N:ℝ)
  let t := 1-q
  let X := ∑ a∈T,t^a
  let μ := q*X^2
  let E := q*∑ n∈range N,(sumRep (T:Set ℕ) n:ℝ)^2*t^n
  let J := ∑ k∈range N,RootKernel.coeff k^2*t^k
  let U := (twice (S:Set ℕ) N).card
  have npositive : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have n16 : (16:ℝ)≤N := by exact_mod_cast (show 16≤N by omega)
  have hq : 0<q := div_pos (by norm_num) npositive
  have ht : 0≤t := sub_nonneg.mpr ((div_le_one₀ npositive).mpr n16)
  have total : q+t=1 := by dsimp [t]; ring
  have scale : (N:ℝ)*q=16 := by dsimp [q]; field_simp
  have qsmall : q ≤ 1/(2048:ℝ)^2 := by
    have h : (67108864:ℝ) ≤ N := by exact_mod_cast large
    nlinarith only [mul_le_mul_of_nonneg_right h hq.le,scale]
  have oldparam : q≤1/(648:ℝ)^2 := qsmall.trans (by norm_num)
  have rootSq := Real.sq_sqrt hq.le
  have little : Real.sqrt q≤1/2048 := by nlinarith
  have μ9 : μ≤9 := (RootMoments.estimates S N 9 t q hq ht total (by decide) bounds).1
  have x0 : 0≤X := sum_nonneg (fun a _ => pow_nonneg ht a)
  have x3 : Real.sqrt q*X≤3 := by
    have sq : (Real.sqrt q*X)^2 = μ := by rw [mul_pow,rootSq]
    nlinarith
  have j0 : 0≤J := sum_nonneg (fun k _ => mul_nonneg (sq_nonneg _) (pow_nonneg ht k))
  have jsmall : Real.sqrt q*J≤75/2048 := by
    have h := RootKernel.mass_with_head hq oldparam N
    change Real.sqrt q*J ≤ 11*Real.sqrt q+1/32 at h
    linarith
  have xprod : (Real.sqrt q)*(Real.sqrt q*X) = q*X := by
    rw [← mul_assoc,← sq,rootSq]
  have prod : (Real.sqrt q*X)*(Real.sqrt q*J)=q*X*J := by
    nlinarith only [congrArg (·*(X*J)) rootSq]
  have qx : q*X ≤ 3/2048 := by
    have h := mul_le_mul little x3 (mul_nonneg (Real.sqrt_nonneg _) x0) (by norm_num)
    rw [xprod] at h
    linarith
  have qxj : q*X*J ≤ 225/2048 := by
    have h := mul_le_mul x3 jsmall (mul_nonneg (Real.sqrt_nonneg _) j0) (by norm_num)
    rw [prod] at h
    linarith
  have tail := LiteralScale.tail (show 1024≤N by omega) hq ht total scale
  have counts := RootMoments.two_moment S N t q hq ht total bounds
  change E+32*(1-t^((N+1)/2)) ≤ 12*μ+12*(q*(U:ℝ))+21*(q*X) at counts
  have spectral := RootSpectrum.baseline_of_kernel RootKernel.coeff RootKernel.coeff_nonneg
    RootKernel.convolution_antidiagonal T N (fun a ha => (mem_filter.mp ha).2)
    (11/2) (by norm_num) q t hq ht total
  change μ ≤ E-2*(11/2)*μ+(11/2)^2+2*(11/2)*q*X*J at spectral
  by_contra! insufficient
  have few : (768:ℝ)*(U:ℝ)<N := by exact_mod_cast insufficient
  have cost := mul_lt_mul_of_pos_right few hq
  nlinarith only [counts,spectral,tail,qx,qxj,cost,scale]

/-- A target disappears from the intersection only if one of the two subsets
misses it. The numerical bound applies even to subsets with arbitrary holes. -/
theorem common_sums (S : Finset ℕ) {N : ℕ} (large : 67108864≤N)
    (bounds : ∀ n < N, 1 ≤ sumRep (S:Set ℕ) n ∧ sumRep (S:Set ℕ) n ≤ 9)
    (B C : Set ℕ) (bsub : B ⊆ (S:Set ℕ)) (csub : C ⊆ (S:Set ℕ)) :
    let good (D : Set ℕ) (n : ℕ) := ∃ a∈D, ∃ b∈D, a+b=n
    N ≤ 768*(((range N).filter (good (B∩C))).card +
      ((range N).filter (fun n => ¬ good B n)).card +
      ((range N).filter (fun n => ¬ good C n)).card) := by
  let good (D : Set ℕ) (n : ℕ) := ∃ a∈D, ∃ b∈D, a+b=n
  let I := (range N).filter (good (B∩C))
  let X := (range N).filter (fun n => ¬ good B n)
  let Y := (range N).filter (fun n => ¬ good C n)
  have sub : twice (S:Set ℕ) N ⊆ (I∪X)∪Y := by
    intro n hn
    obtain ⟨within,counts⟩ := mem_filter.mp hn
    by_cases hb : good B n
    · by_cases hc : good C n
      · obtain ⟨a,ha,b,hb',eq⟩ := hb
        obtain ⟨ac,bc⟩ := ForcedPairs.retained csub counts.le (bsub ha) (bsub hb') eq hc
        have common : good (B∩C) n := ⟨a,⟨ha,ac⟩,b,⟨hb',bc⟩,eq⟩
        exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨within,common⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨within,hc⟩)
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨within,hb⟩))
  have cards := (card_le_card sub).trans (card_union_le ..)
  have bound : (twice (S:Set ℕ) N).card ≤ I.card+X.card+Y.card :=
    cards.trans (Nat.add_le_add_right (card_union_le I X) _)
  exact (two_count S large bounds).trans (Nat.mul_le_mul_left _ bound)

/-- Limiting moments of k subbases with negligible overlap are incompatible
with a common effective even cap of at most 2k²+2. Here low is their least
limiting mean and ambient is the mean for the containing basis. -/
theorem packing_cap {k G low ambient : ℝ} (positive : 1≤k) (lower : 2≤low)
    (first : low≤(low-2)*(G-low)) (last : ambient≤(ambient-2)*(G-ambient))
    (separated : k^2*low≤ambient) : 2*k^2+2<G := by
  by_contra! small
  have strict : 2<low := by
    by_contra! h
    have h₂ : low=2 := le_antisymm h lower
    rw [h₂] at first
    norm_num at first
  have product := mul_lt_mul_of_pos_left
    (show G-low-1<2*k^2 by linarith only [small,strict]) (sub_pos.mpr strict)
  have gain : 2*k^2+1<ambient := by nlinarith only [product,first,separated]
  have large : 2<ambient := by nlinarith only [gain,positive,sq_nonneg (k-1)]
  have overhead : 1<G-ambient := by
    by_contra! h
    have bad := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr large.le)
      (show G-ambient-1≤0 by linarith)
    nlinarith only [last,bad]
  linarith

end Astra.Erdos28.UniqueSums
