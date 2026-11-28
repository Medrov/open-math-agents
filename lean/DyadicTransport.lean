import DyadicBorder
import BorderVector
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! Exact orders of two for the two physical borders from a modular common-row witness. -/
namespace Astra71524.DyadicTransport
open CommonCofactors

/-- Zero has no finite exact order. -/
def ExactTwo (e : ℕ) (x : ℤ) : Prop := (2 : ℤ)^e ∣ x ∧ ¬ (2 : ℤ)^(e+1) ∣ x

theorem exact_iff_valuation (e : ℕ) (x : ℤ) :
    ExactTwo e x ↔ x ≠ 0 ∧ padicValInt 2 x = e := by
  have dvd (f : ℕ) : (2 : ℤ)^f ∣ x ↔ x = 0 ∨ f ≤ padicValInt 2 x := by
    simpa only [Nat.cast_ofNat] using padicValInt_dvd_iff (p := 2) f x
  rw [ExactTwo, dvd, dvd]
  omega

theorem ExactTwo.mul {e f : ℕ} {x y : ℤ} (hx : ExactTwo e x) (hy : ExactTwo f y) :
    ExactTwo (e+f) (x*y) := by
  obtain ⟨xn, ex⟩ := (exact_iff_valuation e x).mp hx
  obtain ⟨yn, ey⟩ := (exact_iff_valuation f y).mp hy
  exact (exact_iff_valuation _ _).mpr ⟨mul_ne_zero xn yn, by rw [padicValInt.mul xn yn, ex, ey]⟩

theorem ExactTwo.signed {e : ℕ} {x : ℤ} (hx : ExactTwo e x) (m : ℕ) :
    ExactTwo e ((-1 : ℤ)^m*x) := by
  rcases Nat.even_or_odd m with h | h <;> simpa [ExactTwo, h.neg_one_pow] using hx

/-- Under the precision threshold, exact order is independent of the integer representative. -/
theorem exact_iff_of_cast_eq {e k : ℕ} {x y : ℤ} (lt : e < k)
    (eq : (x : ZMod (2^k)) = (y : ZMod (2^k))) : ExactTwo e x ↔ ExactTwo e y := by
  have modEq : x ≡ y [ZMOD (2 : ℤ)^k] := by
    simpa using (ZMod.intCast_eq_intCast_iff x y (2^k)).mp eq
  have transfer (f : ℕ) (le : f ≤ k) : (2 : ℤ)^f ∣ x ↔ (2 : ℤ)^f ∣ y :=
    (modEq.of_dvd (pow_dvd_pow (2 : ℤ) le)).dvd_iff
  exact and_congr (transfer e lt.le) (not_congr (transfer (e+1) lt))

/-- Recover the order of one factor from a modular product and the exact order of
the second factor, including when that second factor is even. -/
theorem remove_factor {e a k : ℕ} {x scale y : ℤ} (hs : ExactTwo e scale) (hy : ExactTwo a y)
    (lt : a < k) (eq : ((x*scale : ℤ) : ZMod (2^k)) = (y : ZMod (2^k))) :
    e ≤ a ∧ ExactTwo (a-e) x := by
  obtain ⟨sn, es⟩ := (exact_iff_valuation _ _).mp hs
  obtain ⟨prod, val⟩ := (exact_iff_valuation _ _).mp ((exact_iff_of_cast_eq lt eq).mpr hy)
  have xn : x ≠ 0 := (mul_ne_zero_iff.mp prod).1
  rw [padicValInt.mul xn sn, es] at val
  exact ⟨by omega, (exact_iff_valuation _ _).mpr ⟨xn, by omega⟩⟩

/-- The boundary sums and the last coordinate may be supplied with any integral
representatives of their residues. The old determinant enters only through its order. -/
theorem step_mod (m k d e t b : ℕ) (v : Fin (m+1) → ZMod (2^k)) (last top bot : ℤ)
    (common : ∀ i : Fin m, ModularBorder.rowSum (2^k) m (2*i.val+3) v = 0)
    (liftLast : v (Fin.last m) = (last : ZMod (2^k)))
    (liftTop : ModularBorder.rowSum (2^k) m 1 v = (top : ZMod (2^k)))
    (liftBot : ModularBorder.rowSum (2^k) m (2*m+3) v = (bot : ZMod (2^k)))
    (old : ExactTwo d (block m 3).det) (lastOrder : ExactTwo e last)
    (topOrder : ExactTwo t top) (botOrder : ExactTwo b bot) (prec : d+max t b < k) :
    e ≤ d+min t b ∧ ExactTwo (d+t-e) (block (m+1) 1).det ∧
      ExactTwo (d+b-e) (block (m+1) 3).det := by
  obtain ⟨upper, lower⟩ := DyadicBorder.boundary_products (2^k) m v common
  have topEq : (((block (m+1) 1).det * last : ℤ) : ZMod (2^k)) =
      (((-1)^m * ((block m 3).det * top) : ℤ) : ZMod (2^k)) := by
    simpa only [ModularBorder.D_eq_cast, liftLast, liftTop, Int.cast_mul, Int.cast_pow,
      Int.cast_neg, Int.cast_one] using upper
  have botEq : (((block (m+1) 3).det * last : ℤ) : ZMod (2^k)) =
      (((block m 3).det * bot : ℤ) : ZMod (2^k)) := by
    simpa only [ModularBorder.D_eq_cast, liftLast, liftBot, Int.cast_mul] using lower
  obtain ⟨ht, nextTop⟩ := remove_factor lastOrder ((old.mul topOrder).signed m)
    (show d+t < k by omega) topEq
  obtain ⟨hb, nextBot⟩ := remove_factor lastOrder (old.mul botOrder) (show d+b < k by omega) botEq
  exact ⟨by omega, nextTop, nextBot⟩

/-- Integer-vector form. Only divisibility of the common row sums by the current
power of two is required. -/
theorem step (m k d e t b : ℕ) (v : Fin (m+1) → ℤ)
    (common : ∀ i : Fin m, (2 : ℤ)^k ∣ BorderVector.rowSum m (2*i.val+3) v)
    (old : ExactTwo d (block m 3).det) (lastOrder : ExactTwo e (v (Fin.last m)))
    (topOrder : ExactTwo t (BorderVector.rowSum m 1 v))
    (botOrder : ExactTwo b (BorderVector.rowSum m (2*m+3) v)) (prec : d+max t b < k) :
    e ≤ d+min t b ∧ ExactTwo (d+t-e) (block (m+1) 1).det ∧
      ExactTwo (d+b-e) (block (m+1) 3).det := by
  let w (j : Fin (m+1)) : ZMod (2^k) := (v j : ZMod (2^k))
  have liftSum (r : ℕ) : ModularBorder.rowSum (2^k) m r w =
      (BorderVector.rowSum m r v : ZMod (2^k)) := by
    simp only [ModularBorder.rowSum, BorderVector.rowSum, w, Int.cast_sum, Int.cast_mul]
  apply step_mod m k d e t b w _ _ _ ?_ rfl (liftSum 1) (liftSum (2*m+3)) old lastOrder
    topOrder botOrder prec
  intro i
  rw [liftSum, ZMod.intCast_zmod_eq_zero_iff_dvd]
  simpa using common i

/-- The data supplied at one precision contain no determinant. -/
def Witness (m k e t b : ℕ) : Prop :=
  ∃ v : Fin (m+1) → ℤ, (∀ i : Fin m, (2 : ℤ)^k ∣ BorderVector.rowSum m (2*i.val+3) v) ∧
    ExactTwo e (v (Fin.last m)) ∧ ExactTwo t (BorderVector.rowSum m 1 v) ∧
      ExactTwo b (BorderVector.rowSum m (2*m+3) v)

/-- A whole prefix with varying precisions. Only the initial odd determinant has
to come with an independently known order. -/
theorem prefix_orders (M N : ℕ) (odd even : ℕ → ℕ)
    (seed : ExactTwo (odd M) (block M 3).det)
    (steps : ∀ m, M ≤ m → m < N → ∃ k e t b : ℕ, Witness m k e t b ∧
      odd m + max t b < k ∧ even (m+1) = odd m+t-e ∧ odd (m+1) = odd m+b-e) :
    (∀ m, M ≤ m → m ≤ N → ExactTwo (odd m) (block m 3).det) ∧
    (∀ m, M < m → m ≤ N → ExactTwo (even m) (block m 1).det) := by
  have advance (m : ℕ) (lo : M ≤ m) (hi : m < N) (old : ExactTwo (odd m) (block m 3).det) :
      ExactTwo (even (m+1)) (block (m+1) 1).det ∧ ExactTwo (odd (m+1)) (block (m+1) 3).det := by
    obtain ⟨k, e, t, b, ⟨v, common, last, top, bot⟩, prec, he, ho⟩ := steps m lo hi
    rw [he, ho]
    exact (step m k (odd m) e t b v common old last top bot prec).2
  have odds (m : ℕ) (lo : M ≤ m) : m ≤ N → ExactTwo (odd m) (block m 3).det := by
    induction m, lo using Nat.le_induction with
    | base => exact fun _ => seed
    | succ m lo ih => exact fun hi => (advance m lo (by omega) (ih (by omega))).2
  refine ⟨odds, ?_⟩
  rintro (_ | m) lo hi
  · omega
  · exact (advance m (by omega) (by omega) (odds m (by omega) (by omega))).1

/-- Signed squares double the two transported orders in the original sequence. -/
theorem sequence_orders (m e o : ℕ) (he : ExactTwo e (block m 1).det)
    (ho : ExactTwo o (block m 3).det) :
    ExactTwo (e+e) (OeisA71524.a (2*m)) ∧ ExactTwo (o+o) (OeisA71524.a (2*m+1)) := by
  obtain ⟨even, odd⟩ := Signed.signed_blocks m
  change OeisA71524.a (2*m) = (-1)^m*(block m 1).det^2 at even
  change OeisA71524.a (2*m+1) = (-1)^m*(block m 3).det^2 at odd
  rw [even, odd, pow_two, pow_two]
  exact ⟨(he.mul he).signed m, (ho.mul ho).signed m⟩

end Astra71524.DyadicTransport

#print axioms Astra71524.DyadicTransport.exact_iff_valuation
#print axioms Astra71524.DyadicTransport.ExactTwo.mul
#print axioms Astra71524.DyadicTransport.ExactTwo.signed
#print axioms Astra71524.DyadicTransport.exact_iff_of_cast_eq
#print axioms Astra71524.DyadicTransport.remove_factor
#print axioms Astra71524.DyadicTransport.step_mod
#print axioms Astra71524.DyadicTransport.step
#print axioms Astra71524.DyadicTransport.prefix_orders
#print axioms Astra71524.DyadicTransport.sequence_orders
