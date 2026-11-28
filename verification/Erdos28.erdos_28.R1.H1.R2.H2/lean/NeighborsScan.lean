import Lean

/-! The arithmetic part of the finite search for pairs of neighbouring elements. -/

namespace Astra.Erdos28.Neighbors

def units : Nat → Nat
  | 0 => 0
  | k+1 => 1+256*units k

def capTest (bias mask word : Nat) : Bool :=
  ((word+bias) &&& mask) == 0

def skipTest (p b : Nat) (left last : Bool) : Bool :=
  !(last && !left) && decide (0 < p*p/b%256)

/-- The two flags record occupancy of the preceding two positions. A successful
insertion checks all coefficient bytes up to the common endpoint. -/
def scan (bias mask : Nat) : Nat → Nat → Nat → Bool → Bool → Bool
  | 0, _, _, _, _ => true
  | k+1, p, b, left, last =>
    (skipTest p b left last && scan bias mask k p (256*b) last false) ||
    (capTest bias mask ((p+b)*(p+b)) &&
      scan bias mask k (p+b) (256*b) last true)

/-- A proof of an empty subtree can use separate proofs about its surviving
children. Failed side conditions are checked by reduction. -/
theorem scan_split (bias mask k p b : Nat) (left last : Bool)
    (skipped : if skipTest p b left last then scan bias mask k p (256*b) last false=false else True)
    (taken : if capTest bias mask ((p+b)*(p+b)) then
      scan bias mask k (p+b) (256*b) last true=false else True) :
    scan bias mask (k+1) p b left last=false := by
  cases a : skipTest p b left last <;> cases z : capTest bias mask ((p+b)*(p+b)) <;>
    simp_all [scan]

end Astra.Erdos28.Neighbors
