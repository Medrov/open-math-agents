import NeighborsScan

/-!
# Kernel certificate for the adjacent-element search

Every zero in the hint splits off one subtree. Its proof is reflexivity after
kernel evaluation of the actual scan. Every one joins the surviving children
by `scan_split`. A false hint gives an ill-typed proof. The hint controls
memory use and carries no mathematical assumption.
-/

namespace Astra.Erdos28.NeighborsKernel
open Lean Elab Command Neighbors

private structure Cursor where
  tape : Nat
  serial : Nat := 0

private def boolExpr (b : Bool) : Expr := mkConst (if b then ``Bool.true else ``Bool.false)

private def equation (bias mask k p b : Nat) (left last : Bool) : Expr :=
  let x := mkAppN (mkConst ``Neighbors.scan) #[mkNatLit bias,mkNatLit mask,mkNatLit k,
    mkNatLit p,mkNatLit b,boolExpr left,boolExpr last]
  mkApp3 (mkConst ``Eq [.succ .zero]) (mkConst ``Bool) x (boolExpr false)

private def literalProof : Expr :=
  mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (boolExpr false)

private def install (name : Name) (ty value : Expr) : CoreM Expr := do
  addDecl (.thmDecl {name, levelParams:=[], type:=ty, value})
  return mkConst name

private def certify (bias mask : Nat) : (fuel p b : Nat) → (left last : Bool) →
    StateT Cursor CoreM Expr
  | 0, _, _, _, _ => throwError "the submitted split entered an accepting leaf"
  | k+1, p, b, left, last => do
    let c ← get
    set ({tape:=c.tape/2, serial:=c.serial+1} : Cursor)
    let current := equation bias mask (k+1) p b left last
    let label := Name.num `Astra.Erdos28.NeighborsKernel.chunk c.serial
    if c.tape%2=0 then
      return ← install label current literalProof
    let skipped ← if skipTest p b left last then certify bias mask k p (256*b) last false
      else pure (mkConst ``True.intro)
    let taken ← if capTest bias mask ((p+b)*(p+b)) then certify bias mask k (p+b) (256*b) last true
      else pure (mkConst ``True.intro)
    let proof := mkAppN (mkConst ``Neighbors.scan_split) #[mkNatLit bias,mkNatLit mask,
      mkNatLit k,mkNatLit p,mkNatLit b,boolExpr left,boolExpr last,skipped,taken]
    return ← install label current proof

elab "certify_neighbor_scan " name:ident " for " lim:num " from " n:num
    " with " packed:num ", " left:num ", " last:num " by " hint:num : command => do
  let L := lim.getNat
  let i := n.getNat
  let p := packed.getNat
  let b := 256^i
  let u := units (L+1)
  let l := left.getNat != 0
  let r := last.getNat != 0
  let k := L+1-i
  let outName := (← getCurrNamespace) ++ name.getId
  liftCoreM do
    let (proof,c) ← (certify (119*u) (128*u) k p b l r).run {tape:=hint.getNat}
    unless c.tape=0 do throwError "unused trailing split hints"
    discard <| install outName (equation (119*u) (128*u) k p b l r) proof

-- 6,614 direct evaluations and 9,489 splitting nodes. The leading zero
-- hints of the final subtree are implicit in the natural-number encoding.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
certify_neighbor_scan scan_230 for 230 from 6 with 1103823438081, 1, 1 by 0x018c7ff8001fff7ff0003ffe001fffbffc03f0ffbe07f03ff7c0fe1e3878791fffff0fc007ff0003ffefff007e1f80ff0f8f1c3c3c3c1fffffc1fcf807ff6fc7c37e3e00007fffe0007ffefc737ffe00fe00ffc07fe0001ffffe01ff800fffe01ff01fe007fe07ff07fffe1f8007fc00ffc03fc1fffc3e07fc01f9ff003ff9f003ffe03ff01ff1fe001ffe7c003ffe00ffe01ff3fc003ffc0ff7cfe0ff80ffc007ffc07f9fe003fe7e3fc1ff03fe07f807fc0fdfe007fdf80ff03fc007ff81fbf8000ffff1ff07fc0ff819ff0003fffffe07f807f81fbffffc003f9e07e0f8e07f7fff00007ff83f3ecfff8000007ffc007fffffffc03ffe3f89f8003fffdf007fdf80fe007fefc07e0fc01fe1f003fe1f001ff87ffff80fefccc3ff800ffdff803f03f0fffa003ffe000fff800fffbff80007ffc7bffc00ffef81fc0ffbe07f07ce3878791ffffe003ffdfbc8000ffff0001fffbff00003ffeffe0000fffdffe01f87f7e07f0f87c3c3c39f07c1fff1fffff800187ffffbbc0001ffff0001fff803ffdffc007ff80003fff9efff001ffefce3be400003fffff80003fffbff8001fffc0000fffdffe0007fff7e1fb80001ffffdfb87eefff807f803ff00ffc0001fffff007fc03fc00ffc0ffc1ffff800ff83ff03ff03f01ffff0fe01ff00ff8007fffcff80003ffff7e000fffff00ffe01ff807fc3ff00001ffffefc0000ffffff003ffc01ff9fe00001fffff3f81fe003ffe01ff7f000007ffffe7f3f07f81fe01ff01fdfe001fbf800ffff00000ff83fffffc0007fff9fe3f83fc0dfe0007ffffff03fc03fc0fdffffc007ff0000003ffffffe7fe018fe1ffff80000fffe3f007fffff87e0fff00fff03ffc007ff001ffffff87e003fffff01ff07ff8007fffe0003ffffff87e01ff01fe007fc3fffff8003ffe00ffe00007ff007fffff801807ff9ffff80fc00001ffffffc000001ffffffe3f807f807ffffc0001ffffff003fff0fff803ff9fe0007ffe03ff80007fe7ff8033ffc0781ffffc801ffccc1ffff80003ff007ff007fe3e00ffcc7fffff80001ffc01ffffffe0001ffc01ffffffe003fff003fffffefe00003fe00ffffffe03001ffffff803fe3ffe003ff1fffc03ff807ff800ffe00ff81ffff80001ffc03ffc01ffe007ffffffe000fffffc003fff801ffefe003ff8198003ff807ff803ffffffc0003ffc00ffc600ff807ffffff006001fffffe007ff07c03fcfff03fc07ff0031fffe001fffc007ffdfc03ff003ffc0667fff003fe003ffcc3ccc003ffc00ffc03ffffffc001ffe00ffef003fffff003ff87879ffe03fe07fe07fe000ffff000fffcff1ff803ffc007fff0007ff07c3fff8001fff000fff8000ffffc03ffc1e00fffffc0001fffc007ff8007ff81801ffffff800ffe001fffc007ffc1fff21f0f007ffffc07f81ff03ff037fe0007ff000fff7fe0003ff803fffe00ffdfe007ff1ffc01ffe0007f9ffc001ffc007ff07dffc0001fff8003ffe0f83fffe001ff8007ffc000fffcffe001ffc01ffc001fff80fffe000fff007ff80ff8ffe1e7ff80003ffe7fc07fe067ff001fff00ff7ff00001fff8007ffbff800007ffe01ffeffe0003fffc00ffdff00003ffff8003ffe003ff9ffe0003feffe007fbff80ff800ff00ff7ff003fc001fff003ff7ff0003ff8001fff8007ff9ffe0003ff8000fffe003ff9ffe001ffc01ffc00ffe007fe01feffe03f0007ff80003ffc7fffffc07ffe00003ffffff87ff07c0000ffbffffffffe00007ffffe001ffffe0003fffff0f07c0ffcff83fc80ffe1ffc01ff03fff81ffc07ffe07fc7fe00ffff000ffe03ff87ff001fffffffe003fe03fe0000fffff81fe00fff83f03f803fe07fe3fff8003f81ffffc3f03fc007fc0fc7ff80000ffff003f983ffffc03ff780ff3ffe0001fff7c0007dfff87f81ffe0ffe7f0001fffc0fff9800000ffffffe7fc1bf0007fff001fff0ffe6fe07f001fff3f0fffe001fffc007ffdf0fffe0007fffc001fffdf0e0ffff800fffc003fff7c1e0ffff8007fff001fff1ffbfffffe0ff037f8cff000307ffffc07fde000fffdf8001ffffe01ff807fc3fe000330fffffc03ff780001ffffcfe0ff003ffc01ff9fc00ff9f00007fffe7f07f81fe00ffc0fdfc01fef83f801ff9f800007ffffc7f83fc1fc0003fffffe0fe1c07f83effffc01fc7ff007fc3e01feffc0f83e0f87ffe01f98ffe0fde03fb83e1e381f7efffc00000ffbff803ff1f003ff83fb07dfffe00ffe007ff8e7ff87c00000fffffffc01fff03ff000000fffffffbe000000ffffffff001fffdf0f800fffbf0001fffef801ff7e07c1f81f0f803fc3e007fc3ffff80198e007feffffc00fffcfc7c0fdff80feffc0fdff803fdff001ff801ffdff80f83e6387fff8001fffe00ffdc000000ffffe0007fffffe303f07c0fc001ffff07c1fffffc0001ffe1fff0003ffc00ffeffe007ff00ffc3dffe000007ffffff7c000001ffffffff001fffdf0fc3fbf0003fffdf180ffbf07c7878791e1c6ffffe07ef001fff807fc000fff7fef0007ffe01ff007ffde0001ff1fffe000003ffe003ffffff87c1f03f03f03f03f07c1fffffe0003ffe003ffe00ffffc001fff8000fffc007ffdff80000dfff7ff0000ffe7ffc0003fff7c31fdf8003fffcfff0c1fff87c1e7c3c33e467c8c7e1c63fffff20001ffffbbc00ffdc00ffe0001fffe0001ffffe003ffee0001ffff000cffffc0003ffff0f81f9c1f81f81f81f81f81ffffff80003fff003ffff8000ffff000007efffc007ffdffc001fff80001fff8007ffdffe000fffdf8f007fff3c3e03fe07fffbd1f77ff

end Astra.Erdos28.NeighborsKernel
