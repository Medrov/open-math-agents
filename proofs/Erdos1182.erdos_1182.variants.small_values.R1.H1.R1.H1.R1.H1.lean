import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R1_H1_R1


/-! The eight-vertex covering. An arbitrary connected graph contains one of 23 spanning trees.
Its four supplementary edges are checked by an exhaustive fixed-weight truth table. -/

/- Basic bit-parallel soundness lemmas. -/

namespace Astra1182
open List

/-- All assignments to a set of Boolean variables can be evaluated in parallel by natural-number bit operations. -/
def Bit (a j : Nat) := a.testBit j = true
def ones (w : Nat) := (1 <<< w) - 1
def join (w l r : Nat) := (l &&& ones w) ||| (r <<< w)

@[simp] theorem ones_bit {w j} : Bit (ones w) j ↔ j < w := by
  simp [Bit, ones, Nat.shiftLeft_eq]
@[simp] theorem and_bit {a b j} : Bit (a &&& b) j ↔ Bit a j ∧ Bit b j := by simp [Bit]
@[simp] theorem or_bit {a b j} : Bit (a ||| b) j ↔ Bit a j ∨ Bit b j := by simp [Bit]
theorem up_bit {a w j} : Bit (a <<< w) j ↔ w ≤ j ∧ Bit a (j-w) := by simp [Bit]
theorem join_low {w l r j} (h : j < w) : Bit (join w l r) j ↔ Bit l j := by
  simp [join, up_bit, h, Nat.not_le_of_gt h]
theorem join_high {w l r j} (h : w ≤ j) : Bit (join w l r) j ↔ Bit r (j-w) := by
  simp [join, up_bit, h, Nat.not_lt_of_ge h]

/-- Truth table for variable j among the first k Boolean variables. -/
def plane : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, j =>
    if j = k then join (2^k) 0 (ones (2^k))
    else let p := plane k j; join (2^k) p p

theorem realizes (f : Nat → Prop) (k : Nat) :
    ∃ t < 2^k, ∀ j < k, Bit (plane k j) t ↔ f j := by
  induction k with
  | zero => exact ⟨0, by decide, by simp⟩
  | succ k ih =>
    obtain ⟨t, ht, H⟩ := ih
    by_cases hk : f k
    · refine ⟨2^k+t, by rw [Nat.pow_succ]; omega, ?_⟩
      intro j hj
      have ht' : 2^k ≤ 2^k+t := by omega
      by_cases hjk : j = k
      · subst j
        simpa [plane, join_high ht', hk] using ht
      · simpa [plane, hjk, join_high ht'] using H j (by omega)
    · refine ⟨t, by rw [Nat.pow_succ]; omega, ?_⟩
      intro j hj
      by_cases hjk : j = k
      · subst j
        rw [plane, if_pos rfl, join_low ht]
        simp [Bit, hk]
      · simpa [plane, hjk, join_low ht] using H j (by omega)

def meet (u : Nat) (p : Nat → Nat) (s : List Nat) := s.foldr (fun x a => p x &&& a) u
def union (f : α → Nat) (s : List α) := s.foldr (fun x a => f x ||| a) 0
theorem meet_bit {u p s j} (hu : Bit u j) :
    Bit (meet u p s) j ↔ ∀ x ∈ s, Bit (p x) j := by
  induction s with
  | nil => simp [meet, hu]
  | cons x s ih => simpa [meet] using and_congr_right (fun _ : Bit (p x) j => ih)
theorem union_bit {f : α → Nat} {s j} :
    Bit (union f s) j ↔ ∃ x ∈ s, Bit (f x) j := by
  induction s with
  | nil => simp [union, Bit]
  | cons x s ih => simpa [union] using or_congr_right ih

def entries (k mask : Nat) : List Nat := (List.range k).filter mask.testBit
def positive (k mask : Nat) := meet (ones (2^k)) (plane k) (entries k mask)
def negative (k mask : Nat) := meet (ones (2^k)) (fun i => ones (2^k) ^^^ plane k i) (entries k mask)

theorem positive_at {k t m} (ht : t < 2^k) :
    Bit (positive k m) t ↔ ∀ i ∈ entries k m, Bit (plane k i) t :=
  meet_bit (ones_bit.mpr ht)
theorem negative_at {k t m} (ht : t < 2^k) :
    Bit (negative k m) t ↔ ∀ i ∈ entries k m, ¬Bit (plane k i) t := by
  rw [negative, meet_bit (ones_bit.mpr ht)]
  have hU := ones_bit.mpr ht
  simp only [Bit] at *
  simp [hU]

end Astra1182

/- Spanning-tree certificates obtained by adjoining one vertex. -/
namespace Astra1182.Trees
open SimpleGraph

abbrev V := Fin 8
def ends : Fin 28 → V × V :=
  ![(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),
    (2,3),(2,4),(2,5),(2,6),(2,7),(3,4),(3,5),(3,6),(3,7),(4,5),(4,6),(4,7),(5,6),(5,7),(6,7)]

def label (code : Nat) (i : V) : V := Fin.ofNat 8 (code >>> (3*i.val))
def fits (G : SimpleGraph V) (tree : Nat) (π : V ≃ V) :=
  ∀ t : Fin 28, tree.testBit t.val = true → G.Adj (π (ends t).1) (π (ends t).2)
def supportBelow (n tree : Nat) := ∀ t : Fin 28, tree.testBit t.val = true →
  (ends t).1.val < n ∧ (ends t).2.val < n
instance (n tree) : Decidable (supportBelow n tree) := by unfold supportBelow; infer_instance

abbrev Rule := Nat × Nat × Nat × Nat

def distinctEdge (u v a b : V) := (u=a ∧ v=b) ∨ (u=b ∧ v=a)
instance (u v a b) : Decidable (distinctEdge u v a b) := by unfold distinctEdge; infer_instance

def ruleValid (n : Nat) (t : Rule) : Prop :=
  Function.Injective (label t.2.2.2) ∧
  ∀ h : Fin 28, t.2.2.1.testBit h.val = true →
    let u := label t.2.2.2 (ends h).1
    let v := label t.2.2.2 (ends h).2
    distinctEdge u v (Fin.ofNat 8 t.2.1) (Fin.ofNat 8 n) ∨
    ∃ e : Fin 28, t.1.testBit e.val = true ∧ distinctEdge u v (ends e).1 (ends e).2
instance (n t) : Decidable (ruleValid n t) := by unfold ruleValid; infer_instance

theorem crossing (G : SimpleGraph V) (hc : G.Connected) (π : V ≃ V) {n : Nat}
    (hpos : 0<n) (hsmall : n<8) :
    ∃ a b : V, a.val<n ∧ n≤b.val ∧ G.Adj (π a) (π b) := by
  by_contra no
  let inside (x : V) := (π.symm x).val<n
  have step (x y : V) (adj : G.Adj x y) (hx : inside x) : inside y := by
    by_contra hy
    apply no
    refine ⟨π.symm x, π.symm y, hx, Nat.le_of_not_gt hy, ?_⟩
    simpa using adj
  have along {x y : V} (p : G.Walk x y) : inside x → inside y := by
    induction p with
    | nil => exact id
    | cons edge _ ih => exact fun h => ih (step _ _ edge h)
  let last : V := ⟨n, hsmall⟩
  have first : inside (π 0) := by simpa [inside] using hpos
  have final := along (hc.preconnected (π 0) (π last)).some first
  simp [inside,last] at final

theorem grow {G : SimpleGraph V} {n tree : Nat} (hsmall : n<8)
    (support : supportBelow n tree) (π : V ≃ V) (hπ : fits G tree π)
    {a b : V} (ha : a.val<n) (hb : n≤b.val) (hab : G.Adj (π a) (π b))
    {r : Rule} (rfrom : r.1=tree) (rpoint : r.2.1=a.val) (valid : ruleValid n r) :
    ∃ φ : V ≃ V, fits G r.2.2.1 φ := by
  classical
  let last : V := ⟨n,hsmall⟩
  let swap := Equiv.swap last b
  have unchanged (x : V) (hx : x.val<n) : swap x=x := by
    apply Equiv.swap_apply_of_ne_of_ne
    · exact fun h => (Nat.ne_of_lt hx) (congrArg Fin.val h)
    · exact fun h => (Nat.ne_of_lt (Nat.lt_of_lt_of_le hx hb)) (congrArg Fin.val h)
  let perm := Equiv.ofBijective (label r.2.2.2) (Finite.injective_iff_bijective.mp valid.1)
  refine ⟨perm.trans (swap.trans π), ?_⟩
  intro t hbit
  change G.Adj (π (swap (label r.2.2.2 (ends t).1))) (π (swap (label r.2.2.2 (ends t).2)))
  obtain hnew | ⟨z, hz, hpair⟩ := valid.2 t hbit
  · have point : Fin.ofNat 8 r.2.1 = a := by simp [rpoint]
    have last' : Fin.ofNat 8 n = last := by apply Fin.ext; simp [last, Nat.mod_eq_of_lt hsmall]
    have sw : swap last = b := Equiv.swap_apply_left _ _
    rcases hnew with ⟨hu,hv⟩ | ⟨hu,hv⟩
    · simpa only [hu,hv,point,last',unchanged a ha,sw] using hab
    · simpa only [hu,hv,point,last',unchanged a ha,sw] using hab.symm
  · rw [rfrom] at hz
    obtain ⟨hu',hv'⟩ := support z hz
    rcases hpair with ⟨hu,hv⟩ | ⟨hu,hv⟩
    · simpa only [hu,hv,unchanged _ hu',unchanged _ hv'] using hπ z hz
    · simpa only [hu,hv,unchanged _ hu',unchanged _ hv'] using (hπ z hz).symm

theorem spanning (G : SimpleGraph V) (hc : G.Connected) (shapes : Nat → List Nat)
    (rules : Nat → List Rule) (initial : 0 ∈ shapes 1)
    (small : ∀ r : Fin 7, ∀ tree ∈ shapes (r.val+1), supportBelow (r.val+1) tree)
    (closed : ∀ r : Fin 7, ∀ tree ∈ shapes (r.val+1), ∀ a : V, a.val<r.val+1 →
        ∃ t ∈ rules (r.val+1), t.1=tree ∧ t.2.1=a.val ∧ t.2.2.1 ∈ shapes (r.val+2) ∧ ruleValid (r.val+1) t) :
    ∃ tree ∈ shapes 8, ∃ π : V ≃ V, fits G tree π := by
  have build (k : Nat) (hk : k≤7) : ∃ tree ∈ shapes (k+1), ∃ π : V ≃ V, fits G tree π := by
    induction k with
    | zero => exact ⟨0, initial, Equiv.refl _, by simp [fits]⟩
    | succ k ih =>
      obtain ⟨tree, ht, π, hπ⟩ := ih (by omega)
      let r : Fin 7 := ⟨k, by omega⟩
      obtain ⟨a,b,ha,hb,hab⟩ := crossing G hc π (n := k+1) (by omega) (by omega)
      obtain ⟨rule,_,source,point,child,valid⟩ := closed r tree ht a ha
      exact ⟨rule.2.2.1,child,grow (by omega) (small r tree ht) π hπ ha hb hab source point valid⟩
  exact build 7 (by decide)
end Astra1182.Trees

/- Bit-parallel exhaustive checking of assignments of a prescribed Hamming weight. -/
namespace Astra1182.Weight
open Astra1182

def weight (s : Finset Nat) (k : Nat) := ((Finset.range k).filter (· ∈ s)).card

theorem weight_succ (s : Finset Nat) (k : Nat) :
    weight s (k+1) = weight s k + if k∈s then 1 else 0 := by
  by_cases h : k∈s <;> simp [weight,Finset.range_add_one,h,Finset.filter_insert]

theorem width_succ (k r : Nat) :
    (k+1).choose r = k.choose r + if r=0 then 0 else k.choose (r-1) := by
  cases r <;> simp [Nat.choose_succ_succ,Nat.add_comm]

def plane : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k+1, r, j =>
    let w := k.choose r
    if j=k then join w 0 (ones (if r=0 then 0 else k.choose (r-1)))
    else join w (plane k r j) (if r=0 then 0 else plane k (r-1) j)

theorem realizes (s : Finset Nat) (k : Nat) :
    ∃ t < k.choose (weight s k), ∀ j < k, Bit (plane k (weight s k) j) t ↔ j∈s := by
  induction k with
  | zero => exact ⟨0,by simp [weight],by simp⟩
  | succ k ih =>
    obtain ⟨t,ht,cert⟩ := ih
    by_cases hk : k∈s
    · let low := k.choose (weight s k+1)
      have hr : weight s (k+1) = weight s k+1 := by simp [weight_succ,hk]
      have bound : low ≤ low+t := by omega
      refine ⟨low+t, ?_, ?_⟩
      · rw [hr, Nat.choose_succ_succ]
        dsimp only [low]
        simp only [Nat.succ_eq_add_one]
        omega
      · intro j hj
        by_cases h : j=k
        · subst j
          simpa [hr, plane, ← show low=k.choose (weight s k+1) from rfl, join_high bound, hk] using ht
        · simpa [hr, plane, h, ← show low=k.choose (weight s k+1) from rfl, join_high bound] using cert j (by omega)
    · have hr : weight s (k+1) = weight s k := by simp [weight_succ,hk]
      refine ⟨t, ?_, ?_⟩
      · rw [hr,width_succ]; omega
      · intro j hj
        by_cases h : j=k
        · subst j; rw [hr, plane, if_pos rfl, join_low ht]; simp [Bit,hk]
        · simpa [hr, plane,h,join_low ht] using cert j (by omega)

def absent (k r mask : Nat) :=
  meet (ones (k.choose r)) (fun i => ones (k.choose r) ^^^ plane k r i) (entries k mask)

theorem absent_at {k r t m} (ht : t<k.choose r) :
    Bit (absent k r m) t ↔ ∀ i ∈ entries k m, ¬Bit (plane k r i) t := by
  rw [absent, meet_bit (ones_bit.mpr ht)]
  have hU := ones_bit.mpr ht
  simp only [Bit] at *
  simp [hU]
end Astra1182.Weight

/- A spanning tree leaves four further edges. Check only subsets of this weight. -/
namespace Astra1182.Trees
open SimpleGraph Astra1182.Weight

theorem edgeCount (G : SimpleGraph V) [DecidableRel G.Adj] : G.edgeSet.ncard=G.edgeFinset.card :=
  Set.ncard_eq_toFinset_card' _

def edgeAt (t : Fin 28) : Sym2 V := s((ends t).1,(ends t).2)
theorem edgeInj : Function.Injective edgeAt := by decide
theorem edgeOnto : ∀ i j : V, i≠j → ∃ t : Fin 28, ends t = (i,j) ∨ ends t=(j,i) := by decide

abbrev Witness := Nat × Nat × Nat
def forbidden (m : Nat) (x y : V) := m.testBit ((min x y).val*8+(max x y).val)
theorem symmForbidden (m) (x y : V) : forbidden m x y = forbidden m y x := by
  simp [forbidden,min_comm x y,max_comm x y]
def valid (tree : Nat) (w : Witness) :=
  w.2.1 ∈ [36169948434793600,70781333153792] ∧ Function.Injective (label w.2.2) ∧
  tree &&& w.1 = 0 ∧ ∀ t : Fin 28,
    forbidden w.2.1 (label w.2.2 (ends t).1) (label w.2.2 (ends t).2) = w.1.testBit t.val
instance (tree w) : Decidable (valid tree w) := by unfold valid; infer_instance

def ids (G : SimpleGraph V) [DecidableRel G.Adj] := Finset.univ.filter (fun t : Fin 28 => G.Adj (ends t).1 (ends t).2)
def treeIDs (tree : ℕ) := Finset.univ.filter (fun t : Fin 28 => tree.testBit t.val)

theorem card_ids (G : SimpleGraph V) [DecidableRel G.Adj] :
    (ids G).card = G.edgeFinset.card := by
  have imageEq : (ids G).image edgeAt = G.edgeFinset := by
    ext z
    induction z using Sym2.inductionOn with | hf i j
    constructor
    · intro hz
      obtain ⟨t,ht,e⟩ := Finset.mem_image.mp hz
      rw [← e]
      apply mem_edgeFinset.mpr
      exact (Finset.mem_filter.mp ht).2
    · intro hz
      have hij := (G.mem_edgeSet).mp (mem_edgeFinset.mp hz)
      obtain ⟨t,ht|ht⟩ := edgeOnto i j hij.ne
      · exact Finset.mem_image.mpr ⟨t,by simp [ids,ht,hij],by simp [edgeAt,ht]⟩
      · exact Finset.mem_image.mpr ⟨t,by simp [ids,ht,hij.symm],by simp [edgeAt,ht,Sym2.eq_swap]⟩
  rw [← imageEq, Finset.card_image_of_injective _ edgeInj]

theorem withFour (G : SimpleGraph V) (size : G.edgeSet.ncard=11) (tree : Nat)
    (emb : fits G tree (Equiv.refl V)) (treeSize : (treeIDs tree).card = 7)
    (wits : List Witness) (valids : ∀ w∈wits, valid tree w)
    (cover : union (fun w => absent 28 4 w.1) wits = ones (Nat.choose 28 4)) :
    ∃ m ∈ [36169948434793600,70781333153792], ∃ e : V ↪ V,
      ∀ i j, G.Adj i j → forbidden m (e i) (e j)=false := by
  classical
  let extra := ids G \ treeIDs tree
  let s := extra.image Fin.val
  have inc : treeIDs tree ⊆ ids G := by
    intro t ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,emb t (Finset.mem_filter.mp ht).2⟩
  have extra_size : s.card=4 := by
    rw [show s.card = extra.card from Finset.card_image_of_injective _ Fin.val_injective]
    rw [show extra.card = (ids G).card-(treeIDs tree).card from Finset.card_sdiff_of_subset inc]
    rw [card_ids, treeSize, ← edgeCount, size]
  have contained (i : Nat) (hi : i∈s) : i<28 := by
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hi
    exact t.isLt
  have hw : weight s 28 = 4 := by
    have eq : (Finset.range 28).filter (·∈s)=s := by
      ext i
      constructor
      · exact fun h => (Finset.mem_filter.mp h).2
      · exact fun h => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (contained i h),h⟩
    simpa only [weight,eq] using extra_size
  obtain ⟨t,ht,real⟩ := Weight.realizes s 28
  rw [hw] at ht real
  have bit := ones_bit.mpr ht
  rw [←cover, union_bit] at bit
  obtain ⟨w,wmem,wh⟩ := bit
  obtain ⟨member,inj,disjoint,bits⟩ := valids w wmem
  refine ⟨w.2.1, member, ⟨label w.2.2,inj⟩, ?_⟩
  have onEdge (e : Fin 28) (he : G.Adj (ends e).1 (ends e).2) : w.1.testBit e.val=false := by
    apply Bool.eq_false_iff.mpr
    intro hf
    have d := congrArg (fun z : Nat => z.testBit e.val) disjoint
    have noTree : tree.testBit e.val=false := by simpa [Nat.testBit_and, hf] using d
    have es : e.val ∈ s := Finset.mem_image.mpr ⟨e, by simp [extra,ids,treeIDs,he,noTree],rfl⟩
    have zero := (absent_at ht).1 wh e.val (by simp [entries,hf,e.isLt])
    exact zero ((real _ e.isLt).2 es)
  intro i j hij
  change forbidden w.2.1 (label w.2.2 i) (label w.2.2 j) = false
  obtain ⟨e,eh|eh⟩ := edgeOnto i j hij.ne
  · simpa [eh] using (bits e).trans (onEdge e (by simpa [eh] using hij))
  · simpa [eh,symmForbidden _ (label _ j) (label _ i)] using (bits e).trans (onEdge e (by simpa [eh] using hij.symm))

end Astra1182.Trees

/- Explicit growth witnesses and coverings of the twenty-three eight-vertex trees. -/
namespace Astra1182.Trees
open Astra1182.Weight
def shapes : Nat → List Nat
  | 1 => [0]
  | 2 => [1]
  | 3 => [129]
  | 4 => [385, 8321]
  | 5 => [897, 24705, 270465]
  | 6 => [1921, 25729, 57473, 303233, 794753, 4464769]
  | 7 => [3969, 59521, 123009, 368769, 796801, 860289, 1843329, 5513345, 12853377, 33857665, 38019201]
  | 8 => [8065, 63617, 127105, 254081, 499841, 864385, 991361, 1847425, 1974401, 3940481, 5644417, 7610497, 12857473, 12984449, 14950529, 29630593, 33988737, 40116353, 54796417, 105128065, 135078017, 139731073, 172236929]
  | _ => []
def rules : Nat → List Rule
  | 1 => [(0, 0, 1, 16434824)]
  | 2 => [(1, 0, 129, 16434817),
      (1, 1, 129, 16434824)]
  | 3 => [(129, 0, 8321, 16434698),
      (129, 1, 385, 16434824),
      (129, 2, 8321, 16434824)]
  | 4 => [(385, 0, 24705, 16430148),
      (385, 1, 897, 16434824),
      (385, 2, 24705, 16429140),
      (385, 3, 24705, 16425052),
      (8321, 0, 270465, 16433235),
      (8321, 1, 24705, 16433235),
      (8321, 2, 24705, 16434824),
      (8321, 3, 270465, 16434824)]
  | 5 => [(897, 0, 57473, 16397381),
      (897, 1, 1921, 16434824),
      (897, 2, 57473, 16396373),
      (897, 3, 57473, 16392285),
      (897, 4, 57473, 16359525),
      (24705, 0, 794753, 16397381),
      (24705, 1, 25729, 16434824),
      (24705, 2, 57473, 16434824),
      (24705, 3, 303233, 16406152),
      (24705, 4, 303233, 16373896),
      (270465, 0, 4464769, 16417436),
      (270465, 1, 794753, 16417436),
      (270465, 2, 303233, 16434824),
      (270465, 3, 794753, 16434824),
      (270465, 4, 4464769, 16434824)]
  | 6 => [(1921, 0, 123009, 16135238),
      (1921, 1, 3969, 16434824),
      (1921, 2, 123009, 16134230),
      (1921, 3, 123009, 16130142),
      (1921, 4, 123009, 16097382),
      (1921, 5, 123009, 15835246),
      (25729, 0, 860289, 16135238),
      (25729, 1, 59521, 15945811),
      (25729, 2, 59521, 16205448),
      (25729, 3, 860289, 15893150),
      (25729, 4, 860289, 15631014),
      (25729, 5, 860289, 14824558),
      (57473, 0, 1843329, 16135238),
      (57473, 1, 59521, 16434824),
      (57473, 2, 123009, 16434824),
      (57473, 3, 368769, 16148104),
      (57473, 4, 368769, 16115848),
      (57473, 5, 368769, 15854216),
      (303233, 0, 5513345, 16135238),
      (303233, 1, 860289, 16188060),
      (303233, 2, 368769, 16434824),
      (303233, 3, 860289, 16205448),
      (303233, 4, 5513345, 15996134),
      (303233, 5, 33857665, 16434824),
      (794753, 0, 12853377, 16135238),
      (794753, 1, 796801, 16434824),
      (794753, 2, 860289, 16434824),
      (794753, 3, 1843329, 16434824),
      (794753, 4, 5513345, 16205448),
      (794753, 5, 5513345, 15947400),
      (4464769, 0, 38019201, 16258277),
      (4464769, 1, 12853377, 16258277),
      (4464769, 2, 5513345, 16258277),
      (4464769, 3, 5513345, 16434824),
      (4464769, 4, 12853377, 16434824),
      (4464769, 5, 38019201, 16434824)]
  | 7 => [(3969, 0, 254081, 14038087),
      (3969, 1, 8065, 16434824),
      (3969, 2, 254081, 14037079),
      (3969, 3, 254081, 14032991),
      (3969, 4, 254081, 14000231),
      (3969, 5, 254081, 13738095),
      (3969, 6, 254081, 11640951),
      (59521, 0, 1974401, 14038087),
      (59521, 1, 63617, 16434824),
      (59521, 2, 127105, 14599816),
      (59521, 3, 991361, 11731615),
      (59521, 4, 991361, 11469479),
      (59521, 5, 991361, 9372335),
      (59521, 6, 1974401, 1455223),
      (123009, 0, 3940481, 14038087),
      (123009, 1, 127105, 16434824),
      (123009, 2, 254081, 16434824),
      (123009, 3, 499841, 14055048),
      (123009, 4, 499841, 14022792),
      (123009, 5, 499841, 13761160),
      (123009, 6, 499841, 11664520),
      (368769, 0, 7610497, 14038087),
      (368769, 1, 991361, 14123676),
      (368769, 2, 499841, 16434824),
      (368769, 3, 991361, 14141064),
      (368769, 4, 7610497, 13898983),
      (368769, 5, 33988737, 14599816),
      (368769, 6, 33988737, 12535432),
      (796801, 0, 12984449, 14038087),
      (796801, 1, 1847425, 12518044),
      (796801, 2, 864385, 14599816),
      (796801, 3, 1847425, 14599816),
      (796801, 4, 12984449, 12063975),
      (796801, 5, 12984449, 9966831),
      (796801, 6, 12984449, 1455223),
      (860289, 0, 14950529, 14038087),
      (860289, 1, 864385, 16434824),
      (860289, 2, 991361, 16434824),
      (860289, 3, 1974401, 14599816),
      (860289, 4, 5644417, 14141064),
      (860289, 5, 5644417, 13883016),
      (860289, 6, 135078017, 16434824),
      (1843329, 0, 29630593, 14038087),
      (1843329, 1, 1847425, 16434824),
      (1843329, 2, 1974401, 16434824),
      (1843329, 3, 3940481, 16434824),
      (1843329, 4, 7610497, 14141064),
      (1843329, 5, 7610497, 13883016),
      (1843329, 6, 7610497, 11789960),
      (5513345, 0, 54796417, 14038087),
      (5513345, 1, 12984449, 14423269),
      (5513345, 2, 5644417, 16434824),
      (5513345, 3, 7610497, 16434824),
      (5513345, 4, 14950529, 14599816),
      (5513345, 5, 40116353, 14599816),
      (5513345, 6, 139731073, 16434824),
      (12853377, 0, 105128065, 14038087),
      (12853377, 1, 12857473, 16434824),
      (12853377, 2, 12984449, 16434824),
      (12853377, 3, 14950529, 16434824),
      (12853377, 4, 29630593, 16434824),
      (12853377, 5, 54796417, 14599816),
      (12853377, 6, 54796417, 12535432),
      (33857665, 0, 139731073, 14038087),
      (33857665, 1, 135078017, 14123676),
      (33857665, 2, 33988737, 16434824),
      (33857665, 3, 135078017, 14141064),
      (33857665, 4, 139731073, 13898983),
      (33857665, 5, 135078017, 9431688),
      (33857665, 6, 139731073, 9180535),
      (38019201, 0, 172236929, 14722862),
      (38019201, 1, 105128065, 14722862),
      (38019201, 2, 54796417, 14722862),
      (38019201, 3, 40116353, 16434824),
      (38019201, 4, 54796417, 16434824),
      (38019201, 5, 105128065, 16434824),
      (38019201, 6, 172236929, 16434824)]
  | _ => []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem supports : ∀ r : Fin 7, ∀ t ∈ shapes (r.val+1), supportBelow (r.val+1) t := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem closed : ∀ r : Fin 7, ∀ tree ∈ shapes (r.val+1), ∀ a : V, a.val<r.val+1 →
    ∃ t ∈ rules (r.val+1), t.1=tree ∧ t.2.1=a.val ∧ t.2.2.1 ∈ shapes (r.val+2) ∧ ruleValid (r.val+1) t := by decide +kernel
def w0 : List Witness := [(154927216, 70781333153792, 8972859),
    (71458846, 70781333153792, 2207100),
    (42188904, 70781333153792, 3350907),
    (250650624, 70781333153792, 5432903),
    (43859974, 70781333153792, 1256185),
    (86540366, 70781333153792, 8512637),
    (256778240, 70781333153792, 12199495),
    (153305126, 70781333153792, 11035451),
    (13467704, 70781333153792, 969850),
    (60031068, 70781333153792, 13419581),
    (3612746, 70781333153792, 5774139),
    (1745012, 70781333153792, 3737853),
    (62963794, 70781333153792, 3821755),
    (103882804, 70781333153792, 3247034),
    (1884206, 70781333153792, 1616636),
    (29024256, 70781333153792, 4668167),
    (226558010, 70781333153792, 7381437),
    (251773008, 70781333153792, 11145470),
    (144851052, 70781333153792, 11025532),
    (107831296, 70781333153792, 13019335),
    (217513984, 70781333153792, 11580807),
    (21274702, 70781333153792, 12637436),
    (146899058, 70781333153792, 13996220),
    (101326962, 70781333153792, 5931772),
    (47783948, 70781333153792, 1129401),
    (188923928, 70781333153792, 6734014),
    (204333056, 70781333153792, 6646087),
    (3031126, 70781333153792, 4397820),
    (188760170, 70781333153792, 5034428),
    (65798180, 70781333153792, 13453881),
    (211755008, 70781333153792, 7400071),
    (171049014, 70781333153792, 7537789),
    (42262570, 70781333153792, 839034),
    (99827712, 70781333153792, 11485831),
    (236650564, 70781333153792, 11601849),
    (152395788, 70781333153792, 2906302),
    (230850608, 70781333153792, 9347513),
    (71417976, 70781333153792, 12984573),
    (81264760, 70781333153792, 13541948),
    (136552532, 70781333153792, 9995643),
    (160456746, 70781333153792, 13910778),
    (17129574, 70781333153792, 3683645),
    (70877236, 70781333153792, 13535354),
    (113344616, 70781333153792, 3318203),
    (28286976, 70781333153792, 4667719),
    (12959766, 70781333153792, 1659707)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem case0 : (treeIDs 8065).card = 7 ∧
    (∀ w ∈ w0, valid 8065 w) ∧ union (fun w => absent 28 4 w.1) w0 = ones (Nat.choose 28 4) := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
def w1 : List Witness := [(3342960, 36169948434793600, 12064535),
    (125829402, 36169948434793600, 7528983),
    (14287884, 36169948434793600, 3136644),
    (218891778, 36169948434793600, 14870114),
    (73729288, 36169948434793600, 6749344),
    (199753824, 70781333153792, 11641406),
    (51446038, 36169948434793600, 3518214),
    (202441286, 36169948434793600, 15996694),
    (42861092, 36169948434793600, 3538052),
    (204734524, 70781333153792, 6875197),
    (144966694, 36169948434793600, 7654423),
    (176292184, 36169948434793600, 16106006),
    (39585320, 70781333153792, 939505),
    (140640550, 36169948434793600, 11316998),
    (86050564, 36169948434793600, 10866352),
    (155320618, 36169948434793600, 11301654),
    (14222144, 36169948434793600, 4054050),
    (101123168, 36169948434793600, 12293316),
    (23594584, 70781333153792, 6472690),
    (108265986, 36169948434793600, 7535682),
    (23461974, 70781333153792, 8435133),
    (44107288, 36169948434793600, 4121628),
    (26280974, 36169948434793600, 1373974),
    (202900820, 70781333153792, 6687730),
    (196018176, 70781333153792, 9742215),
    (4784972, 36169948434793600, 384167),
    (226689074, 70781333153792, 11591867),
    (152175658, 36169948434793600, 12366102),
    (47186732, 70781333153792, 1267658),
    (86900750, 70781333153792, 10692731),
    (40632440, 70781333153792, 3810877),
    (214040880, 36169948434793600, 16200212),
    (77726742, 36169948434793600, 10987270),
    (2164508, 36169948434793600, 380590)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem case1 : (treeIDs 63617).card = 7 ∧
    (∀ w ∈ w1, valid 63617 w) ∧ union (fun w => absent 28 4 w.1) w1 = ones (Nat.choose 28 4) := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
def w2 : List Witness := [(135005722, 36169948434793600, 2811431),
    (39192596, 36169948434793600, 4111492),
    (188743978, 36169948434793600, 7758359),
    (128975874, 36169948434793600, 12302402),
    (214040880, 36169948434793600, 16200212),
    (19923820, 70781333153792, 5782476),
    (84805152, 36169948434793600, 15132194),
    (202900038, 36169948434793600, 11410455),
    (84543514, 36169948434793600, 10989846),
    (8785188, 36169948434793600, 3423420),
    (197135440, 70781333153792, 7512561),
    (73401692, 70781333153792, 4384716),
    (195824128, 70781333153792, 5555767),
    (14683186, 36169948434793600, 3617831),
    (45875304, 70781333153792, 3353147),
    (152306758, 36169948434793600, 11324439),
    (43518732, 70781333153792, 1260497),
    (23595778, 36169948434793600, 6446202),
    (170000934, 36169948434793600, 12326678),
    (204738304, 70781333153792, 6875183),
    (170526984, 36169948434793600, 16096290),
    (228851740, 70781333153792, 12108859),
    (43124496, 36169948434793600, 3651760),
    (80478324, 70781333153792, 12989501),
    (117442168, 70781333153792, 5943756),
    (30933084, 70781333153792, 12932668),
    (1444408, 36169948434793600, 3434151),
    (52560652, 36169948434793600, 15031324),
    (213912834, 36169948434793600, 7815290),
    (129499172, 70781333153792, 7673918),
    (103286116, 70781333153792, 4622835),
    (217317444, 70781333153792, 11057214),
    (125042768, 70781333153792, 8824382),
    (191627332, 70781333153792, 10856510),
    (137890868, 70781333153792, 13994442)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem case2 : (treeIDs 127105).card = 7 ∧
    (∀ w ∈ w2, valid 127105 w) ∧ union (fun w => absent 28 4 w.1) w2 = ones (Nat.choose 28 4) := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
def w3 : List Witness := [(61866754, 36169948434793600, 8150114),
    (151521834, 36169948434793600, 7660583),
    (73664586, 36169948434793600, 10872855),
    (38798652, 70781333153792, 714700),
    (248254976, 70781333153792, 6970383),
    (84677716, 70781333153792, 10622962),
    (170925136, 70781333153792, 11636177),
    (136319852, 70781333153792, 9967069),
    (138675478, 36169948434793600, 2800679),
    (30415874, 36169948434793600, 8278130),
    (44826732, 70781333153792, 13412924),
    (103287092, 70781333153792, 13503434),
    (96470640, 70781333153792, 4608499),
    (68947458, 36169948434793600, 1034866),
    (190058498, 36169948434793600, 16115778),
    (160698636, 70781333153792, 6835150),
    (14159922, 36169948434793600, 3618839),
    (13111052, 70781333153792, 1660897),
    (27269984, 70781333153792, 11283937),
    (255066152, 70781333153792, 9909305),
    (252706908, 70781333153792, 9265725),
    (142613624, 70781333153792, 5300701),
    (23600130, 36169948434793600, 10696826),
    (211815682, 36169948434793600, 12421234),
    (202904322, 36169948434793600, 11406458),
    (121903872, 70781333153792, 4574255),
    (31195236, 70781333153792, 2840635),
    (35918410, 36169948434793600, 10839591),
    (43519512, 70781333153792, 1228241),
    (243794028, 70781333153792, 5366333),
    (6032688, 70781333153792, 977361),
    (142875428, 70781333153792, 13903841),
    (69994012, 70781333153792, 12761546),
    (213915160, 70781333153792, 6705622),
    (18090604, 70781333153792, 13391308),
    (125829402, 36169948434793600, 7528983),
    (127664148, 70781333153792, 2799678),
    (150732872, 70781333153792, 7034937),
    (106174208, 70781333153792, 13018663)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem case3 : (treeIDs 254081).card = 7 ∧
    (∀ w ∈ w3, valid 254081 w) ∧ union (fun w => absent 28 4 w.1) w3 = ones (Nat.choose 28 4) := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
def w4 : List Witness := [(203442468, 36169948434793600, 15998108),
    (14162946, 36169948434793600, 1521786),
    (43009856, 36169948434793600, 3536946),
    (188743978, 36169948434793600, 7758359),
    (103829524, 36169948434793600, 15637636),
    (21514322, 36169948434793600, 6803734),
    (25171576, 70781333153792, 5816797),
    (95421186, 36169948434793600, 15490146),
    (241696844, 70781333153792, 10130491),
    (34086256, 70781333153792, 2756075),
    (547432, 36169948434793600, 7402542),
    (202900018, 36169948434793600, 7804951),
    (58727960, 70781333153792, 13226465),
    (134239572, 36169948434793600, 14784686),
    (14699568, 36169948434793600, 3634204),
    (52429582, 36169948434793600, 6642727),
    (154146860, 70781333153792, 11539955),
    (240130816, 70781333153792, 5348399),
    (27280482, 36169948434793600, 15520022),
    (261619736, 70781333153792, 5422137),
    (140511526, 36169948434793600, 7646247),
    (213928964, 36169948434793600, 7828002),
    (47711012, 70781333153792, 1129422),
    (72356426, 36169948434793600, 10871847),
    (176690690, 36169948434793600, 7848050),
    (165675068, 70781333153792, 7029309),
    (125304928, 70781333153792, 11428921),
    (1576732, 70781333153792, 1645035),
    (79708466, 36169948434793600, 1037078),
    (230689872, 70781333153792, 9347534),
    (143676176, 36169948434793600, 7665714),
    (251659864, 70781333153792, 10138058),
    (160448590, 70781333153792, 4998077),
    (73401692, 70781333153792, 4384716),
    (34606904, 70781333153792, 1121771),
    (188765188, 36169948434793600, 11498018),
    (216012544, 70781333153792, 10828839)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem case4 : (treeIDs 499841).card = 7 ∧
    (∀ w ∈ w4, valid 499841 w) ∧ union (fun w => absent 28 4 w.1) w4 = ones (Nat.choose 28 4) := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
def w5 : List Witness := [(188907778, 36169948434793600, 11486160),
    (69223732, 36169948434793600, 6462631),
    (28314216, 70781333153792, 7619570),
    (42075676, 36169948434793600, 3072167),
    (73435210, 36169948434793600, 15118614),
    (202506802, 36169948434793600, 12423446),
    (125878592, 36169948434793600, 15655696),
    (168838228, 36169948434793600, 7837830),
    (214057218, 36169948434793600, 11428816),
    (2132780, 36169948434793600, 839342),
    (218140164, 36169948434793600, 11518514),
    (22184528, 36169948434793600, 10974404),
    (14698546, 36169948434793600, 4052230),
    (255855656, 70781333153792, 5648881),
    (103941384, 36169948434793600, 15637538),
    (160448590, 70781333153792, 4998077),
    (28313346, 36169948434793600, 7363706),
    (101745250, 36169948434793600, 8294678),
    (43122972, 36169948434793600, 3526278),
    (37882412, 36169948434793600, 3530919),
    (4328756, 36169948434793600, 3115182),
    (176210200, 36169948434793600, 2024148),
    (25346168, 70781333153792, 5816573),
    (143787084, 36169948434793600, 16037910),
    (186649346, 36169948434793600, 12335218),
    (180537856, 70781333153792, 3490039),
    (262144044, 70781333153792, 11739707),
    (38801192, 70781333153792, 1392097),
    (133172224, 70781333153792, 7742007),
    (71450984, 36169948434793600, 10609431),
    (77726742, 36169948434793600, 10987270),
    (71353930, 70781333153792, 2281139),
    (153111312, 36169948434793600, 11335730),
    (47218734, 70781333153792, 1158269),
    (86034456, 36169948434793600, 15130836)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem case5 : (treeIDs 864385).card = 7 ∧
    (∀ w ∈ w5, valid 864385 w) ∧ union (fun w => absent 28 4 w.1) w5 = ones (Nat.choose 28 4) := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
def w6 : List Witness := [(22041680, 36169948434793600, 10974236),
    (186649346, 36169948434793600, 12335218),
    (8427876, 36169948434793600, 8161454),
    (44090912, 36169948434793600, 4121824),
    (205553994, 36169948434793600, 14856982),
    (103827476, 36169948434793600, 8297604),
    (218140164, 36169948434793600, 11518514),
    (43028508, 36169948434793600, 3651606),
    (14698546, 36169948434793600, 4052230),
    (76546830, 36169948434793600, 2972711),
    (130028128, 70781333153792, 11354609),
    (3184744, 36169948434793600, 12093095),
    (153109548, 36169948434793600, 11335702),
    (173020418, 36169948434793600, 7833714),
    (83935544, 36169948434793600, 6480663),
    (54542674, 36169948434793600, 6542102),
    (44041754, 36169948434793600, 3073063),
    (100667000, 70781333153792, 13242845),
    (28318722, 36169948434793600, 12073082),
    (214958196, 70781333153792, 5610556),
    (104880644, 36169948434793600, 7533106),
    (1099352, 36169948434793600, 451815),
    (162530116, 70781333153792, 8928206),
    (51381526, 36169948434793600, 3058727),
    (188749336, 70781333153792, 6734294),
    (134239572, 36169948434793600, 14784686),
    (86032462, 70781333153792, 10530044),
    (247470152, 70781333153792, 11612657),
    (143676176, 36169948434793600, 7665714),
    (140511526, 36169948434793600, 7646247),
    (159402594, 70781333153792, 5267059),
    (90210334, 70781333153792, 6431677)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem case6 : (treeIDs 991361).card = 7 ∧
    (∀ w ∈ w6, valid 991361 w) ∧ union (fun w => absent 28 4 w.1) w6 = ones (Nat.choose 28 4) := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
def w7 : List Witness := [(134235932, 36169948434793600, 2750510),
    (29589792, 36169948434793600, 8278928),
    (27280482, 36169948434793600, 15520022),
    (73549842, 36169948434793600, 15118740),
    (218205188, 36169948434793600, 16188130),
    (37882664, 36169948434793600, 3530940),
    (201425226, 36169948434793600, 11404183),
    (44091416, 36169948434793600, 4121796),
    (167936596, 36169948434793600, 11473175),
    (125961732, 36169948434793600, 15655458),
    (96472120, 70781333153792, 13550026),
    (102793826, 36169948434793600, 15634710),
    (37830994, 36169948434793600, 967575),
    (203442468, 36169948434793600, 15998108),
    (144770122, 36169948434793600, 16036118),
    (39928872, 36169948434793600, 3663044),
    (86049308, 36169948434793600, 10877062),
    (186649346, 36169948434793600, 12335218),
    (205652274, 36169948434793600, 11502358),
    (12684608, 36169948434793600, 3617082),
    (151175288, 70781333153792, 10002685),
    (71452748, 36169948434793600, 10871063),
    (125878530, 36169948434793600, 7529424),
    (23201806, 36169948434793600, 10778390),
    (8490042, 70781333153792, 1437324),
    (222412880, 70781333153792, 10887422),
    (226496096, 70781333153792, 11575774),
    (16846132, 36169948434793600, 4040750),
    (142690890, 70781333153792, 3428019),
    (134336004, 36169948434793600, 1950578),
    (69403158, 36169948434793600, 10590678),
    (127926380, 70781333153792, 11316284),
    (247611416, 70781333153792, 6967422)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem case7 : (treeIDs 1847425).card = 7 ∧
    (∀ w ∈ w7, valid 1847425 w) ∧ union (fun w => absent 28 4 w.1) w7 = ones (Nat.choose 28 4) := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
def w8 : List Witness := [(188829700, 36169948434793600, 16114434),
    (2199088, 36169948434793600, 3605756),
    (125829474, 36169948434793600, 12173847),
    (8426316, 36169948434793600, 6355118),
    (218120504, 36169948434793600, 11432470),
    (73435210, 36169948434793600, 15118614),
    (46220818, 70781333153792, 708337),
    (213914370, 36169948434793600, 11427962),
    (41996326, 36169948434793600, 3522967),
    (69272860, 36169948434793600, 6720679),
    (184557136, 70781333153792, 11133409),
    (29461508, 36169948434793600, 1536738),
    (67193388, 36169948434793600, 3498215),
    (176177496, 36169948434793600, 7762454),
    (23087186, 36169948434793600, 15061270),
    (86033952, 36169948434793600, 15130850),
    (201425478, 36169948434793600, 11407767),
    (186649346, 36169948434793600, 12335218),
    (144770122, 36169948434793600, 16036118),
    (236984372, 70781333153792, 11600883),
    (4265300, 36169948434793600, 6785198),
    (130029616, 70781333153792, 7741902),
    (188776744, 36169948434793600, 7856660),
    (136334628, 36169948434793600, 7609532),
    (96525312, 70781333153792, 4608415),
    (239081032, 70781333153792, 12202449),
    (125896196, 36169948434793600, 8315426),
    (2212408, 36169948434793600, 3044678),
    (33576276, 36169948434793600, 6527150),
    (37833536, 36169948434793600, 3531066),
    (163580528, 70781333153792, 5296627),
    (8506418, 70781333153792, 1437450),
    (125946368, 70781333153792, 3264695)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem case8 : (treeIDs 1974401).card = 7 ∧
    (∀ w ∈ w8, valid 1974401 w) ∧ union (fun w => absent 28 4 w.1) w8 = ones (Nat.choose 28 4) := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
def w9 : List Witness := [(142754854, 36169948434793600, 7651735),
    (172032338, 36169948434793600, 7832342),
    (83937056, 36169948434793600, 6742330),
    (29593604, 36169948434793600, 15618946),
    (37756504, 70781333153792, 3809771),
    (100866312, 36169948434793600, 12161338),
    (67193388, 36169948434793600, 3498215),
    (151030316, 36169948434793600, 7659687),
    (142754136, 36169948434793600, 11297559),
    (125868036, 36169948434793600, 12300834),
    (79724874, 36169948434793600, 6484758),
    (201561136, 70781333153792, 9342641),
    (33670682, 70781333153792, 1752842),
    (33576276, 36169948434793600, 6527150),
    (16996450, 70781333153792, 11300618),
    (16844572, 36169948434793600, 391342),
    (188749058, 36169948434793600, 11485306),
    (71452694, 36169948434793600, 6734231),
    (230768688, 70781333153792, 5620153),
    (125961732, 36169948434793600, 15655458),
    (71488066, 70781333153792, 10567438),
    (243302506, 70781333153792, 5365885),
    (213914370, 36169948434793600, 11427962),
    (12812592, 36169948434793600, 1520596),
    (180537856, 70781333153792, 3490039),
    (4264780, 36169948434793600, 6584494),
    (159455306, 70781333153792, 9711219),
    (117637226, 70781333153792, 11329724),
    (21135658, 36169948434793600, 6443927),
    (218218768, 36169948434793600, 11518864),
    (37834774, 36169948434793600, 3064215),
    (134290546, 70781333153792, 5279645),
    (104874344, 36169948434793600, 7533078),
    (100767856, 70781333153792, 7737226),
    (239190082, 70781333153792, 6971769)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem case9 : (treeIDs 3940481).card = 7 ∧
    (∀ w ∈ w9, valid 3940481 w) ∧ union (fun w => absent 28 4 w.1) w9 = ones (Nat.choose 28 4) := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
def w10 : List Witness := [(67684422, 36169948434793600, 6719958),
    (58786074, 36169948434793600, 1438486),
    (176182788, 36169948434793600, 7762482),
    (2692688, 36169948434793600, 10946236),
    (203459848, 36169948434793600, 11507762),
    (16812844, 36169948434793600, 850094),
    (203489844, 36169948434793600, 12425238),
    (42520610, 36169948434793600, 3649940),
    (218186024, 36169948434793600, 16016084),
    (125832304, 70781333153792, 7737842),
    (170412112, 36169948434793600, 12523140),
    (143196746, 36169948434793600, 7664902),
    (102793826, 36169948434793600, 15634710),
    (67131748, 36169948434793600, 15472814),
    (2212920, 36169948434793600, 3130694),
    (86512396, 70781333153792, 8600529),
    (218631682, 36169948434793600, 11518066),
    (77595926, 36169948434793600, 6728743),
    (151077958, 36169948434793600, 11321751),
    (25696354, 36169948434793600, 12104743),
    (125946368, 70781333153792, 3264695),
    (167810162, 70781333153792, 6983564),
    (176193880, 36169948434793600, 7848470),
    (83940936, 70781333153792, 8511062),
    (34179380, 70781333153792, 1472394),
    (153160464, 36169948434793600, 12367922),
    (161486892, 70781333153792, 11543539),
    (103286116, 70781333153792, 4622835),
    (2627404, 70781333153792, 4397547),
    (44106778, 36169948434793600, 3650822),
    (192943712, 70781333153792, 9740766),
    (134332728, 36169948434793600, 1950550),
    (44091416, 36169948434793600, 4121796),
    (25204836, 36169948434793600, 12103847),
    (134290026, 70781333153792, 5250973),
    (262717440, 70781333153792, 9092167)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem case10 : (treeIDs 5644417).card = 7 ∧
    (∀ w ∈ w10, valid 5644417 w) ∧ union (fun w => absent 28 4 w.1) w10 = ones (Nat.choose 28 4) := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
def w11 : List Witness := [(92406042, 36169948434793600, 10613526),
    (16895492, 36169948434793600, 947058),
    (101206116, 36169948434793600, 8296582),
    (142644040, 36169948434793600, 11329724),
    (168362578, 36169948434793600, 7835926),
    (41996326, 36169948434793600, 3522967),
    (100866312, 36169948434793600, 12161338),
    (16848212, 36169948434793600, 15042734),
    (151650858, 36169948434793600, 11334918),
    (201493616, 70781333153792, 9342858),
    (42075676, 36169948434793600, 3072167),
    (643128, 36169948434793600, 3129686),
    (209862946, 36169948434793600, 16003988),
    (126359554, 36169948434793600, 12300386),
    (33735000, 36169948434793600, 6538070),
    (218202416, 36169948434793600, 16188116),
    (727648, 36169948434793600, 12092668),
    (560438, 70781333153792, 423325),
    (218123780, 36169948434793600, 11432498),
    (25363470, 36169948434793600, 7393687),
    (58967552, 70781333153792, 13226255),
    (201884230, 36169948434793600, 14849814),
    (167794000, 36169948434793600, 11473084),
    (25237610, 70781333153792, 7614348),
    (218186024, 36169948434793600, 16016084),
    (760840, 36169948434793600, 7573874),
    (84070936, 70781333153792, 8511153),
    (42027546, 70781333153792, 1363635),
    (92324162, 36169948434793600, 10613652),
    (8574468, 36169948434793600, 6452082),
    (67703116, 36169948434793600, 10849447),
    (126026244, 36169948434793600, 12186370),
    (125868036, 36169948434793600, 12300834),
    (42471204, 70781333153792, 1402849),
    (84001048, 36169948434793600, 6480852)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem case11 : (treeIDs 7610497).card = 7 ∧
    (∀ w ∈ w11, valid 7610497 w) ∧ union (fun w => absent 28 4 w.1) w11 = ones (Nat.choose 28 4) := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
def w12 : List Witness := [(3689520, 36169948434793600, 1515164),
    (201425478, 36169948434793600, 11407767),
    (167936344, 36169948434793600, 11469591),
    (19072014, 36169948434793600, 10533334),
    (67193640, 36169948434793600, 3498236),
    (153127204, 36169948434793600, 16026780),
    (87033602, 36169948434793600, 10604146),
    (203031088, 36169948434793600, 16193044),
    (50890790, 36169948434793600, 4105990),
    (170412352, 36169948434793600, 16096416),
    (3834448, 36169948434793600, 10690260),
    (1262696, 36169948434793600, 8175958),
    (83937308, 36169948434793600, 6742295),
    (51447060, 36169948434793600, 4107292),
    (101384800, 36169948434793600, 12292308),
    (100860186, 36169948434793600, 7504791),
    (170000934, 36169948434793600, 12326678),
    (202916932, 36169948434793600, 11508868),
    (134319218, 70781333153792, 13995660),
    (254394368, 70781333153792, 11148487),
    (151601730, 36169948434793600, 11335044),
    (170428680, 36169948434793600, 7838754),
    (100712802, 36169948434793600, 7504854),
    (69355542, 36169948434793600, 10848726),
    (659000, 36169948434793600, 3129518),
    (103842400, 36169948434793600, 12293652),
    (2147896, 36169948434793600, 2286823),
    (103941384, 36169948434793600, 15637538),
    (169935442, 36169948434793600, 16093462),
    (20136006, 70781333153792, 8677242),
    (84984898, 36169948434793600, 10990980),
    (84115576, 70781333153792, 8741117),
    (218154500, 36169948434793600, 14869218),
    (101713268, 70781333153792, 13273036),
    (2623324, 70781333153792, 12655069)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem case12 : (treeIDs 12857473).card = 7 ∧
    (∀ w ∈ w12, valid 12857473 w) ∧ union (fun w => absent 28 4 w.1) w12 = ones (Nat.choose 28 4) := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
def w13 : List Witness := [(2198584, 36169948434793600, 3605735),
    (202932804, 36169948434793600, 11508756),
    (100686176, 36169948434793600, 12161212),
    (185603330, 36169948434793600, 16091250),
    (153111312, 36169948434793600, 11335730),
    (595544, 36169948434793600, 6799534),
    (103809558, 36169948434793600, 7511063),
    (34132006, 36169948434793600, 3049942),
    (151603266, 36169948434793600, 12367236),
    (218219524, 36169948434793600, 11518850),
    (117473634, 36169948434793600, 15631126),
    (3693600, 36169948434793600, 8264368),
    (19923820, 70781333153792, 5782476),
    (103875848, 36169948434793600, 8297506),
    (202936584, 36169948434793600, 11508770),
    (18448688, 36169948434793600, 3616452),
    (67684422, 36169948434793600, 6719958),
    (136321644, 70781333153792, 8920541),
    (169935442, 36169948434793600, 16093462),
    (134235932, 36169948434793600, 2750510),
    (254279736, 70781333153792, 11148347),
    (83939914, 70781333153792, 10538738),
    (86050068, 36169948434793600, 15109276),
    (34689046, 36169948434793600, 3508694),
    (18451458, 36169948434793600, 3614688),
    (252189440, 70781333153792, 9036335),
    (201362546, 70781333153792, 5148556),
    (34606892, 70781333153792, 1250795),
    (153126956, 36169948434793600, 12368006),
    (3152716, 70781333153792, 5773803),
    (252182636, 70781333153792, 9036349),
    (168838228, 36169948434793600, 7837830),
    (101718132, 70781333153792, 7671244)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem case13 : (treeIDs 12984449).card = 7 ∧
    (∀ w ∈ w13, valid 12984449 w) ∧ union (fun w => absent 28 4 w.1) w13 = ones (Nat.choose 28 4) := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
def w14 : List Witness := [(594764, 36169948434793600, 6573742),
    (18353202, 36169948434793600, 3614247),
    (168989704, 36169948434793600, 12521698),
    (100876640, 36169948434793600, 12157908),
    (218188292, 36169948434793600, 16016098),
    (167936550, 36169948434793600, 7737751),
    (218153240, 36169948434793600, 14869204),
    (1181468, 36169948434793600, 2215598),
    (1166912, 36169948434793600, 4047218),
    (101208164, 36169948434793600, 15636614),
    (643128, 36169948434793600, 3129686),
    (117637394, 36169948434793600, 15631252),
    (202904322, 36169948434793600, 11406458),
    (17013764, 36169948434793600, 15598450),
    (152126530, 36169948434793600, 12366228),
    (151002736, 70781333153792, 8970731),
    (169347412, 70781333153792, 3475955),
    (151652394, 36169948434793600, 12367110),
    (706648, 36169948434793600, 6799702),
    (101745250, 36169948434793600, 8294678),
    (1268240, 36169948434793600, 8175986),
    (201428232, 36169948434793600, 7803194),
    (16812844, 36169948434793600, 850094),
    (83937350, 36169948434793600, 10862999),
    (1802800, 36169948434793600, 1513428),
    (236519446, 70781333153792, 14025851),
    (693334, 70781333153792, 6487180),
    (33688364, 36169948434793600, 3946670),
    (101719316, 70781333153792, 13273057),
    (135288132, 36169948434793600, 11279548),
    (84067850, 70781333153792, 4316942),
    (134235932, 36169948434793600, 2750510),
    (168984630, 70781333153792, 3476732),
    (67245658, 70781333153792, 8462237)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem case14 : (treeIDs 14950529).card = 7 ∧
    (∀ w ∈ w14, valid 14950529 w) ∧ union (fun w => absent 28 4 w.1) w14 = ones (Nat.choose 28 4) := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
def w15 : List Witness := [(642624, 36169948434793600, 3129714),
    (103809558, 36169948434793600, 7511063),
    (167941384, 36169948434793600, 11473210),
    (3168368, 36169948434793600, 12064423),
    (67703620, 36169948434793600, 10849468),
    (201346100, 36169948434793600, 7803047),
    (202998024, 36169948434793600, 7806722),
    (34212140, 36169948434793600, 3509415),
    (171643904, 70781333153792, 11634063),
    (135365190, 36169948434793600, 7608790),
    (33767784, 36169948434793600, 8143702),
    (2166328, 36169948434793600, 4047918),
    (34132006, 36169948434793600, 3049942),
    (3834448, 36169948434793600, 10690260),
    (203443460, 36169948434793600, 11411120),
    (202506802, 36169948434793600, 12423446),
    (3349512, 36169948434793600, 12064570),
    (170033698, 36169948434793600, 16093588),
    (693334, 70781333153792, 6487180),
    (237043798, 70781333153792, 9243773),
    (170412304, 36169948434793600, 7838880),
    (1103384, 36169948434793600, 451836),
    (1201736, 36169948434793600, 10773756),
    (2279512, 36169948434793600, 15057238),
    (169350256, 70781333153792, 7507402),
    (103847944, 36169948434793600, 12293666),
    (67328516, 36169948434793600, 15483762),
    (134235932, 36169948434793600, 2750510),
    (3359840, 36169948434793600, 12093396),
    (136350500, 36169948434793600, 7638204),
    (2147896, 36169948434793600, 2286823),
    (67345426, 70781333153792, 4591454),
    (103826528, 36169948434793600, 12293764),
    (102240596, 70781333153792, 7998410),
    (136334628, 36169948434793600, 7609532)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem case15 : (treeIDs 29630593).card = 7 ∧
    (∀ w ∈ w15, valid 29630593 w) ∧ union (fun w => absent 28 4 w.1) w15 = ones (Nat.choose 28 4) := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
def w16 : List Witness := [(86050068, 36169948434793600, 15109276),
    (25696354, 36169948434793600, 12104743),
    (72356426, 36169948434793600, 10871847),
    (14697522, 36169948434793600, 3134726),
    (151079696, 36169948434793600, 7659834),
    (143672396, 36169948434793600, 7665686),
    (23662604, 36169948434793600, 15064196),
    (203442468, 36169948434793600, 15998108),
    (14159400, 70781333153792, 1426390),
    (213914370, 36169948434793600, 11427962),
    (135856710, 36169948434793600, 7610134),
    (22041680, 36169948434793600, 10974236),
    (612904, 36169948434793600, 1369340),
    (28377194, 70781333153792, 7611324),
    (218169656, 36169948434793600, 12435990),
    (203492616, 36169948434793600, 12425266),
    (23595022, 36169948434793600, 6708247),
    (68686196, 70781333153792, 7932876),
    (83904090, 70781333153792, 4317068),
    (29432836, 36169948434793600, 8278578),
    (146282240, 70781333153792, 5183535),
    (6816604, 70781333153792, 12663756),
    (18353202, 36169948434793600, 3614247),
    (67656004, 36169948434793600, 10591420),
    (136322164, 70781333153792, 8949213),
    (213912120, 70781333153792, 3523058),
    (202919984, 36169948434793600, 16193156),
    (23087186, 36169948434793600, 15061270),
    (76612364, 36169948434793600, 4021276),
    (94373634, 36169948434793600, 10614898),
    (28318722, 36169948434793600, 12073082),
    (155271490, 36169948434793600, 11301780),
    (203441204, 36169948434793600, 11507846),
    (143200330, 36169948434793600, 16037126),
    (14225420, 36169948434793600, 4054036),
    (72880898, 36169948434793600, 6475378),
    (8411754, 70781333153792, 2641821)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem case16 : (treeIDs 33988737).card = 7 ∧
    (∀ w ∈ w16, valid 33988737 w) ∧ union (fun w => absent 28 4 w.1) w16 = ones (Nat.choose 28 4) := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
def w17 : List Witness := [(26231906, 36169948434793600, 8179990),
    (67703620, 36169948434793600, 10849468),
    (1805320, 36169948434793600, 1513442),
    (218153240, 36169948434793600, 14869204),
    (8523060, 36169948434793600, 4032686),
    (151652904, 36169948434793600, 16049180),
    (142791172, 36169948434793600, 11297762),
    (76612110, 36169948434793600, 3503878),
    (1671792, 36169948434793600, 1513239),
    (211292418, 36169948434793600, 12422242),
    (16816484, 36169948434793600, 15501486),
    (67294738, 70781333153792, 4333406),
    (152110150, 36169948434793600, 16025366),
    (643128, 36169948434793600, 3129686),
    (1185368, 36169948434793600, 15057966),
    (151080452, 36169948434793600, 7627578),
    (92406042, 36169948434793600, 10613526),
    (209895498, 70781333153792, 10957114),
    (201529394, 70781333153792, 11570867),
    (67128628, 36169948434793600, 1022126),
    (151079696, 36169948434793600, 7659834),
    (84445254, 36169948434793600, 15107862),
    (202918976, 36169948434793600, 16193184),
    (16844572, 36169948434793600, 391342),
    (25892866, 36169948434793600, 12105184),
    (135288132, 36169948434793600, 11279548),
    (84985346, 36169948434793600, 6743520),
    (226607200, 70781333153792, 11575550),
    (8540778, 70781333153792, 7888524),
    (226590818, 70781333153792, 11591930),
    (202919984, 36169948434793600, 16193156),
    (25362800, 36169948434793600, 12071703),
    (143692552, 36169948434793600, 7665840),
    (134235932, 36169948434793600, 2750510),
    (218219524, 36169948434793600, 11518850)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem case17 : (treeIDs 40116353).card = 7 ∧
    (∀ w ∈ w17, valid 40116353 w) ∧ union (fun w => absent 28 4 w.1) w17 = ones (Nat.choose 28 4) := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
def w18 : List Witness := [(3692640, 36169948434793600, 12066460),
    (8521500, 36169948434793600, 2226350),
    (202998274, 36169948434793600, 7805392),
    (201441584, 36169948434793600, 7799764),
    (144835622, 36169948434793600, 12355350),
    (2279512, 36169948434793600, 15057238),
    (10031118, 36169948434793600, 3424022),
    (67128108, 36169948434793600, 2979886),
    (2168408, 36169948434793600, 15057070),
    (143692100, 36169948434793600, 12356764),
    (710176, 36169948434793600, 6799730),
    (1707568, 36169948434793600, 3606204),
    (77595926, 36169948434793600, 6728743),
    (1285128, 36169948434793600, 8262002),
    (143196746, 36169948434793600, 7664902),
    (209846578, 36169948434793600, 12419862),
    (202918976, 36169948434793600, 16193184),
    (136349996, 36169948434793600, 7638183),
    (3375712, 36169948434793600, 12064724),
    (76058694, 36169948434793600, 15116038),
    (3349008, 36169948434793600, 12093242),
    (134336004, 36169948434793600, 1950578),
    (203441204, 36169948434793600, 11507846),
    (741480, 36169948434793600, 15516998),
    (202904322, 36169948434793600, 11406458),
    (8411754, 70781333153792, 2641821),
    (201430098, 70781333153792, 10882802),
    (2215432, 36169948434793600, 3044720),
    (136513892, 70781333153792, 9729930),
    (69386270, 70781333153792, 6382397),
    (1805320, 36169948434793600, 1513442),
    (136534784, 70781333153792, 8920303),
    (1278576, 36169948434793600, 8261974)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem case18 : (treeIDs 54796417).card = 7 ∧
    (∀ w ∈ w18, valid 54796417 w) ∧ union (fun w => absent 28 4 w.1) w18 = ones (Nat.choose 28 4) := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
def w19 : List Witness := [(144770122, 36169948434793600, 16036118),
    (16812844, 36169948434793600, 850094),
    (1070420, 36169948434793600, 6430382),
    (28508688, 36169948434793600, 12121858),
    (143278626, 36169948434793600, 7665028),
    (760840, 36169948434793600, 7573874),
    (18353202, 36169948434793600, 3614247),
    (2789702, 70781333153792, 8452850),
    (143692552, 36169948434793600, 7665840),
    (2213944, 36169948434793600, 4048198),
    (151603776, 36169948434793600, 16049376),
    (152175658, 36169948434793600, 12366102),
    (25696354, 36169948434793600, 12104743),
    (142791172, 36169948434793600, 11297762),
    (18940700, 36169948434793600, 6577319),
    (136334628, 36169948434793600, 7609532),
    (28443660, 36169948434793600, 15522836),
    (1671792, 36169948434793600, 1513239),
    (3168368, 36169948434793600, 12064423),
    (25395552, 36169948434793600, 12071892),
    (9570060, 36169948434793600, 2907324),
    (2803792, 36169948434793600, 10946516),
    (18449414, 36169948434793600, 3124100),
    (135469126, 70781333153792, 9728691),
    (10031118, 36169948434793600, 3424022),
    (575006, 70781333153792, 2014348),
    (11179012, 36169948434793600, 10956512),
    (16827994, 70781333153792, 12705420),
    (28334096, 36169948434793600, 12121634),
    (18880340, 70781333153792, 8447467),
    (594764, 36169948434793600, 6573742),
    (1673524, 70781333153792, 1439858),
    (151652394, 36169948434793600, 12367110),
    (159582730, 70781333153792, 5267185)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem case19 : (treeIDs 105128065).card = 7 ∧
    (∀ w ∈ w19, valid 105128065 w) ∧ union (fun w => absent 28 4 w.1) w19 = ones (Nat.choose 28 4) := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
def w20 : List Witness := [(103815682, 36169948434793600, 12159098),
    (71450984, 36169948434793600, 10609431),
    (42075676, 36169948434793600, 3072167),
    (28312674, 36169948434793600, 12105751),
    (125868036, 36169948434793600, 12300834),
    (18909964, 36169948434793600, 6347964),
    (1234448, 36169948434793600, 6800752),
    (58769698, 36169948434793600, 1438612),
    (73533462, 36169948434793600, 10979094),
    (54542674, 36169948434793600, 6542102),
    (1086284, 36169948434793600, 6344366),
    (69223732, 36169948434793600, 6462631),
    (29393264, 36169948434793600, 7590422),
    (39879210, 36169948434793600, 3077382),
    (3168368, 36169948434793600, 12064423),
    (22184970, 36169948434793600, 6804868),
    (79699528, 70781333153792, 7950817),
    (71457284, 36169948434793600, 10609466),
    (8557652, 36169948434793600, 10952935),
    (43042368, 36169948434793600, 4120802),
    (117446776, 70781333153792, 11362764),
    (85066266, 36169948434793600, 10876166),
    (103826752, 36169948434793600, 15637664),
    (61873408, 70781333153792, 7803943),
    (42123544, 36169948434793600, 975828),
    (8408634, 70781333153792, 577437),
    (2234726, 70781333153792, 8680861),
    (22184528, 36169948434793600, 10974404),
    (125961732, 36169948434793600, 15655458),
    (13652018, 36169948434793600, 4051222),
    (72388682, 36169948434793600, 15119622),
    (4212510, 70781333153792, 1917853),
    (130187360, 70781333153792, 11411897),
    (113426466, 70781333153792, 13508985),
    (25172812, 70781333153792, 5784555),
    (22041680, 36169948434793600, 10974236)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem case20 : (treeIDs 135078017).card = 7 ∧
    (∀ w ∈ w20, valid 135078017 w) ∧ union (fun w => absent 28 4 w.1) w20 = ones (Nat.choose 28 4) := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
def w21 : List Witness := [(100685924, 36169948434793600, 12161191),
    (25888778, 36169948434793600, 8181124),
    (2213400, 36169948434793600, 2287068),
    (77726996, 36169948434793600, 15117340),
    (36209190, 36169948434793600, 958230),
    (92324162, 36169948434793600, 10613652),
    (16848212, 36169948434793600, 15042734),
    (727648, 36169948434793600, 12092668),
    (101325064, 36169948434793600, 15636530),
    (127927810, 36169948434793600, 15655010),
    (100860264, 36169948434793600, 12157719),
    (710176, 36169948434793600, 6799730),
    (41996316, 36169948434793600, 3072279),
    (18909964, 36169948434793600, 6347964),
    (2645072, 36169948434793600, 10688188),
    (16813364, 36169948434793600, 3123246),
    (100860438, 36169948434793600, 7508375),
    (8460906, 70781333153792, 3157917),
    (120062012, 70781333153792, 8000573),
    (44090402, 36169948434793600, 3650948),
    (11177990, 36169948434793600, 15051652),
    (41946924, 70781333153792, 1254379),
    (86001440, 36169948434793600, 10876978),
    (67703116, 36169948434793600, 10849447),
    (25317986, 70781333153792, 8674995),
    (126026244, 36169948434793600, 12186370),
    (117489722, 70781333153792, 3846332),
    (67684422, 36169948434793600, 6719958),
    (16946266, 70781333153792, 10612364),
    (25205088, 36169948434793600, 12103868),
    (2164508, 36169948434793600, 380590),
    (33767784, 36169948434793600, 8143702),
    (743968, 36169948434793600, 8177008),
    (36405270, 70781333153792, 3803002),
    (67328516, 36169948434793600, 15483762),
    (100768864, 70781333153792, 7737233),
    (41946932, 70781333153792, 1139691)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem case21 : (treeIDs 139731073).card = 7 ∧
    (∀ w ∈ w21, valid 139731073 w) ∧ union (fun w => absent 28 4 w.1) w21 = ones (Nat.choose 28 4) := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
def w22 : List Witness := [(86050568, 36169948434793600, 10877104),
    (25708642, 36169948434793600, 8180998),
    (1234448, 36169948434793600, 6800752),
    (11177990, 36169948434793600, 15051652),
    (67322216, 36169948434793600, 15483734),
    (16816484, 36169948434793600, 15501486),
    (3736176, 36169948434793600, 8264214),
    (26280974, 36169948434793600, 1373974),
    (9569052, 36169948434793600, 2907303),
    (86001692, 36169948434793600, 10876950),
    (95421186, 36169948434793600, 15490146),
    (3742728, 36169948434793600, 8264242),
    (67328516, 36169948434793600, 15483762),
    (67147354, 70781333153792, 4333469),
    (2214960, 36169948434793600, 3605980),
    (67653988, 36169948434793600, 10591399),
    (84543514, 36169948434793600, 10989846),
    (1690688, 36169948434793600, 3606498),
    (25368848, 36169948434793600, 12103994),
    (8557904, 36169948434793600, 10952956),
    (2786644, 70781333153792, 6486130),
    (1167416, 36169948434793600, 4047190),
    (1233480, 36169948434793600, 10773980),
    (2643056, 36169948434793600, 10688167),
    (8439354, 70781333153792, 1695372),
    (9470796, 36169948434793600, 842919),
    (25369128, 70781333153792, 7622230),
    (84985346, 36169948434793600, 6743520),
    (18353202, 36169948434793600, 3614247),
    (16848212, 36169948434793600, 15042734),
    (69213300, 70781333153792, 8719837),
    (28314408, 70781333153792, 3168214),
    (658220, 36169948434793600, 2903726)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem case22 : (treeIDs 172236929).card = 7 ∧
    (∀ w ∈ w22, valid 172236929 w) ∧ union (fun w => absent 28 4 w.1) w22 = ones (Nat.choose 28 4) := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem allTrees (tree : Nat) (h : tree∈shapes 8) :
    ∃ wits : List Witness, (treeIDs tree).card=7 ∧
      (∀ w ∈ wits, valid tree w) ∧ union (fun w => absent 28 4 w.1) wits = ones (Nat.choose 28 4) := by
  simp only [shapes,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨w0,case0⟩
  · exact ⟨w1,case1⟩
  · exact ⟨w2,case2⟩
  · exact ⟨w3,case3⟩
  · exact ⟨w4,case4⟩
  · exact ⟨w5,case5⟩
  · exact ⟨w6,case6⟩
  · exact ⟨w7,case7⟩
  · exact ⟨w8,case8⟩
  · exact ⟨w9,case9⟩
  · exact ⟨w10,case10⟩
  · exact ⟨w11,case11⟩
  · exact ⟨w12,case12⟩
  · exact ⟨w13,case13⟩
  · exact ⟨w14,case14⟩
  · exact ⟨w15,case15⟩
  · exact ⟨w16,case16⟩
  · exact ⟨w17,case17⟩
  · exact ⟨w18,case18⟩
  · exact ⟨w19,case19⟩
  · exact ⟨w20,case20⟩
  · exact ⟨w21,case21⟩
  · exact ⟨w22,case22⟩
end Astra1182.Trees

/- The full eight-vertex covering statement. -/
namespace Astra1182.Trees
open SimpleGraph
theorem rowEight (G : SimpleGraph (Fin 8)) (conn : G.Connected) (size : G.edgeSet.ncard=11) :
    ∃ m ∈ [36169948434793600,70781333153792], ∃ e : Fin 8 ↪ Fin 8, ∀ i j, G.Adj i j →
      m.testBit ((min (e i) (e j)).val*8+(max (e i) (e j)).val)=false := by
  classical
  obtain ⟨tree, ht, π, good⟩ := spanning G conn shapes rules (by decide) supports closed
  let iso := Iso.comap π G
  have hs : (G.comap π).edgeSet.ncard=11 := by
    rw [edgeCount, iso.card_edgeFinset_eq, ←edgeCount G, size]
  have packed : fits (G.comap π) tree (Equiv.refl V) := good
  obtain ⟨wits, hsize, valid, cover⟩ := allTrees tree ht
  obtain ⟨m,hm,e,he⟩ := withFour _ hs tree packed hsize wits valid cover
  refine ⟨m,hm,π.symm.toEmbedding.trans e, ?_⟩
  intro i j hij
  apply he (π.symm i) (π.symm j)
  simpa only [SimpleGraph.comap_adj, π.apply_symm_apply] using hij
end Astra1182.Trees

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R1_H1_R1.H1 := Astra1182.Trees.rowEight
