import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R1_H1_R1


/-! The nine-vertex covering. Classify graphs avoiding the seven-vertex core of the forbidden mask.
Delete a minimum-degree vertex, classify the induced graph, and certify all relevant extensions.
The three final classes have a disconnected complement. -/

/- Finite records for the nine-vertex forbidden-graph classification. -/
namespace Astra1182.Nine
def threshold : Nat → Nat
  | 2 => 1 | 3 => 2 | 4 => 4 | 5 => 6 | 6 => 9 | 7 => 12 | 8 => 16 | 9 => 20 | _ => 0

def pair (t i j : Nat) := let a:=min i j; let b:=max i j
  decide (i≠j) && t.testBit (a*(17-a)/2 + b-a-1)
def augment (n t h i j : Nat) := if i=j then false else
  if max i j=n then h.testBit (min i j) else pair t i j

def core (i j : Fin 7) := (2251801971660822 : Nat).testBit ((min i j).val*9+(max i j).val)
def label (n code i : Nat) : Fin (n+1) := Fin.ofNat (n+1) ((code >>> (4*i)) %16)
def weight (n h : Nat) := (Finset.univ.filter (fun i : Fin n => h.testBit i.val)).card

theorem pair_symm (t i j) : pair t i j = pair t j i := by simp [pair,min_comm i j,max_comm i j,(eq_comm : i=j ↔ j=i)]
theorem aug_symm (n t h i j) : augment n t h i j = augment n t h j i := by
  simp only [augment, min_comm i j, max_comm i j,pair_symm t i j,(eq_comm : i=j ↔ j=i)]

abbrev Shape := Nat × Nat
abbrev CopyRule := Nat × Nat
abbrev IsoRule := Nat × Nat × Nat

def goodCopy (n t : Nat) (w : CopyRule) : Prop :=
  Function.Injective (fun i : Fin 7 => label n w.2 i.val) ∧
    ∀ i j : Fin 7, core i j=true →
      augment n t w.1 (label n w.2 i.val).val (label n w.2 j.val).val = true
instance (n t w) : Decidable (goodCopy n t w) := by unfold goodCopy; infer_instance

def goodIso (n : Nat) (s : Shape) (children : List Shape) (w : IsoRule) : Prop :=
  (w.2.1,s.2 + weight n w.1) ∈ children ∧
  Function.Injective (fun i : Fin (n+1) => label n w.2.2 i.val) ∧
    ∀ i j : Fin (n+1), pair w.2.1 i.val j.val =
      augment n s.1 w.1 (label n w.2.2 i.val).val (label n w.2.2 j.val).val
instance (n s c w) : Decidable (goodIso n s c w) := by unfold goodIso; infer_instance

def covers (n : Nat) (s : Shape) (ws : List CopyRule) (zs : List IsoRule) : Prop :=
  ∀ h : Fin (2^n), threshold (n+1) ≤ s.2 + weight n h.val → s.2 + weight n h.val ≤ 20 →
    (∃ w ∈ ws, (w.1 &&& h.val) = w.1) ∨ ∃ z ∈ zs, z.1=h.val
instance (n s ws zs) : Decidable (covers n s ws zs) := by unfold covers; infer_instance

def row (n : Nat) (s : Shape) (next : List Shape) : Prop :=
  ∃ ws : List CopyRule, ∃ zs : List IsoRule, (∀w∈ws, goodCopy n s.1 w) ∧
    (∀z∈zs, goodIso n s next z) ∧ covers n s ws zs

theorem augment_mono {n t r h i j} (inc : r &&& h=r) (hit : augment n t r i j=true) :
    augment n t h i j=true := by
  by_cases hd : i=j
  · simp [augment,hd] at hit
  by_cases hl : max i j=n
  · have old : r.testBit (min i j)=true := by simpa [augment,hd,hl] using hit
    have eq := congrArg (fun x : Nat => x.testBit (min i j)) inc
    simpa [Nat.testBit_and,old,augment,hd,hl] using eq
  · simpa [augment,hd,hl] using hit

theorem dropBound : ∀ n : Fin 9, ∀ m d : Fin 21,
    threshold (n.val+1) ≤ m.val → (n.val+1)*d.val ≤ 2*m.val → threshold n.val ≤ m.val-d.val := by
  decide +kernel

theorem encode (f : Nat → Bool) (n : Nat) :
    ∃ h < 2^n, ∀ i<n, h.testBit i = f i := by
  induction n with
  | zero => exact ⟨0,by decide,by simp⟩
  | succ n ih =>
    obtain ⟨x,hx,bits⟩ := ih
    have hi : x.testBit n=false := Nat.testBit_lt_two_pow hx
    cases hf : f n with
    | false =>
      refine ⟨x,by rw [Nat.pow_succ]; omega,?_⟩
      intro i h
      by_cases he : i=n
      · simpa [he,hf] using hi
      · exact bits _ (by omega)
    | true =>
      refine ⟨2^n+x,by rw [Nat.pow_succ]; omega,?_⟩
      intro i h
      by_cases he : i=n
      · subst i; simp [Nat.testBit_two_pow_add_eq,hi,hf]
      · rw [Nat.testBit_two_pow_add_gt (by omega)]
        exact bits i (by omega)
end Astra1182.Nine

/- Soundness of a one-vertex extension in the forbidden-graph classification. -/
namespace Astra1182.Nine
open SimpleGraph

def HasCore {X : Type} (G : SimpleGraph X) : Prop :=
  ∃ e : Fin 7 ↪ X, ∀ i j, core i j=true → G.Adj (e i) (e j)
def Represents {X : Type} (G : SimpleGraph X) (n mask : Nat) : Prop :=
  ∃ e : Fin n ≃ X, ∀ i j, G.Adj (e i) (e j) ↔ pair mask i.val j.val=true
def Classified {X : Type} [Fintype X] [DecidableEq X] (G : SimpleGraph X) [DecidableRel G.Adj]
    (n : Nat) (shapes : List Shape) :=
  HasCore G ∨ ∃ s ∈ shapes, G.edgeFinset.card=s.2 ∧ Represents G n s.1

theorem aug_old {n t h i j} (hi : i<n) (hj : j<n) : augment n t h i j = pair t i j := by
  by_cases he : i=j
  · simp [augment,pair,he]
  · simp [augment,he,(max_lt hi hj).ne]
theorem aug_last {n t h i} (hi : i<n) : augment n t h n i = h.testBit i := by
  simp [augment,Nat.ne_of_gt hi,max_eq_left hi.le,min_eq_right hi.le]

theorem extendStage {X : Type} [Fintype X] [DecidableEq X] (G : SimpleGraph X) [DecidableRel G.Adj]
    (v : X) {n : Nat} (cardX : Fintype.card X=n+1) (s : Shape) (next : List Shape)
    (bound : threshold (n+1) ≤ G.edgeFinset.card) (upper : G.edgeFinset.card ≤ 20)
    (previous : (G.induce {v}ᶜ).edgeFinset.card=s.2) (rep : Represents (G.induce {v}ᶜ) n s.1)
    (records : row n s next) : Classified G (n+1) next := by
  classical
  obtain ⟨e,old⟩ := rep
  let lab : Fin (n+1) → X := Fin.lastCases v (fun i => (e i).val)
  have labLast : lab (Fin.last n)=v := by simp [lab]
  have labCast (i : Fin n) : lab i.castSucc=(e i).val := by simp [lab]
  have inj : Function.Injective lab := by
    intro i j
    refine Fin.lastCases ?_ (fun a => ?_) i <;> refine Fin.lastCases ?_ (fun b => ?_) j
    · simp
    · intro hv; rw [labLast,labCast] at hv; exact ((e b).property (Set.mem_singleton_iff.mpr hv.symm)).elim
    · intro hv; rw [labCast,labLast] at hv; exact ((e a).property (Set.mem_singleton_iff.mpr hv)).elim
    · intro he; rw [labCast,labCast] at he; exact congrArg Fin.castSucc (e.injective (Subtype.ext he))
  let E := Equiv.ofBijective lab
    ((Fintype.bijective_iff_injective_and_card lab).mpr ⟨inj,by simp [cardX]⟩)
  have eLast : E (Fin.last n)=v := labLast
  have eCast (i : Fin n) : E i.castSucc=(e i).val := labCast i
  let f (k : Nat) := if hk : k<n then decide (G.Adj (e ⟨k,hk⟩).val v) else false
  obtain ⟨hood, hlow, masked⟩ := encode f n
  have bits (i : Fin n) : hood.testBit i.val=decide (G.Adj (e i).val v) := by
    simpa [f,i.isLt] using masked i.val i.isLt
  have extAdj (i j : Fin (n+1)) :
      G.Adj (E i) (E j) ↔ augment n s.1 hood i.val j.val=true := by
    refine Fin.lastCases ?_ (fun a => ?_) i <;> refine Fin.lastCases ?_ (fun b => ?_) j
    all_goals simp only [eLast,eCast,Fin.val_last,Fin.val_castSucc]
    · change G.Adj v v ↔ augment n s.1 hood n n=true
      simp [augment]
    · change G.Adj v (e b).val ↔ augment n s.1 hood n b.val=true
      rw [aug_last b.isLt,bits,decide_eq_true_eq,G.adj_comm]
    · change G.Adj (e a).val v ↔ augment n s.1 hood a.val n=true
      rw [aug_symm,aug_last a.isLt,bits,decide_eq_true_eq]
    · change G.Adj (e a).val (e b).val ↔ augment n s.1 hood a.val b.val=true
      rw [aug_old a.isLt b.isLt]
      exact old a b
  let guest : Fin n ↪ X := e.toEmbedding.trans (Function.Embedding.subtype _)
  let set := Finset.univ.filter (fun i : Fin n => hood.testBit i.val)
  have mapped : set.map guest = G.neighborFinset v := by
    ext x
    constructor
    · intro hit
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hit
      apply (G.mem_neighborFinset v _).mpr
      exact (of_decide_eq_true ((bits i).symm.trans (Finset.mem_filter.mp hi).2)).symm
    · intro hit
      have hx := (G.mem_neighborFinset v _).mp hit
      let y : ↥({v}ᶜ : Set X) := ⟨x,hx.ne.symm⟩
      refine Finset.mem_map.mpr ⟨e.symm y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩
      · rw [bits,decide_eq_true_eq,e.apply_symm_apply]; exact hx.symm
      · change (e (e.symm y)).val=x; rw [e.apply_symm_apply]
  have deg : G.degree v = weight n hood := by
    rw [←G.card_neighborFinset_eq_degree, ←mapped, Finset.card_map]
    rfl
  have count : G.edgeFinset.card=s.2+weight n hood := by
    rw [G.card_edgeFinset_induce_compl_singleton,G.card_edgeFinset_deleteIncidenceSet] at previous
    have hd := G.degree_le_card_edgeFinset v
    omega
  obtain ⟨ws,zs,hws,hzs,hcover⟩ := records
  rcases hcover ⟨hood,hlow⟩ (count ▸ bound) (count ▸ upper) with ⟨w,hw,inc⟩ | ⟨z,hz,he⟩
  · left
    obtain ⟨inject,good⟩ := hws w hw
    refine ⟨(⟨fun i : Fin 7 => label n w.2 i.val,inject⟩ : Fin 7 ↪ Fin (n+1)).trans E.toEmbedding,?_⟩
    intro i j hij
    exact (extAdj _ _).2 (augment_mono inc (good i j hij))
  · right
    obtain ⟨member,inject,good⟩ := hzs z hz
    have eqhood : z.1=hood := he
    rw [eqhood] at member good
    let p := Equiv.ofBijective (fun i : Fin (n+1) => label n z.2.2 i.val) inject.bijective_of_finite
    refine ⟨(z.2.1,s.2+weight n hood),member,count,p.trans E,?_⟩
    intro i j
    change G.Adj (E (p i)) (E (p j)) ↔ pair z.2.1 i.val j.val=true
    rw [extAdj,good i j]
    rfl
end Astra1182.Nine

/- Delete a vertex of minimum degree, classify the induced graph, and reattach the vertex. -/
namespace Astra1182.Nine
open SimpleGraph

theorem classify (stages : Nat → List Shape) (base : (0,0)∈stages 1)
    (rows : ∀ n : Fin 9, 0<n.val → ∀ s∈stages n.val, row n.val s (stages (n.val+1))) :
    ∀ k < 9, ∀ (X : Type) [Fintype X] [DecidableEq X] (G : SimpleGraph X) [DecidableRel G.Adj],
      Fintype.card X=k+1 → threshold (k+1) ≤ G.edgeFinset.card → G.edgeFinset.card≤20 →
      Classified G (k+1) (stages (k+1)) := by
  classical
  intro k
  induction k with
  | zero =>
    intro _ X _ _ G _ hc _ _
    let e := (Fintype.equivFinOfCardEq hc).symm
    have size := G.card_edgeFinset_le_card_choose_two
    rw [hc] at size
    refine Or.inr ⟨(0,0),base,by exact Nat.eq_zero_of_le_zero size,e,?_⟩
    intro i j
    have he : i=j := Fin.ext (by omega)
    subst j
    simp [pair]
  | succ k ih =>
    intro hk X _ _ G _ hc lower upper
    haveI : Nonempty X := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v,smallest⟩ := G.exists_minimal_degree_vertex
    have degSum : (k+2)*G.degree v ≤ 2*G.edgeFinset.card := calc
      _ = ∑ _ : X, G.degree v := by simp [hc]
      _ ≤ ∑ i, G.degree i := Finset.sum_le_sum fun i _ => by rw [←smallest]; exact G.minDegree_le_degree i
      _ = _ := G.sum_degrees_eq_twice_card_edges
    let n : Fin 9 := ⟨k+1,by omega⟩
    let m : Fin 21 := ⟨G.edgeFinset.card,by omega⟩
    let d : Fin 21 := ⟨G.degree v, lt_of_le_of_lt (G.degree_le_card_edgeFinset v) m.isLt⟩
    have residual := dropBound n m d lower degSum
    have count := (G.card_edgeFinset_induce_compl_singleton v).trans (G.card_edgeFinset_deleteIncidenceSet v)
    have c : Fintype.card ↥({v}ᶜ : Set X) = k+1 := calc
      _ = Fintype.card X - Fintype.card ↥({v} : Set X) := Fintype.card_compl_set _
      _ = k+1 := by simp [hc]
    have ord : threshold (k+1) ≤ (G.induce {v}ᶜ).edgeFinset.card := by rw [count]; exact residual
    have up : (G.induce {v}ᶜ).edgeFinset.card ≤ 20 := by rw [count]; omega
    rcases ih (by omega) _ (G.induce {v}ᶜ) c ord up with ⟨e,he⟩ | ⟨s,hs,sz,rep⟩
    · exact Or.inl ⟨e.trans (Function.Embedding.subtype _),he⟩
    · exact extendStage G v hc s _ lower upper sz rep (rows n (by dsimp [n]; omega) s hs)
end Astra1182.Nine

/- Certificates for all one-vertex extensions needed by the density induction. -/
namespace Astra1182.Nine
def stages : Nat → List Shape
  | 1 => [(0,0)]
  | 2 => [(1,1)]
  | 3 => [(258,2), (259,3)]
  | 4 => [(33286,4), (774,4), (33542,5), (33543,6)]
  | 5 => [(2164236,6), (99852,6), (2197004,7), (2164234,6), (2195470,6), (99342,6), (2196494,7), (67086,6), (2164238,7), (2197006,8), (67342,7), (2164494,8), (2197262,9), (2197263,10)]
  | 6 => [(73600024,9), (73534492,9), (71502876,9), (6491164,9), (73600028,10), (71502364,9), (73599500,9), (6490652,9), (73599516,10), (71437852,9), (73532956,9), (73403932,9), (6426140,9), (73535004,10), (67309084,9), (4394524,9), (71503388,10), (73600540,11), (71405084,10), (232988,9), (4427292,10), (71536156,11), (73633308,12), (71502362,9), (71501338,9), (71372314,9), (67309082,9), (4394522,9), (71503386,10), (6491674,10), (73600538,11), (73629726,10), (6522910,10), (73631774,11), (67341342,10), (4426782,10), (71535646,11), (73632798,12), (4394518,9), (71503382,10), (4394510,9), (71372318,10), (4394526,10), (71503390,11), (73600542,12), (73633310,13), (71501598,11), (67309342,11), (4394782,11), (71503646,12), (6491934,12), (73600798,13), (73633566,14), (73633567,15)]
  | 7 => [(1288050744,12), (1288049720,12), (1283857464,12), (1220942904,12), (214309944,12), (1288051768,13), (1220877368,12), (1287982136,12), (214244408,12), (1287986232,13), (1216814136,12), (1283660856,12), (1275534392,12), (210181176,12), (1283923000,13), (1086790712,12), (147266616,12), (1221008440,13), (1288117304,14), (1214716984,13), (15146040,12), (149363768,13), (1223105592,14), (1290214456,15), (1287920692,12), (1220942900,12), (214309940,12), (1288051764,13), (1287984180,12), (1220877364,12), (1287982132,12), (1287724084,12), (214244404,12), (1290014780,12), (1290012732,12), (1289754684,12), (216275004,12), (1290016828,13), (1222776892,12), (1214650428,12), (1088821308,12), (149297212,12), (1223039036,13), (216406076,13), (1290147900,14), (1220942892,12), (1283855420,12), (1283726396,12), (1220811836,12), (1287658556,12), (214178876,12), (1287920700,13), (1216748604,12), (1283853372,12), (1283595324,12), (1149639740,12), (1220942876,12), (1220680764,12), (1214649404,12), (1222646844,12), (1289755708,13), (1218845724,12), (1218841660,12), (1210457148,12), (1287982140,13), (1216813612,12), (1221003820,12), (214112812,12), (145168924,12), (213917244,12), (1287659068,13), (1289756220,14), (138747452,12), (1220876842,12), (1086659130,12), (147135034,12), (1220876858,13), (1220744730,12), (147002938,12), (147131962,12), (1212227130,12), (1290240062,15)]
  | 8 => [(12239911024,16), (12235716720,16), (12109887600,16), (11170363504,16), (12244105328,17), (10969036912,16), (2647537776,16), (11237472368,17), (12311214192,18), (12306886776,16), (32455800,16), (12239909988,16), (12281905786,16), (2311796282,16), (2311925306,16)]
  | 9 => [(67572101344,20), (60055908576,20), (1071544560,20)]
  | _ => []
def cones0 : List CopyRule := []
def cases0 : List IsoRule := [(1, 1, 16)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert0 : row 1 (0,0) (stages 2) := by
  refine ⟨cones0,cases0,?_,?_,?_⟩ <;> decide +kernel
def cones1 : List CopyRule := []
def cases1 : List IsoRule := [(1, 258, 33), (2, 258, 288), (3, 259, 528)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert1 : row 2 (1,1) (stages 3) := by
  refine ⟨cones1,cases1,?_,?_,?_⟩ <;> decide +kernel
def cones2 : List CopyRule := []
def cases2 : List IsoRule := [(3, 774, 12816), (5, 33286, 8976), (6, 33286, 8961), (7, 33542, 12816)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert2 : row 3 (258,2) (stages 4) := by
  refine ⟨cones2,cases2,?_,?_,?_⟩ <;> decide +kernel
def cones3 : List CopyRule := []
def cases3 : List IsoRule := [(1, 33286, 561), (2, 33286, 4656), (3, 33542, 4146), (4, 33286, 8496), (5, 33542, 8241), (6, 33542, 8496), (7, 33543, 12816)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert3 : row 3 (259,3) (stages 4) := by
  refine ⟨cones3,cases3,?_,?_,?_⟩ <;> decide +kernel
def cones4 : List CopyRule := []
def cases4 : List IsoRule := [(3, 67086, 213520), (5, 99342, 213520), (6, 67086, 213010), (7, 67342, 135235), (9, 2164236, 196930), (10, 2164234, 213520), (11, 2164238, 213520), (12, 2164236, 205120), (13, 2196494, 213520), (14, 2164238, 213010), (15, 2197006, 274960)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert4 : row 4 (33286,4) (stages 5) := by
  refine ⟨cones4,cases4,?_,?_,?_⟩ <;> decide +kernel
def cones5 : List CopyRule := []
def cases5 : List IsoRule := [(3, 99852, 66610), (5, 67086, 144400), (6, 67086, 144385), (7, 67342, 274960), (9, 67086, 205840), (10, 67086, 205825), (11, 67342, 271120), (12, 99852, 205840), (13, 67342, 266290), (14, 67342, 262450), (15, 2164494, 274960)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert5 : row 4 (774,4) (stages 5) := by
  refine ⟨cones5,cases5,?_,?_,?_⟩ <;> decide +kernel
def cones6 : List CopyRule := []
def cases6 : List IsoRule := [(1, 99342, 4930), (2, 99342, 66370), (3, 67342, 213520), (4, 2164236, 144400), (5, 2164238, 144400), (6, 2164238, 144385), (7, 2164494, 148240), (8, 2164236, 205840), (9, 2164238, 205840), (10, 2164238, 205825), (11, 2164494, 213520), (12, 2197004, 205840), (13, 2197006, 205840), (14, 2197006, 205825), (15, 2197262, 274960)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert6 : row 4 (33542,5) (stages 5) := by
  refine ⟨cones6,cases6,?_,?_,?_⟩ <;> decide +kernel
def cones7 : List CopyRule := []
def cases7 : List IsoRule := [(0, 2195470, 205120), (1, 2196494, 12865), (2, 2196494, 78400), (3, 2197006, 66370), (4, 2196494, 143680), (5, 2197006, 131905), (6, 2197006, 136000), (7, 2197262, 135235), (8, 2196494, 205120), (9, 2197006, 197185), (10, 2197006, 201280), (11, 2197262, 200770), (12, 2197006, 205120), (13, 2197262, 204865), (14, 2197262, 205120), (15, 2197263, 274960)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert7 : row 4 (33543,6) (stages 5) := by
  refine ⟨cones7,cases7,?_,?_,?_⟩ <;> decide +kernel
def cones8 : List CopyRule := []
def cases8 : List IsoRule := [(7, 4394524, 4534800), (11, 6426140, 4534800), (13, 6490652, 4534800), (14, 6490652, 4534785), (15, 71405084, 3490320), (19, 71437852, 4534800), (21, 71502364, 4534800), (22, 71502364, 4534785), (23, 71503388, 4534800), (25, 73534492, 4411920), (26, 73534492, 4411905), (27, 73535004, 4534800), (28, 71502876, 4399365), (29, 73599516, 4534800), (30, 73599516, 4534785), (31, 73600540, 5517840)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert8 : row 5 (2164236,6) (stages 6) := by
  refine ⟨cones8,cases8,?_,?_,?_⟩ <;> decide +kernel
def cones9 : List CopyRule := []
def cases9 : List IsoRule := [(7, 232988, 5517840), (11, 4394524, 3428880), (13, 4394524, 3428640), (14, 4394524, 3428385), (15, 4427292, 5517840), (19, 4394524, 4411920), (21, 4394524, 4411680), (22, 4394524, 4411425), (23, 4427292, 5456400), (25, 6491164, 4411920), (26, 6491164, 4411905), (27, 71405084, 5517840), (28, 6491164, 4411650), (29, 71405084, 5517600), (30, 71405084, 5517345), (31, 71536156, 5517840)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert9 : row 5 (99852,6) (stages 6) := by
  refine ⟨cones9,cases9,?_,?_,?_⟩ <;> decide +kernel
def cones10 : List CopyRule := []
def cases10 : List IsoRule := [(3, 67309084, 4411920), (5, 67309084, 4411680), (6, 67309084, 4411425), (7, 4427292, 4534800), (9, 71502876, 3428880), (10, 71502876, 3428865), (11, 71503388, 3428880), (12, 71502876, 3428610), (13, 71503388, 3428640), (14, 71503388, 3428385), (15, 71536156, 3490320), (17, 71502876, 4411920), (18, 71502876, 4411905), (19, 71503388, 4411920), (20, 71502876, 4411650), (21, 71503388, 4411680), (22, 71503388, 4411425), (23, 71536156, 4534800), (24, 73600024, 4411920), (25, 73600028, 4411920), (26, 73600028, 4411905), (27, 73600540, 4411920), (28, 73600028, 4411650), (29, 73600540, 4411680), (30, 73600540, 4411425), (31, 73633308, 5517840)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert10 : row 5 (2197004,7) (stages 6) := by
  refine ⟨cones10,cases10,?_,?_,?_⟩ <;> decide +kernel
def cones11 : List CopyRule := []
def cases11 : List IsoRule := [(7, 4394522, 4534800), (11, 4394522, 4530945), (13, 4394522, 4526640), (14, 4394522, 4522785), (15, 6491674, 5517840), (19, 71502364, 4260645), (21, 71502362, 4534800), (22, 71502364, 4329525), (23, 71503386, 4534800), (25, 71502364, 4391205), (26, 71502362, 4530945), (27, 71503386, 4530945), (28, 71502364, 4399365), (29, 71503386, 4526640), (30, 71503386, 4522785), (31, 73600538, 5517840)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert11 : row 5 (2164234,6) (stages 6) := by
  refine ⟨cones11,cases11,?_,?_,?_⟩ <;> decide +kernel
def cones12 : List CopyRule := []
def cases12 : List IsoRule := [(7, 67309082, 2102355), (11, 67309082, 3150930), (13, 73403932, 3277140), (14, 67309082, 3282000), (15, 6522910, 5517840), (19, 67309082, 4199250), (21, 73403932, 4325715), (22, 67309082, 4330320), (23, 6522910, 5456400), (25, 73403932, 4391250), (26, 67309082, 4395600), (27, 6522910, 5391120), (28, 73403932, 4399440), (29, 73629726, 5517840), (30, 6522910, 5260050), (31, 73631774, 5517840)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert12 : row 5 (2195470,6) (stages 6) := by
  refine ⟨cones12,cases12,?_,?_,?_⟩ <;> decide +kernel
def cones13 : List CopyRule := []
def cases13 : List IsoRule := [(7, 67309084, 2102100), (11, 4394518, 78930), (13, 67309082, 2102595), (14, 4394518, 2176080), (15, 4426782, 5517840), (19, 71372314, 4199250), (21, 73532956, 4325685), (22, 71372314, 4330320), (23, 67341342, 5517840), (25, 6426140, 4391250), (26, 4394522, 4395600), (27, 71372318, 336180), (28, 6426140, 4399440), (29, 6522910, 4411920), (30, 71372318, 2425140), (31, 71535646, 5517840)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert13 : row 5 (99342,6) (stages 6) := by
  refine ⟨cones13,cases13,?_,?_,?_⟩ <;> decide +kernel
def cones14 : List CopyRule := []
def cases14 : List IsoRule := [(3, 71501338, 4199250), (5, 73532956, 4325715), (6, 71501338, 4330320), (7, 4426782, 4534800), (9, 73532956, 4391250), (10, 71501338, 4395600), (11, 4426782, 4530960), (12, 73532956, 4399440), (13, 6522910, 4534800), (14, 4426782, 4522770), (15, 67309342, 3280980), (17, 73534492, 4206930), (18, 71502362, 4411920), (19, 71503386, 4199250), (20, 73534492, 4338000), (21, 73535004, 4325715), (22, 71503386, 4330320), (23, 71535646, 4534800), (24, 73534492, 4399440), (25, 73535004, 4391250), (26, 71503386, 4395600), (27, 71535646, 4530960), (28, 73535004, 4399440), (29, 73631774, 4534800), (30, 71535646, 4522770), (31, 73632798, 5517840)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert14 : row 5 (2196494,7) (stages 6) := by
  refine ⟨cones14,cases14,?_,?_,?_⟩ <;> decide +kernel
def cones15 : List CopyRule := []
def cases15 : List IsoRule := [(7, 4394524, 74580), (11, 4394522, 75075), (13, 4394518, 87090), (14, 4394510, 5517840), (15, 4394526, 5517840), (19, 6490652, 82725), (21, 71501338, 4199730), (22, 4394518, 4411410), (23, 4426782, 75060), (25, 6490652, 4391205), (26, 4394522, 4400385), (27, 71372318, 5517840), (28, 4394524, 4399440), (29, 4426782, 4400400), (30, 4394526, 5247540), (31, 71503390, 5517840)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert15 : row 5 (67086,6) (stages 6) := by
  refine ⟨cones15,cases15,?_,?_,?_⟩ <;> decide +kernel
def cones16 : List CopyRule := []
def cases16 : List IsoRule := [(3, 6490652, 83235), (5, 71372314, 4199730), (6, 4394518, 4534800), (7, 4394526, 4534800), (9, 73599500, 4391205), (10, 71372314, 4400385), (11, 71372318, 3428880), (12, 6490652, 3294480), (13, 71372318, 282915), (14, 4394526, 4522275), (15, 4394782, 3280980), (17, 71502876, 4199715), (18, 71502364, 4261155), (19, 71503388, 4198995), (20, 71502364, 4399440), (21, 71503386, 4199730), (22, 71503382, 4534800), (23, 71503390, 4534800), (24, 71502876, 4400400), (25, 73599516, 4391205), (26, 71503386, 4400385), (27, 71535646, 4199715), (28, 71503388, 4399440), (29, 71535646, 4400400), (30, 71503390, 4522275), (31, 73600542, 5517840)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert16 : row 5 (2164238,7) (stages 6) := by
  refine ⟨cones16,cases16,?_,?_,?_⟩ <;> decide +kernel
def cones17 : List CopyRule := []
def cases17 : List IsoRule := [(1, 73532956, 275730), (2, 67309082, 4411920), (3, 4426782, 74835), (4, 73532956, 2372880), (5, 67341342, 4411920), (6, 4426782, 2163795), (7, 71501598, 2380560), (8, 73534492, 3417360), (9, 73599516, 3408210), (10, 71503386, 3428880), (11, 71503390, 3428880), (12, 73599516, 3416400), (13, 71535646, 3428880), (14, 71503390, 3428370), (15, 71503646, 3280980), (16, 73534492, 4400400), (17, 73599516, 4391250), (18, 71503386, 4411920), (19, 71503390, 4411920), (20, 73599516, 4399440), (21, 71535646, 4411920), (22, 71503390, 4411410), (23, 71503646, 4329555), (24, 73600028, 4400400), (25, 73600540, 4391250), (26, 73600538, 4411920), (27, 73600542, 4411920), (28, 73600540, 4399440), (29, 73632798, 4411920), (30, 73600542, 4411410), (31, 73633310, 5517840)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert17 : row 5 (2197006,8) (stages 6) := by
  refine ⟨cones17,cases17,?_,?_,?_⟩ <;> decide +kernel
def cones18 : List CopyRule := []
def cases18 : List IsoRule := [(3, 6491164, 1066290), (5, 6490652, 74580), (6, 6490652, 1057620), (7, 71405084, 2163540), (9, 4394522, 87090), (10, 4394522, 1070130), (11, 6491674, 1070130), (12, 4394524, 2311440), (13, 4394526, 2311440), (14, 4394526, 2311425), (15, 4394782, 5517840), (17, 6490652, 82770), (18, 6490652, 1065810), (19, 71405084, 4260690), (20, 67309084, 4338960), (21, 4426782, 87090), (22, 4426782, 1070130), (23, 67309342, 5517840), (24, 4394524, 4400400), (25, 4394526, 4400400), (26, 4394526, 4400385), (27, 4394782, 5387280), (28, 4427292, 4400400), (29, 71501598, 5517840), (30, 71501598, 5517825), (31, 71503646, 5517840)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert18 : row 5 (67342,7) (stages 6) := by
  refine ⟨cones18,cases18,?_,?_,?_⟩ <;> decide +kernel
def cones19 : List CopyRule := []
def cases19 : List IsoRule := [(1, 6426140, 83250), (2, 6426140, 1066290), (3, 71405084, 4261170), (4, 6426140, 2311440), (5, 71372318, 4338960), (6, 71372318, 4338945), (7, 4394782, 4534800), (8, 6426140, 3294480), (9, 71372318, 4400400), (10, 71372318, 4400385), (11, 4394782, 4530960), (12, 71405084, 4400400), (13, 4394782, 4526130), (14, 4394782, 4522290), (15, 6491934, 5517840), (16, 71437852, 4400400), (17, 71503388, 4199730), (18, 71503388, 4261170), (19, 71536156, 4261170), (20, 71503388, 4338960), (21, 71503390, 4338960), (22, 71503390, 4338945), (23, 71503646, 4534800), (24, 71503388, 4400400), (25, 71503390, 4400400), (26, 71503390, 4400385), (27, 71503646, 4530960), (28, 71536156, 4400400), (29, 71503646, 4526130), (30, 71503646, 4522290), (31, 73600798, 5517840)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert19 : row 5 (2164494,8) (stages 6) := by
  refine ⟨cones19,cases19,?_,?_,?_⟩ <;> decide +kernel
def cones20 : List CopyRule := []
def cases20 : List IsoRule := [(0, 73403932, 4400400), (1, 6522910, 82770), (2, 6522910, 1065810), (3, 67309342, 4411920), (4, 73535004, 2372880), (5, 71535646, 2102355), (6, 71535646, 2163795), (7, 71503646, 2380560), (8, 73535004, 3417360), (9, 71535646, 3150930), (10, 71535646, 3212370), (11, 71503646, 3428880), (12, 73600540, 3294480), (13, 73600542, 3294480), (14, 73600542, 3294465), (15, 73600798, 3298320), (16, 73535004, 4400400), (17, 71535646, 4199250), (18, 71535646, 4260690), (19, 71503646, 4411920), (20, 73600540, 4338960), (21, 73600542, 4338960), (22, 73600542, 4338945), (23, 73600798, 4346640), (24, 73600540, 4400400), (25, 73600542, 4400400), (26, 73600542, 4400385), (27, 73600798, 4411920), (28, 73633308, 4400400), (29, 73633310, 4400400), (30, 73633310, 4400385), (31, 73633566, 5517840)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert20 : row 5 (2197262,9) (stages 6) := by
  refine ⟨cones20,cases20,?_,?_,?_⟩ <;> decide +kernel
def cones21 : List CopyRule := []
def cases21 : List IsoRule := [(0, 73629726, 4399440), (1, 73631774, 275025), (2, 73631774, 1323600), (3, 73632798, 1065810), (4, 73631774, 2371920), (5, 73632798, 2114385), (6, 73632798, 2179920), (7, 73633310, 2163795), (8, 73631774, 3416400), (9, 73632798, 3162705), (10, 73632798, 3228240), (11, 73633310, 3212370), (12, 73632798, 3293520), (13, 73633310, 3277905), (14, 73633310, 3282000), (15, 73633566, 3280980), (16, 73631774, 4399440), (17, 73632798, 4207185), (18, 73632798, 4272720), (19, 73633310, 4260690), (20, 73632798, 4338000), (21, 73633310, 4326225), (22, 73633310, 4330320), (23, 73633566, 4329555), (24, 73632798, 4399440), (25, 73633310, 4391505), (26, 73633310, 4395600), (27, 73633566, 4395090), (28, 73633310, 4399440), (29, 73633566, 4399185), (30, 73633566, 4399440), (31, 73633567, 5517840)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert21 : row 5 (2197263,10) (stages 6) := by
  refine ⟨cones21,cases21,?_,?_,?_⟩ <;> decide +kernel
def cones22 : List CopyRule := []
def cases22 : List IsoRule := [(7, 1086790712, 88486416), (11, 1086790712, 88482576), (13, 1086790712, 88478496), (14, 1086790712, 88474401), (15, 149363768, 90452496), (19, 1220942904, 72757776), (21, 1220942904, 72757536), (22, 1220942904, 72757281), (23, 1221008440, 72757776), (25, 1220942904, 72753456), (26, 1220942904, 72753201), (27, 1221008440, 72753936), (28, 1220942904, 72749106), (29, 1221008440, 72749856), (30, 1221008440, 72745761), (31, 1223105592, 73740816), (35, 1220942904, 88486416), (37, 1220942904, 88486176), (38, 1220942904, 88485921), (39, 1221008440, 88486416), (41, 1220942904, 88482096), (42, 1220942904, 88481841), (43, 1221008440, 88482576), (44, 1220942904, 88477746), (45, 1221008440, 88478496), (46, 1221008440, 88474401), (47, 1223105592, 90452496), (49, 1288050744, 88486416), (50, 1288050744, 88486401), (51, 1288051768, 88486416), (52, 1288050744, 88486146), (53, 1288051768, 88486176), (54, 1288051768, 88485921), (55, 1288117304, 88486416), (56, 1288050744, 88482051), (57, 1288051768, 88482096), (58, 1288051768, 88481841), (59, 1288117304, 88482576), (60, 1288051768, 88477746), (61, 1288117304, 88478496), (62, 1288117304, 88474401), (63, 1290214456, 106181136)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert22 : row 6 (73600024,9) (stages 7) := by
  refine ⟨cones22,cases22,?_,?_,?_⟩ <;> decide +kernel
def cones23 : List CopyRule := [(5, 39931956), (12, 39932676), (11, 38887476), (22, 50488341)]
def cases23 : List IsoRule := [(19, 1220680764, 72757776), (25, 1222776892, 72757776), (26, 1220680764, 72745491), (35, 1220811836, 88486416), (38, 1220877364, 88486416), (41, 1283726396, 87036516), (42, 1220811836, 88474131), (49, 1283857464, 88088931), (50, 1287920692, 88486416), (51, 1287920700, 88486416), (52, 1220942900, 88224096), (56, 1283857464, 88285536), (57, 1290016828, 88486416), (58, 1287920700, 88474131)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert23 : row 6 (73534492,9) (stages 7) := by
  refine ⟨cones23,cases23,?_,?_,?_⟩ <;> decide +kernel
def cones24 : List CopyRule := [(6, 50734161), (11, 37838901), (13, 21127221), (51, 50484756), (53, 50419236), (58, 3298836), (60, 3233316)]
def cases24 : List IsoRule := [(19, 1149639740, 88486416), (21, 1149639740, 88486176), (25, 1214650428, 88302096), (26, 1220942876, 88281606), (28, 1220942876, 88285446), (35, 1216748604, 88486416), (37, 1216748604, 88486176), (41, 1287984180, 84173331), (42, 1220942892, 88281606), (44, 1220942892, 88285446), (49, 1288049720, 88088886), (50, 1220942900, 88302081), (52, 1220942900, 88301826), (56, 1220942904, 88285536), (57, 1223039036, 88302096)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert24 : row 6 (71502876,9) (stages 7) := by
  refine ⟨cones24,cases24,?_,?_,?_⟩ <;> decide +kernel
def cones25 : List CopyRule := [(5, 39931956), (3, 23220276), (12, 39932676), (10, 23220996), (22, 50668641), (38, 50603361)]
def cases25 : List IsoRule := [(25, 149297212, 72757776), (41, 149297212, 88486416), (49, 214309944, 88088931), (50, 214309940, 88486416), (52, 214309940, 88486176), (56, 214309944, 88285536), (57, 216406076, 88486416)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert25 : row 6 (6491164,9) (stages 7) := by
  refine ⟨cones25,cases25,?_,?_,?_⟩ <;> decide +kernel
def cones26 : List CopyRule := [(3, 23220276), (5, 39931956), (6, 50734161), (10, 23220996), (12, 39932676)]
def cases26 : List IsoRule := [(9, 1088821308, 88486416), (17, 1288049720, 72360291), (18, 1220942900, 72757776), (20, 1220942900, 72757536), (24, 1288049720, 72556896), (25, 1223039036, 72757776), (33, 1288049720, 88088931), (34, 1220942900, 88486416), (36, 1220942900, 88486176), (40, 1288049720, 88285536), (41, 1223039036, 88486416), (48, 1288050744, 88302096), (49, 1288051768, 88088931), (50, 1288051764, 88486416), (52, 1288051764, 88486176), (56, 1288051768, 88285536), (57, 1290147900, 88486416)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert26 : row 6 (73600028,10) (stages 7) := by
  refine ⟨cones26,cases26,?_,?_,?_⟩ <;> decide +kernel
def cones27 : List CopyRule := [(3, 69604656), (5, 51782976), (14, 67265301), (22, 50422821), (41, 37834851), (49, 20074596), (58, 37770771), (60, 19944996)]
def cases27 : List IsoRule := [(25, 1214649404, 88302096), (26, 1218845724, 88281606), (28, 1218845724, 87302406), (38, 1216813612, 90452496), (42, 1220877364, 87319041), (44, 1220942892, 87318786), (50, 1220942892, 88302081), (52, 1220877364, 88301826), (56, 1220877368, 88285536)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert27 : row 6 (71502364,9) (stages 7) := by
  refine ⟨cones27,cases27,?_,?_,?_⟩ <;> decide +kernel
def cones28 : List CopyRule := [(13, 85091076), (14, 67265301), (19, 86074371), (22, 50422821), (35, 69231891), (37, 51406116)]
def cases28 : List IsoRule := [(7, 145168924, 90452496), (11, 1221003820, 55984416), (21, 1221003820, 72757776), (25, 1287982132, 70607376), (26, 1149639740, 70328421), (28, 1149639740, 54661221), (38, 1221003820, 88486401), (41, 1149639740, 87040356), (42, 1287982132, 87319041), (44, 1149639740, 55705956), (49, 1149639740, 88085091), (50, 1149639740, 72417891), (52, 1287982132, 88301826), (56, 1287982136, 88285446), (57, 1287982140, 70582806), (58, 1287982140, 87298566), (60, 1287982140, 88285446)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert28 : row 6 (73599500,9) (stages 7) := by
  refine ⟨cones28,cases28,?_,?_,?_⟩ <;> decide +kernel
def cones29 : List CopyRule := [(2, 101864196), (13, 22175796), (21, 20259936), (37, 51651936), (41, 37834851), (49, 20074596), (60, 19944996)]
def cases29 : List IsoRule := [(25, 1218841660, 55861536), (28, 1218845724, 55861506), (44, 1220942876, 87163236), (52, 214244404, 88301826), (56, 214244408, 88285536)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert29 : row 6 (6490652,9) (stages 7) := by
  refine ⟨cones29,cases29,?_,?_,?_⟩ <;> decide +kernel
def cones30 : List CopyRule := [(2, 101864196), (4, 102847491), (41, 37834851), (49, 20074596)]
def cases30 : List IsoRule := [(9, 1283853372, 87040356), (17, 1283853372, 88085091), (24, 1287982136, 88285536), (25, 1287982140, 70607376), (33, 1283855420, 88302096), (40, 1288049720, 87318816), (48, 1288049720, 88302096), (56, 1287986232, 88285536)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert30 : row 6 (73599516,10) (stages 7) := by
  refine ⟨cones30,cases30,?_,?_,?_⟩ <;> decide +kernel
def cones31 : List CopyRule := [(5, 39927891), (6, 39862611), (12, 40112976), (20, 40047696), (11, 39064416), (19, 38999136), (25, 38879331), (26, 38814051)]
def cases31 : List IsoRule := [(35, 1216814136, 84944451), (41, 1220811836, 87319056), (42, 1220811836, 87319041), (49, 1220811836, 88302096), (50, 1220811836, 88302081), (56, 1216814136, 88286736)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert31 : row 6 (71437852,9) (stages 7) := by
  refine ⟨cones31,cases31,?_,?_,?_⟩ <;> decide +kernel
def cones32 : List CopyRule := [(4, 102843651), (3, 39195456), (25, 38879331), (58, 38815251)]
def cases32 : List IsoRule := [(26, 1287724084, 70607361), (41, 1283595324, 55579236), (42, 1220680764, 55640676), (49, 1283595324, 72356451), (50, 1220680764, 72417891), (56, 1283660856, 88285536)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert32 : row 6 (73532956,9) (stages 7) := by
  refine ⟨cones32,cases32,?_,?_,?_⟩ <;> decide +kernel
def cones33 : List CopyRule := [(5, 39931971), (6, 39866691), (12, 40178496), (20, 40178736)]
def cases33 : List IsoRule := [(11, 1222646844, 51401316), (19, 1222646844, 68178531), (25, 1287658556, 70607376), (26, 1287658556, 70607361), (27, 1287659068, 70668816), (35, 1222646844, 84951651), (41, 1287658556, 87319056), (42, 1287658556, 87319041), (43, 1287659068, 87441936), (49, 1287658556, 88302096), (50, 1287658556, 88302081), (51, 1287659068, 88486416), (56, 1275534392, 88286736), (57, 1289755708, 88302096), (58, 1289755708, 88302081), (59, 1289756220, 106181136)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert33 : row 6 (73403932,9) (stages 7) := by
  refine ⟨cones33,cases33,?_,?_,?_⟩ <;> decide +kernel
def cones34 : List CopyRule := [(5, 39931956), (6, 39866676), (12, 40178496), (3, 39195456), (20, 40178736), (25, 38879331), (26, 38814051)]
def cases34 : List IsoRule := [(41, 1220680764, 55861776), (42, 1220680764, 55861761), (49, 214178876, 88302096), (50, 214178876, 88302081), (56, 210181176, 88286736)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert34 : row 6 (6426140,9) (stages 7) := by
  refine ⟨cones34,cases34,?_,?_,?_⟩ <;> decide +kernel
def cones35 : List CopyRule := [(4, 103028016), (3, 39195456), (25, 38879331), (26, 38814051)]
def cases35 : List IsoRule := [(9, 1283595324, 55861776), (10, 1283595324, 55861761), (17, 1283595324, 72573456), (18, 1283595324, 72573441), (24, 1283660856, 88286736), (33, 1283726396, 88302096), (34, 1283726396, 88302081), (40, 1283857464, 87303696), (41, 1287920700, 87319056), (42, 1287920700, 87319041), (48, 1283857464, 88286736), (49, 1287920700, 88302096), (50, 1287920700, 88302081), (56, 1283923000, 88286736)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert35 : row 6 (73535004,10) (stages 7) := by
  refine ⟨cones35,cases35,?_,?_,?_⟩ <;> decide +kernel
def cones36 : List CopyRule := [(4, 102962256), (19, 86185056), (25, 38879331), (26, 38814051), (35, 69408096), (41, 37834851), (42, 37769571), (49, 20074596), (50, 3297636)]
def cases36 : List IsoRule := [(11, 138747452, 90452496), (56, 1086790712, 88286736)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert36 : row 6 (67309084,9) (stages 7) := by
  refine ⟨cones36,cases36,?_,?_,?_⟩ <;> decide +kernel
def cones37 : List CopyRule := [(4, 103028016), (11, 37838901), (19, 86185056), (25, 38879331), (26, 38814051), (35, 37838931), (41, 37834851), (42, 37769571), (49, 20074596), (50, 3297636)]
def cases37 : List IsoRule := [(56, 147266616, 88286736)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert37 : row 6 (4394524,9) (stages 7) := by
  refine ⟨cones37,cases37,?_,?_,?_⟩ <;> decide +kernel
def cones38 : List CopyRule := [(4, 102962256), (3, 69604656), (25, 38879331), (26, 38814051), (41, 37834851), (42, 37769571), (49, 20074596), (50, 3297636)]
def cases38 : List IsoRule := [(9, 1210457148, 88302096), (10, 1210457148, 88302081), (17, 1149639740, 72573456), (18, 1149639740, 72573441), (24, 214244408, 70607376), (33, 1216748604, 88302096), (34, 1216748604, 88302081), (40, 1220877368, 88286736), (48, 1220942904, 88302096), (56, 1221008440, 88286736)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert38 : row 6 (71503388,10) (stages 7) := by
  refine ⟨cones38,cases38,?_,?_,?_⟩ <;> decide +kernel
def cones39 : List CopyRule := [(1, 100815636), (2, 101864196), (4, 103093296)]
def cases39 : List IsoRule := [(8, 1283660856, 55861776), (16, 1283857464, 72573456), (24, 1287986232, 72558096), (32, 1283857464, 88302096), (40, 1287986232, 88286736), (48, 1288051768, 88302096), (56, 1288117304, 88286736)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert39 : row 6 (73600540,11) (stages 7) := by
  refine ⟨cones39,cases39,?_,?_,?_⟩ <;> decide +kernel
def cones40 : List CopyRule := [(1, 100812051), (2, 101860611), (4, 103027536)]
def cases40 : List IsoRule := [(24, 214309944, 70607376), (40, 214244408, 54863376), (48, 214244408, 70592016), (56, 1214716984, 88286736)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert40 : row 6 (71405084,10) (stages 7) := by
  refine ⟨cones40,cases40,?_,?_,?_⟩ <;> decide +kernel
def cones41 : List CopyRule := [(11, 86250336), (13, 85205856), (14, 84157281), (19, 86185056), (21, 85140576), (22, 84092001), (25, 38879331), (26, 38814051), (28, 22037091), (35, 69408096), (37, 68363616), (38, 67315041), (41, 37834851), (42, 37769571), (44, 20992611), (49, 36786276), (50, 36720996), (52, 19944036)]
def cases41 : List IsoRule := [(7, 15146040, 34628931), (56, 15146040, 88302096)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert41 : row 6 (232988,9) (stages 7) := by
  refine ⟨cones41,cases41,?_,?_,?_⟩ <;> decide +kernel
def cones42 : List CopyRule := [(4, 103027536), (1, 100934481), (2, 101983056)]
def cases42 : List IsoRule := [(24, 147266616, 54878736), (40, 1086790712, 87319056), (48, 147266616, 88302096), (56, 149363768, 88302096)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert42 : row 6 (4427292,10) (stages 7) := by
  refine ⟨cones42,cases42,?_,?_,?_⟩ <;> decide +kernel
def cones43 : List CopyRule := [(1, 100934481), (2, 101983056), (4, 103027536)]
def cases43 : List IsoRule := [(8, 210181176, 54878736), (16, 210181176, 70607376), (24, 1214716984, 88302096), (32, 1216814136, 88302096), (40, 1221008440, 87319056), (48, 1221008440, 88302096), (56, 1223105592, 88302096)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert43 : row 6 (71536156,11) (stages 7) := by
  refine ⟨cones43,cases43,?_,?_,?_⟩ <;> decide +kernel
def cones44 : List CopyRule := [(1, 101000001), (2, 102048576), (4, 103093056)]
def cases44 : List IsoRule := [(0, 1275534392, 88302096), (8, 1283923000, 55861776), (16, 1283923000, 72573456), (24, 1288117304, 70607376), (32, 1283923000, 88302096), (40, 1288117304, 87319056), (48, 1288117304, 88302096), (56, 1290214456, 88302096)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert44 : row 6 (73633308,12) (stages 7) := by
  refine ⟨cones44,cases44,?_,?_,?_⟩ <;> decide +kernel
def cones45 : List CopyRule := [(5, 51782976), (17, 51791136), (20, 51791106)]
def cases45 : List IsoRule := [(11, 147135034, 90452496), (14, 147135034, 90451986), (26, 147135034, 90320916), (35, 1220877364, 83968866), (38, 1220877364, 86066016), (41, 1220877364, 84099426), (42, 1220876842, 90452496), (43, 1220876858, 90452496), (44, 1220877364, 86196576), (46, 1220876858, 90451986), (50, 1220877364, 88154976), (56, 1220877364, 88285536), (58, 1220876858, 90320916)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert45 : row 6 (71502362,9) (stages 7) := by
  refine ⟨cones45,cases45,?_,?_,?_⟩ <;> decide +kernel
def cones46 : List CopyRule := [(17, 20333856), (5, 51782736), (20, 20333826), (33, 51794976), (36, 51794946), (50, 33772641), (56, 33637731)]
def cases46 : List IsoRule := [(11, 147131962, 90452496), (14, 147131962, 90451986), (26, 147135034, 70410261), (42, 147135034, 85090356)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert46 : row 6 (71501338,9) (stages 7) := by
  refine ⟨cones46,cases46,?_,?_,?_⟩ <;> decide +kernel
def cones47 : List CopyRule := [(24, 33965331), (36, 51794946), (7, 55664676), (11, 37773621), (49, 51529056), (50, 33772641)]
def cases47 : List IsoRule := [(13, 147002938, 90452496), (14, 147002938, 73736961), (19, 1210457148, 67187301), (21, 1086659130, 67330341), (22, 1221003820, 72486966), (35, 1210457148, 84943716), (41, 1221003820, 88277286), (42, 1086659130, 85090356)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert47 : row 6 (71372314,9) (stages 7) := by
  refine ⟨cones47,cases47,?_,?_,?_⟩ <;> decide +kernel
def cones48 : List CopyRule := [(5, 51782736), (9, 56709156), (12, 56709636), (17, 51791136), (20, 51791106), (33, 51794976), (36, 51794946), (56, 33776721)]
def cases48 : List IsoRule := [(26, 1086659130, 72558081), (42, 1086659130, 88286721), (50, 1287724084, 88154976)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert48 : row 6 (67309082,9) (stages 7) := by
  refine ⟨cones48,cases48,?_,?_,?_⟩ <;> decide +kernel
def cones49 : List CopyRule := [(9, 56709156), (12, 56709636), (7, 55664676), (21, 51717216), (37, 51651936), (49, 51733506), (52, 51733536), (56, 33842481)]
def cases49 : List IsoRule := [(19, 214112812, 72418086), (22, 214112812, 72426246), (26, 1220744730, 22295136), (35, 1218845724, 84943716), (38, 1218845724, 85066596), (42, 147135034, 88482561), (50, 214244404, 88154976)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert49 : row 6 (4394522,9) (stages 7) := by
  refine ⟨cones49,cases49,?_,?_,?_⟩ <;> decide +kernel
def cones50 : List CopyRule := [(5, 51782736), (9, 56709156), (12, 56709636), (17, 51791136), (20, 51791106), (24, 33965331), (33, 51794976), (36, 51794946), (50, 33772641)]
def cases50 : List IsoRule := [(3, 1218841660, 84943716), (6, 1218841660, 85066596), (10, 1086659130, 88482561), (18, 1287982132, 88154976), (34, 1287984180, 88155696), (40, 1220877364, 88286736), (42, 1220876858, 88482561), (48, 1220942900, 88286736)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert50 : row 6 (71503386,10) (stages 7) := by
  refine ⟨cones50,cases50,?_,?_,?_⟩ <;> decide +kernel
def cones51 : List CopyRule := [(3, 23285796), (6, 39866676), (9, 56709156), (12, 56709636), (21, 51717216), (26, 33895521), (37, 51651936), (42, 33830241), (49, 51733506), (50, 33907731), (52, 51733536), (56, 33907761)]
def cases51 : List IsoRule := [(5, 138747452, 36705876), (10, 138747452, 52495956), (17, 214244404, 72365601), (18, 214244404, 72427056), (20, 214244404, 72496641), (24, 214244404, 72558096), (33, 214244404, 88094241), (34, 214244404, 88155696), (36, 214244404, 88225281), (40, 214244404, 88286736), (48, 214309940, 88286736)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert51 : row 6 (6491674,10) (stages 7) := by
  refine ⟨cones51,cases51,?_,?_,?_⟩ <;> decide +kernel
def cones52 : List CopyRule := [(3, 23285796), (5, 51782736), (6, 39866676), (9, 56709156), (10, 33961041), (12, 56709636), (17, 51791136), (18, 33965361), (20, 51791106), (24, 33965331), (33, 51794976), (34, 33969201), (36, 51794946), (40, 33969171)]
def cases52 : List IsoRule := [(1, 1287724084, 88094241), (2, 1287724084, 88155696), (4, 1287724084, 88225281), (8, 1287724084, 88286736), (16, 1287920692, 72558096), (32, 1287920692, 88286736), (48, 1288051764, 88286736)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert52 : row 6 (73600538,11) (stages 7) := by
  refine ⟨cones52,cases52,?_,?_,?_⟩ <;> decide +kernel
def cones53 : List CopyRule := [(3, 23412786), (6, 23351856), (10, 23413536), (18, 23409696), (34, 23344416)]
def cases53 : List IsoRule := [(5, 1289754684, 33898851), (9, 1289754684, 50676066), (12, 1289754684, 52773216), (13, 1289755708, 52449636), (17, 1289754684, 67449186), (20, 1289754684, 69546336), (21, 1289755708, 69226851), (24, 1289754684, 70590816), (25, 1289755708, 70275426), (28, 1289755708, 70406496), (29, 1289756220, 70386021), (33, 1289754684, 84160866), (36, 1289754684, 86258016), (37, 1289755708, 85999971), (40, 1289754684, 87302496), (41, 1289755708, 87048546), (44, 1289755708, 87179616), (45, 1289756220, 87163236), (48, 1289754684, 88285536), (49, 1289755708, 88093026), (52, 1289755708, 88224096), (53, 1289756220, 88211811), (56, 1289755708, 88285536), (57, 1289756220, 88277346), (60, 1289756220, 88285536), (61, 1290240062, 106181136)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert53 : row 6 (73629726,10) (stages 7) := by
  refine ⟨cones53,cases53,?_,?_,?_⟩ <;> decide +kernel
def cones54 : List CopyRule := [(2, 101987616), (5, 22422336), (9, 22426176), (12, 22425666), (17, 22430256), (20, 22429746), (24, 22429731)]
def cases54 : List IsoRule := [(33, 1222776892, 5517666), (36, 1222776892, 39072096), (40, 1222776892, 55845216), (48, 216275004, 88285536)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert54 : row 6 (6522910,10) (stages 7) := by
  refine ⟨cones54,cases54,?_,?_,?_⟩ <;> decide +kernel
def cones55 : List CopyRule := [(2, 101987616), (5, 22422336), (9, 22426176), (12, 22425666), (17, 22430256), (20, 22429746), (24, 22429731)]
def cases55 : List IsoRule := [(1, 1290012732, 84160866), (4, 1290012732, 86258016), (8, 1290012732, 87302496), (16, 1290012732, 88285536), (32, 1290014780, 88286736), (33, 1290016828, 84160866), (36, 1290016828, 86258016), (40, 1290016828, 87302496), (48, 1290016828, 88285536)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert55 : row 6 (73631774,11) (stages 7) := by
  refine ⟨cones55,cases55,?_,?_,?_⟩ <;> decide +kernel
def cones56 : List CopyRule := [(2, 101917776), (8, 103895076), (21, 85140576), (37, 68363616), (49, 52514916), (52, 50418276)]
def cases56 : List IsoRule := [(5, 1088821308, 33642036), (17, 1283853372, 67245621), (20, 1283853372, 69211701), (33, 1283853372, 84022836), (36, 1283853372, 85988916), (48, 1088821308, 88286736)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert56 : row 6 (67341342,10) (stages 7) := by
  refine ⟨cones56,cases56,?_,?_,?_⟩ <;> decide +kernel
def cones57 : List CopyRule := [(2, 101983536), (8, 103895076), (5, 68560176), (33, 21385776), (36, 21385266)]
def cases57 : List IsoRule := [(17, 1218841660, 4535826), (20, 1218841660, 38090256), (48, 149297212, 88286736)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert57 : row 6 (4426782,10) (stages 7) := by
  refine ⟨cones57,cases57,?_,?_,?_⟩ <;> decide +kernel
def cones58 : List CopyRule := [(2, 101930016), (8, 103895076), (5, 68560176), (33, 21385776), (36, 21385266)]
def cases58 : List IsoRule := [(1, 1283595324, 84022836), (4, 1283595324, 85988916), (16, 1222776892, 88286736), (17, 1287982140, 84160866), (20, 1287982140, 86258016), (32, 1283726396, 85988916), (48, 1223039036, 88286736)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert58 : row 6 (71535646,11) (stages 7) := by
  refine ⟨cones58,cases58,?_,?_,?_⟩ <;> decide +kernel
def cones59 : List CopyRule := [(1, 100749876), (2, 102052896), (4, 102846516), (8, 103895076)]
def cases59 : List IsoRule := [(0, 1289754684, 88286736), (16, 1290016828, 72558096), (32, 1290016828, 88286736), (48, 1290147900, 88286736)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert59 : row 6 (73632798,12) (stages 7) := by
  refine ⟨cones59,cases59,?_,?_,?_⟩ <;> decide +kernel
def cones60 : List CopyRule := [(3, 69604656), (12, 68564226), (37, 21189216), (38, 50603361), (41, 69292131), (42, 37769571), (49, 20209746), (50, 3297636), (52, 50418276), (56, 33842001)]
def cases60 : List IsoRule := [(21, 147002938, 88086066), (22, 1220744730, 86050356), (25, 145168924, 88277286), (26, 147002938, 88286721)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert60 : row 6 (4394518,9) (stages 7) := by
  refine ⟨cones60,cases60,?_,?_,?_⟩ <;> decide +kernel
def cones61 : List CopyRule := [(3, 69604656), (6, 50734401), (12, 68564226), (17, 51791136), (24, 33965331), (37, 20205666), (41, 69292131), (42, 37769571), (50, 3297636), (52, 50418276)]
def cases61 : List IsoRule := [(5, 1221003820, 86049891), (9, 1221003820, 87294306), (10, 1221003820, 87167076), (18, 1221003820, 88085091), (20, 1221003820, 88285536), (33, 1220942892, 84162081), (34, 1220942892, 84952626), (36, 1220942892, 86197761), (40, 1220942892, 87168516), (48, 1220942892, 88286736)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert61 : row 6 (71503382,10) (stages 7) := by
  refine ⟨cones61,cases61,?_,?_,?_⟩ <;> decide +kernel
def cones62 : List CopyRule := [(7, 87121956), (11, 39064416), (13, 21311586), (14, 4350261), (19, 86185056), (22, 50668641), (25, 86065251), (26, 38814051), (28, 22241856), (35, 37773651), (37, 21189216), (38, 3417441), (41, 68309856), (44, 68171106), (49, 20275266), (50, 3297636), (52, 50418276), (56, 33842001)]
def cases62 : List IsoRule := [(21, 147131962, 70391376), (42, 147131962, 88286721)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert62 : row 6 (4394510,9) (stages 7) := by
  refine ⟨cones62,cases62,?_,?_,?_⟩ <;> decide +kernel
def cones63 : List CopyRule := [(4, 102842451), (3, 38147376), (24, 33965331), (41, 69292131), (42, 37769571), (49, 51529056), (50, 33772641)]
def cases63 : List IsoRule := [(9, 1214649404, 4395621), (10, 1212227130, 87319056), (17, 1214650428, 67188261), (18, 1214649404, 68171301), (33, 1149639740, 5318196), (34, 1210457148, 84944436), (40, 1210457148, 87303696), (48, 1149639740, 72558096)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert63 : row 6 (71372318,10) (stages 7) := by
  refine ⟨cones63,cases63,?_,?_,?_⟩ <;> decide +kernel
def cones64 : List CopyRule := [(4, 103028016), (8, 103895076), (3, 69604656), (48, 20336676)]
def cases64 : List IsoRule := [(17, 1218845724, 4535841), (18, 214112812, 88147491), (33, 1220942876, 83961396), (34, 1218845724, 84944436)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert64 : row 6 (4394526,10) (stages 7) := by
  refine ⟨cones64,cases64,?_,?_,?_⟩ <;> decide +kernel
def cones65 : List CopyRule := [(2, 101930016), (4, 102842451), (8, 103895076), (17, 51791136), (33, 51794976), (48, 20336676)]
def cases65 : List IsoRule := [(1, 1220680764, 83961396), (16, 1220680764, 88286736), (32, 1220811836, 88286736)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert65 : row 6 (71503390,11) (stages 7) := by
  refine ⟨cones65,cases65,?_,?_,?_⟩ <;> decide +kernel
def cones66 : List CopyRule := [(1, 100815636), (2, 101864256), (4, 102846531), (8, 103895076), (48, 20336676)]
def cases66 : List IsoRule := [(0, 1287658556, 88286736), (16, 1287920700, 72558096), (32, 1287920700, 88286736)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert66 : row 6 (73600542,12) (stages 7) := by
  refine ⟨cones66,cases66,?_,?_,?_⟩ <;> decide +kernel
def cones67 : List CopyRule := [(1, 100749891), (2, 102056736), (4, 102846531), (8, 103895076), (16, 104943651), (32, 105988131)]
def cases67 : List IsoRule := [(0, 1289755708, 88286736)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert67 : row 6 (73633310,13) (stages 7) := by
  refine ⟨cones67,cases67,?_,?_,?_⟩ <;> decide +kernel
def cones68 : List CopyRule := [(1, 100880961), (2, 101929536), (4, 102842451), (8, 103891026), (16, 104935506), (32, 106107456)]
def cases68 : List IsoRule := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert68 : row 6 (71501598,11) (stages 7) := by
  refine ⟨cones68,cases68,?_,?_,?_⟩ <;> decide +kernel
def cones69 : List CopyRule := [(4, 102962256), (8, 103895106), (16, 105058896), (32, 106107456)]
def cases69 : List IsoRule := [(1, 216275004, 1394226), (2, 216275004, 17122866), (3, 216406076, 17122866)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert69 : row 6 (67309342,11) (stages 7) := by
  refine ⟨cones69,cases69,?_,?_,?_⟩ <;> decide +kernel
def cones70 : List CopyRule := [(4, 103028016), (8, 103895076), (16, 104935506), (32, 106107456), (3, 55972416)]
def cases70 : List IsoRule := [(1, 214178876, 1394226), (2, 214178876, 17122866)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert70 : row 6 (4394782,11) (stages 7) := by
  refine ⟨cones70,cases70,?_,?_,?_⟩ <;> decide +kernel
def cones71 : List CopyRule := [(1, 100880961), (2, 101929536), (4, 102842451), (8, 103895106), (16, 104935506), (32, 106107456)]
def cases71 : List IsoRule := [(0, 1222646844, 84952626)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert71 : row 6 (71503646,12) (stages 7) := by
  refine ⟨cones71,cases71,?_,?_,?_⟩ <;> decide +kernel
def cones72 : List CopyRule := [(1, 100880916), (2, 101929476), (4, 102846516), (8, 103895076), (16, 104935506), (32, 105984066)]
def cases72 : List IsoRule := [(0, 213917244, 88286736)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert72 : row 6 (6491934,12) (stages 7) := by
  refine ⟨cones72,cases72,?_,?_,?_⟩ <;> decide +kernel
def cones73 : List CopyRule := [(1, 100880961), (2, 101929536), (4, 102846531), (8, 103895106), (16, 104935506), (32, 105984066)]
def cases73 : List IsoRule := [(0, 1287659068, 88286736)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert73 : row 6 (73600798,13) (stages 7) := by
  refine ⟨cones73,cases73,?_,?_,?_⟩ <;> decide +kernel
def cones74 : List CopyRule := [(1, 100946481), (2, 101995056), (4, 102846531), (8, 103895106), (16, 104943666), (32, 105988146)]
def cases74 : List IsoRule := [(0, 1289756220, 88286736)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert74 : row 6 (73633566,14) (stages 7) := by
  refine ⟨cones74,cases74,?_,?_,?_⟩ <;> decide +kernel
def cones75 : List CopyRule := [(1, 101007666), (2, 102055986), (4, 103104561), (8, 104153121), (16, 105197601), (32, 106119201)]
def cases75 : List IsoRule := [(0, 1290240062, 88285536)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert75 : row 6 (73633567,15) (stages 7) := by
  refine ⟨cones75,cases75,?_,?_,?_⟩ <;> decide +kernel
def cones76 : List CopyRule := [(5, 40984645), (3, 24272965), (20, 40985605), (6, 67577185), (18, 24273925), (9, 57761861), (10, 67581281), (12, 67581282), (24, 57762821)]
def cases76 : List IsoRule := [(113, 12306886776, 1702113808)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert76 : row 7 (1288050744,12) (stages 8) := by
  refine ⟨cones76,cases76,?_,?_,?_⟩ <;> decide +kernel
def cones77 : List CopyRule := [(2, 118645765), (5, 40984660), (9, 57761876), (24, 57828357), (12, 67581282), (20, 41116677), (81, 38887540)]
def cases77 : List IsoRule := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert77 : row 7 (1288049720,12) (stages 8) := by
  refine ⟨cones77,cases77,?_,?_,?_⟩ <;> decide +kernel
def cones78 : List CopyRule := [(4, 119936320), (9, 57761876), (10, 57696596), (24, 58070096), (35, 39940180), (67, 38891620), (49, 39932020), (50, 39866740)]
def cases78 : List IsoRule := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert78 : row 7 (1283857464,12) (stages 8) := by
  refine ⟨cones78,cases78,?_,?_,?_⟩ <;> decide +kernel
def cones79 : List CopyRule := [(4, 119805280), (9, 57757796), (10, 57692516), (24, 58004576), (49, 39932020), (67, 38891620), (50, 39866740)]
def cases79 : List IsoRule := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert79 : row 7 (1220942904,12) (stages 8) := by
  refine ⟨cones79,cases79,?_,?_,?_⟩ <;> decide +kernel
def cones80 : List CopyRule := [(4, 119936320), (3, 24272965), (9, 57761861), (10, 57696581), (24, 58070096), (49, 39932020), (50, 39866740), (81, 38887540), (82, 38822260)]
def cases80 : List IsoRule := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert80 : row 7 (214309944,12) (stages 8) := by
  refine ⟨cones80,cases80,?_,?_,?_⟩ <;> decide +kernel
def cones81 : List CopyRule := [(4, 119936320), (8, 120984896), (3, 24272965), (49, 39932020), (50, 39866740), (81, 38887540), (82, 38822260), (97, 21127285), (98, 4350325)]
def cases81 : List IsoRule := [(112, 12239911024, 1698899728)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert81 : row 7 (1288051768,13) (stages 8) := by
  refine ⟨cones81,cases81,?_,?_,?_⟩ <;> decide +kernel
def cones82 : List CopyRule := [(4, 119870560), (9, 57757796), (10, 57692516), (24, 58004576), (49, 39932020), (67, 55668836), (50, 39866740)]
def cases82 : List IsoRule := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert82 : row 7 (1220877368,12) (stages 8) := by
  refine ⟨cones82,cases82,?_,?_,?_⟩ <;> decide +kernel
def cones83 : List CopyRule := [(2, 118711301), (4, 119759877), (8, 120743172), (49, 39932020)]
def cases83 : List IsoRule := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert83 : row 7 (1287982136,12) (stages 8) := by
  refine ⟨cones83,cases83,?_,?_,?_⟩ <;> decide +kernel
def cones84 : List CopyRule := [(4, 119936080), (9, 57761861), (10, 57696581), (24, 58070096), (35, 39940180), (49, 39932020), (50, 39866740), (67, 55668836), (81, 55664756), (82, 55599476)]
def cases84 : List IsoRule := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert84 : row 7 (214244408,12) (stages 8) := by
  refine ⟨cones84,cases84,?_,?_,?_⟩ <;> decide +kernel
def cones85 : List CopyRule := [(4, 119936080), (8, 120984896), (3, 24272980), (49, 39932020), (50, 39866740), (81, 55664756), (82, 55599476), (97, 37838965), (98, 37773685)]
def cases85 : List IsoRule := [(112, 12235716720, 1698899728)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert85 : row 7 (1287986232,13) (stages 8) := by
  refine ⟨cones85,cases85,?_,?_,?_⟩ <;> decide +kernel
def cones86 : List CopyRule := [(5, 40980580), (9, 57757796), (6, 40915300), (3, 24268900), (10, 57692516), (12, 57692772), (24, 58004576), (49, 39932020), (50, 39866740), (52, 23089780)]
def cases86 : List IsoRule := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert86 : row 7 (1216814136,12) (stages 8) := by
  refine ⟨cones86,cases86,?_,?_,?_⟩ <;> decide +kernel
def cones87 : List CopyRule := [(4, 119936080), (9, 57761876), (10, 57696596), (3, 24268900), (24, 58070096), (49, 56709236), (50, 56643956)]
def cases87 : List IsoRule := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert87 : row 7 (1283660856,12) (stages 8) := by
  refine ⟨cones87,cases87,?_,?_,?_⟩ <;> decide +kernel
def cones88 : List CopyRule := [(5, 40984660), (9, 57761876), (6, 40919380), (3, 24272980), (10, 57696596), (12, 57696852), (24, 58070096), (49, 39932020), (50, 39866740), (52, 23089780)]
def cases88 : List IsoRule := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert88 : row 7 (1275534392,12) (stages 8) := by
  refine ⟨cones88,cases88,?_,?_,?_⟩ <;> decide +kernel
def cones89 : List CopyRule := [(5, 40984645), (9, 57761861), (6, 40919365), (10, 57696581), (12, 57696837), (24, 58070096), (35, 39940180), (49, 39932020), (50, 39866740), (52, 23089780), (67, 38891620), (81, 38887540), (82, 38822260), (84, 22045300)]
def cases89 : List IsoRule := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert89 : row 7 (210181176,12) (stages 8) := by
  refine ⟨cones89,cases89,?_,?_,?_⟩ <;> decide +kernel
def cones90 : List CopyRule := [(5, 40984660), (9, 57761876), (6, 40919380), (3, 24272980), (10, 57696596), (12, 57696852), (24, 58070096), (40, 58070336), (49, 39932020), (50, 39866740), (52, 23089780), (81, 38887540), (82, 38822260), (84, 22045300), (97, 37838965), (98, 37773685), (100, 20996725)]
def cases90 : List IsoRule := [(112, 12109887600, 1698918928)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert90 : row 7 (1283923000,13) (stages 8) := by
  refine ⟨cones90,cases90,?_,?_,?_⟩ <;> decide +kernel
def cones91 : List CopyRule := [(4, 119805280), (8, 120853856), (19, 103093360), (35, 37843030), (49, 39932020), (50, 39866740), (67, 37843045), (81, 38887540), (82, 38822260)]
def cases91 : List IsoRule := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert91 : row 7 (1086790712,12) (stages 8) := by
  refine ⟨cones91,cases91,?_,?_,?_⟩ <;> decide +kernel
def cones92 : List CopyRule := [(4, 119870560), (3, 86447200), (24, 58004576), (49, 39932020), (50, 39866740), (81, 38887540), (82, 38822260), (97, 21127285), (98, 4350325)]
def cases92 : List IsoRule := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert92 : row 7 (147266616,12) (stages 8) := by
  refine ⟨cones92,cases92,?_,?_,?_⟩ <;> decide +kernel
def cones93 : List CopyRule := [(8, 120853856), (5, 40980580), (6, 40915300), (3, 24268900), (49, 39932020), (50, 39866740), (52, 23089780), (81, 38887540), (82, 38822260), (84, 22045300), (97, 21127285), (98, 4350325), (100, 4285045)]
def cases93 : List IsoRule := [(112, 11170363504, 1698918928)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert93 : row 7 (1221008440,13) (stages 8) := by
  refine ⟨cones93,cases93,?_,?_,?_⟩ <;> decide +kernel
def cones94 : List CopyRule := [(1, 117843025), (2, 118891600), (4, 119936080), (8, 120984896)]
def cases94 : List IsoRule := [(48, 12235716720, 1447260688), (80, 12235716720, 1698918928), (96, 12239911024, 1699164688), (112, 12244105328, 1698918928)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert94 : row 7 (1288117304,14) (stages 8) := by
  refine ⟨cones94,cases94,?_,?_,?_⟩ <;> decide +kernel
def cones95 : List CopyRule := [(8, 120919136), (3, 24268900), (5, 40980580), (6, 40915300), (49, 23220340), (50, 6443380), (52, 6378100), (81, 38887540), (82, 38822260), (84, 22045300), (97, 37838965), (98, 37773685), (100, 20996725)]
def cases95 : List IsoRule := [(112, 10969036912, 1698918928)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert95 : row 7 (1214716984,13) (stages 8) := by
  refine ⟨cones95,cases95,?_,?_,?_⟩ <;> decide +kernel
def cones96 : List CopyRule := [(19, 103093360), (21, 102048880), (22, 101000305), (35, 103028080), (37, 101983600), (38, 100935025), (49, 39932020), (50, 39866740), (52, 23089780), (67, 86251120), (69, 85206640), (70, 84158065), (81, 38887540), (82, 38822260), (84, 22045300), (97, 37838965), (98, 37773685), (100, 20996725), (56, 23090036)]
def cases96 : List IsoRule := [(15, 32455800, 1985229328)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert96 : row 7 (15146040,12) (stages 8) := by
  refine ⟨cones96,cases96,?_,?_,?_⟩ <;> decide +kernel
def cones97 : List CopyRule := [(4, 119870560), (8, 120919136), (2, 118826080), (49, 39932020), (81, 38887540), (97, 37838965)]
def cases97 : List IsoRule := [(112, 2647537776, 1699164688)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert97 : row 7 (149363768,13) (stages 8) := by
  refine ⟨cones97,cases97,?_,?_,?_⟩ <;> decide +kernel
def cones98 : List CopyRule := [(1, 117777505), (2, 118826080), (4, 119870560), (8, 120919136)]
def cases98 : List IsoRule := [(48, 10969036912, 1699164688), (80, 11170363504, 1683436048), (96, 11170363504, 1699164688), (112, 11237472368, 1699164688)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert98 : row 7 (1223105592,14) (stages 8) := by
  refine ⟨cones98,cases98,?_,?_,?_⟩ <;> decide +kernel
def cones99 : List CopyRule := [(1, 117843025), (2, 118891600), (4, 119936080), (8, 120984656)]
def cases99 : List IsoRule := [(16, 12109887600, 1180119568), (32, 12109887600, 1447506448), (48, 12244105328, 1416049168), (64, 12109887600, 1699164688), (80, 12244105328, 1683436048), (96, 12244105328, 1699164688), (112, 12311214192, 1699164688)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert99 : row 7 (1290214456,15) (stages 8) := by
  refine ⟨cones99,cases99,?_,?_,?_⟩ <;> decide +kernel
def cones100 : List CopyRule := [(5, 40984629), (17, 74539061), (6, 40919365), (3, 24404021), (10, 57696581), (12, 40985349), (65, 68642096), (66, 50816321), (20, 40920085), (24, 74539781)]
def cases100 : List IsoRule := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert100 : row 7 (1287920692,12) (stages 8) := by
  refine ⟨cones100,cases100,?_,?_,?_⟩ <;> decide +kernel
def cones101 : List CopyRule := [(5, 40984629), (17, 74539061), (3, 24272949), (12, 40985349), (6, 50799969), (65, 68642096), (10, 24273669), (24, 74539781), (112, 50623841)]
def cases101 : List IsoRule := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert101 : row 7 (1220942900,12) (stages 8) := by
  refine ⟨cones101,cases101,?_,?_,?_⟩ <;> decide +kernel
def cones102 : List CopyRule := [(3, 24272949), (5, 40984629), (6, 40919365), (17, 74539061), (10, 57696581), (12, 40985349), (20, 40920085), (24, 74539781), (104, 68580656), (112, 50754881)]
def cases102 : List IsoRule := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert102 : row 7 (214309940,12) (stages 8) := by
  refine ⟨cones102,cases102,?_,?_,?_⟩ <;> decide +kernel
def cones103 : List CopyRule := [(3, 24272949), (5, 40984629), (6, 40919365), (17, 74539061), (10, 57696581), (12, 40985349), (9, 68629856), (18, 50808161), (20, 40920085), (24, 74539781), (65, 68642096), (66, 50816321), (104, 68580656), (112, 50754881)]
def cases103 : List IsoRule := [(100, 12239909988, 1702113808)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert103 : row 7 (1288051764,13) (stages 8) := by
  refine ⟨cones103,cases103,?_,?_,?_⟩ <;> decide +kernel
def cones104 : List CopyRule := [(3, 24404021), (5, 41181237), (10, 24404741), (6, 5710945), (12, 41181957), (65, 21456176), (25, 23359541), (98, 50427236), (100, 50492772), (104, 21394736)]
def cases104 : List IsoRule := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert104 : row 7 (1287984180,12) (stages 8) := by
  refine ⟨cones104,cases104,?_,?_,?_⟩ <;> decide +kernel
def cones105 : List CopyRule := [(5, 40984629), (17, 74539061), (12, 40985349), (65, 68642096), (24, 74539781), (22, 5402950), (11, 39940149), (42, 37974358), (70, 5402980), (82, 5398900), (74, 37974373), (112, 50623841)]
def cases105 : List IsoRule := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert105 : row 7 (1220877364,12) (stages 8) := by
  refine ⟨cones105,cases105,?_,?_,?_⟩ <;> decide +kernel
def cones106 : List CopyRule := [(3, 24404021), (5, 41181237), (10, 24404741), (12, 41181957), (66, 50816321), (65, 68642096), (38, 50492692), (25, 40136757), (100, 50492772), (104, 68580656)]
def cases106 : List IsoRule := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert106 : row 7 (1287982132,12) (stages 8) := by
  refine ⟨cones106,cases106,?_,?_,?_⟩ <;> decide +kernel
def cones107 : List CopyRule := [(4, 119563285), (17, 74539061), (3, 24404021), (10, 57696581), (65, 68642096), (24, 74539781), (98, 37773685)]
def cases107 : List IsoRule := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert107 : row 7 (1287724084,12) (stages 8) := by
  refine ⟨cones107,cases107,?_,?_,?_⟩ <;> decide +kernel
def cones108 : List CopyRule := [(4, 119563285), (17, 74539061), (3, 24404021), (10, 57696581), (24, 74539781), (82, 5398900), (104, 68580656)]
def cases108 : List IsoRule := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert108 : row 7 (214244404,12) (stages 8) := by
  refine ⟨cones108,cases108,?_,?_,?_⟩ <;> decide +kernel
def cones109 : List CopyRule := [(3, 24531011), (5, 41308227), (24, 23543891), (40, 23547971), (48, 23547956), (10, 24531776), (18, 24532016), (34, 24528176)]
def cases109 : List IsoRule := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert109 : row 7 (1290014780,12) (stages 8) := by
  refine ⟨cones109,cases109,?_,?_,?_⟩ <;> decide +kernel
def cones110 : List CopyRule := [(2, 118900016), (5, 41308227), (24, 40321107), (40, 40325187), (48, 40325172), (72, 22503491), (80, 22503476)]
def cases110 : List IsoRule := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert110 : row 7 (1290012732,12) (stages 8) := by
  refine ⟨cones110,cases110,?_,?_,?_⟩ <;> decide +kernel
def cones111 : List CopyRule := [(2, 118900016), (5, 41308227), (24, 23543891), (40, 23547971), (48, 23547956), (72, 22503491), (80, 22503476)]
def cases111 : List IsoRule := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert111 : row 7 (1289754684,12) (stages 8) := by
  refine ⟨cones111,cases111,?_,?_,?_⟩ <;> decide +kernel
def cones112 : List CopyRule := [(2, 118900016), (5, 41304147), (24, 23543891), (40, 23547971), (48, 23547956), (72, 22503491), (80, 22503476)]
def cases112 : List IsoRule := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert112 : row 7 (216275004,12) (stages 8) := by
  refine ⟨cones112,cases112,?_,?_,?_⟩ <;> decide +kernel
def cones113 : List CopyRule := [(8, 120676421), (16, 121724981), (2, 118900016), (5, 41308227), (36, 41305392), (97, 70344821)]
def cases113 : List IsoRule := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert113 : row 7 (1290016828,13) (stages 8) := by
  refine ⟨cones113,cases113,?_,?_,?_⟩ <;> decide +kernel
def cones114 : List CopyRule := [(2, 118777136), (5, 41246787), (24, 22495331), (48, 23547956), (72, 22503491), (80, 22503476)]
def cases114 : List IsoRule := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert114 : row 7 (1222776892,12) (stages 8) := by
  refine ⟨cones114,cases114,?_,?_,?_⟩ <;> decide +kernel
def cones115 : List CopyRule := [(3, 24469571), (5, 41246787), (10, 24531716), (48, 23547956), (72, 22503491), (18, 24470531), (6, 50799969)]
def cases115 : List IsoRule := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert115 : row 7 (1214650428,12) (stages 8) := by
  refine ⟨cones115,cases115,?_,?_,?_⟩ <;> decide +kernel
def cones116 : List CopyRule := [(16, 121724981), (2, 118764896), (5, 40984629), (12, 40985349), (97, 70344821)]
def cases116 : List IsoRule := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert116 : row 7 (1088821308,12) (stages 8) := by
  refine ⟨cones116,cases116,?_,?_,?_⟩ <;> decide +kernel
def cones117 : List CopyRule := [(16, 121724981), (5, 40984629), (3, 24272949), (12, 40985349), (72, 22503491), (38, 50734449)]
def cases117 : List IsoRule := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert117 : row 7 (149297212,12) (stages 8) := by
  refine ⟨cones117,cases117,?_,?_,?_⟩ <;> decide +kernel
def cones118 : List CopyRule := [(16, 121724981), (2, 118777136), (4, 119825712), (72, 22503491), (41, 101987696), (97, 70344821)]
def cases118 : List IsoRule := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert118 : row 7 (1223039036,13) (stages 8) := by
  refine ⟨cones118,cases118,?_,?_,?_⟩ <;> decide +kernel
def cones119 : List CopyRule := [(8, 120676421), (16, 121724981), (2, 118900016), (4, 119948592), (97, 70344821)]
def cases119 : List IsoRule := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert119 : row 7 (216406076,13) (stages 8) := by
  refine ⟨cones119,cases119,?_,?_,?_⟩ <;> decide +kernel
def cones120 : List CopyRule := [(2, 118900016), (8, 120676421), (16, 121724981), (4, 119948592), (33, 23548736), (65, 22504256)]
def cases120 : List IsoRule := [(96, 12306886776, 1698918928)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert120 : row 7 (1290147900,14) (stages 8) := by
  refine ⟨cones120,cases120,?_,?_,?_⟩ <;> decide +kernel
def cones121 : List CopyRule := [(13, 21131318), (19, 87126086), (22, 55734598), (38, 4354390), (41, 21327926), (21, 87191622), (26, 39022918), (44, 67269462), (67, 87126116), (73, 21323891), (70, 4354405), (81, 87122036), (82, 38822260), (88, 22311776), (97, 21327971), (74, 4419941), (76, 67269477), (112, 50689121)]
def cases121 : List IsoRule := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert121 : row 7 (1220942892,12) (stages 8) := by
  refine ⟨cones121,cases121,?_,?_,?_⟩ <;> decide +kernel
def cones122 : List CopyRule := [(8, 120676436), (2, 118711376), (5, 40984660), (20, 41116752), (81, 38887540)]
def cases122 : List IsoRule := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert122 : row 7 (1283855420,12) (stages 8) := by
  refine ⟨cones122,cases122,?_,?_,?_⟩ <;> decide +kernel
def cones123 : List CopyRule := [(8, 120676436), (5, 40984660), (6, 40919380), (20, 41116752), (35, 103903316), (19, 103903301), (49, 103895156), (50, 39866740)]
def cases123 : List IsoRule := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert123 : row 7 (1283726396,12) (stages 8) := by
  refine ⟨cones123,cases123,?_,?_,?_⟩ <;> decide +kernel
def cones124 : List CopyRule := [(8, 120672356), (16, 121724981), (5, 40980580), (96, 21454901), (67, 87126116)]
def cases124 : List IsoRule := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert124 : row 7 (1220811836,12) (stages 8) := by
  refine ⟨cones124,cases124,?_,?_,?_⟩ <;> decide +kernel
def cones125 : List CopyRule := [(16, 121724981), (3, 24526931), (5, 41304147), (40, 21450851), (72, 21454931), (96, 21454901)]
def cases125 : List IsoRule := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert125 : row 7 (1287658556,12) (stages 8) := by
  refine ⟨cones125,cases125,?_,?_,?_⟩ <;> decide +kernel
def cones126 : List CopyRule := [(8, 120676421), (16, 121724981), (3, 24526931), (5, 41304147), (96, 21454901)]
def cases126 : List IsoRule := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert126 : row 7 (214178876,12) (stages 8) := by
  refine ⟨cones126,cases126,?_,?_,?_⟩ <;> decide +kernel
def cones127 : List CopyRule := [(8, 120676436), (16, 121724981), (3, 24526931), (5, 41304147), (6, 40919380), (96, 21454901)]
def cases127 : List IsoRule := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert127 : row 7 (1287920700,13) (stages 8) := by
  refine ⟨cones127,cases127,?_,?_,?_⟩ <;> decide +kernel
def cones128 : List CopyRule := [(8, 120672356), (5, 40980580), (6, 40915300), (20, 41227360), (49, 103895156), (67, 38891620), (50, 39866740)]
def cases128 : List IsoRule := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert128 : row 7 (1216748604,12) (stages 8) := by
  refine ⟨cones128,cases128,?_,?_,?_⟩ <;> decide +kernel
def cones129 : List CopyRule := [(8, 120672356), (2, 118711376), (5, 40980580), (20, 41116752), (49, 103895156)]
def cases129 : List IsoRule := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert129 : row 7 (1283853372,12) (stages 8) := by
  refine ⟨cones129,cases129,?_,?_,?_⟩ <;> decide +kernel
def cones130 : List CopyRule := [(8, 120676436), (5, 40984660), (6, 40919380), (20, 41116752), (35, 103903316), (67, 38891620), (49, 103895156), (50, 56643956)]
def cases130 : List IsoRule := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert130 : row 7 (1283595324,12) (stages 8) := by
  refine ⟨cones130,cases130,?_,?_,?_⟩ <;> decide +kernel
def cones131 : List CopyRule := [(8, 120676436), (5, 40984660), (6, 40919380), (20, 41292880), (35, 103903316), (81, 38887540), (49, 103895156), (50, 39866740)]
def cases131 : List IsoRule := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert131 : row 7 (1149639740,12) (stages 8) := by
  refine ⟨cones131,cases131,?_,?_,?_⟩ <;> decide +kernel
def cones132 : List CopyRule := [(6, 40915300), (10, 57692516), (12, 41182032), (25, 22429811), (41, 21385331), (49, 103895156), (67, 38826340), (81, 85156976), (97, 21393491), (50, 39866740), (112, 50689121), (56, 23360336)]
def cases132 : List IsoRule := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert132 : row 7 (1220942876,12) (stages 8) := by
  refine ⟨cones132,cases132,?_,?_,?_⟩ <;> decide +kernel
def cones133 : List CopyRule := [(8, 120672356), (16, 121724981), (5, 40980580), (96, 21454901), (67, 87126116)]
def cases133 : List IsoRule := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert133 : row 7 (1220680764,12) (stages 8) := by
  refine ⟨cones133,cases133,?_,?_,?_⟩ <;> decide +kernel
def cones134 : List CopyRule := [(2, 118842371), (5, 41246787), (48, 23547956), (72, 39280707)]
def cases134 : List IsoRule := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert134 : row 7 (1214649404,12) (stages 8) := by
  refine ⟨cones134,cases134,?_,?_,?_⟩ <;> decide +kernel
def cones135 : List CopyRule := [(64, 123818036), (3, 24469571), (5, 41246787), (24, 22495331), (40, 21450851), (48, 23547956)]
def cases135 : List IsoRule := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert135 : row 7 (1222646844,12) (stages 8) := by
  refine ⟨cones135,cases135,?_,?_,?_⟩ <;> decide +kernel
def cones136 : List CopyRule := [(8, 120676436), (16, 121724981), (32, 122773556), (64, 123818036), (3, 24531011), (5, 41308227)]
def cases136 : List IsoRule := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert136 : row 7 (1289755708,13) (stages 8) := by
  refine ⟨cones136,cases136,?_,?_,?_⟩ <;> decide +kernel
def cones137 : List CopyRule := [(6, 40915300), (10, 57692516), (12, 41247552), (65, 85419056), (20, 41247792), (25, 22429811), (41, 21385331), (49, 103895156), (50, 39866740), (56, 23425856)]
def cases137 : List IsoRule := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert137 : row 7 (1218845724,12) (stages 8) := by
  refine ⟨cones137,cases137,?_,?_,?_⟩ <;> decide +kernel
def cones138 : List CopyRule := [(2, 118842416), (5, 40980580), (24, 22495331), (40, 21450851), (72, 22503491), (80, 22503476), (49, 103895156)]
def cases138 : List IsoRule := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert138 : row 7 (1218841660,12) (stages 8) := by
  refine ⟨cones138,cases138,?_,?_,?_⟩ <;> decide +kernel
def cones139 : List CopyRule := [(8, 120672356), (5, 40980580), (6, 40915300), (20, 41227360), (49, 39932020), (67, 38891620), (50, 39866740)]
def cases139 : List IsoRule := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert139 : row 7 (1210457148,12) (stages 8) := by
  refine ⟨cones139,cases139,?_,?_,?_⟩ <;> decide +kernel
def cones140 : List CopyRule := [(8, 120741972), (2, 118711376), (4, 119759952), (96, 21454901), (49, 103895156), (81, 87187572)]
def cases140 : List IsoRule := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert140 : row 7 (1287982140,13) (stages 8) := by
  refine ⟨cones140,cases140,?_,?_,?_⟩ <;> decide +kernel
def cones141 : List CopyRule := [(11, 37842998), (21, 20082758), (26, 39088438), (38, 3305814), (41, 38105142), (49, 20279366), (28, 22245958), (67, 37843043), (73, 37838963), (74, 38822259), (69, 20082788), (70, 3305829), (84, 22045300), (100, 4285045), (81, 20078708), (98, 3301749), (88, 85226336)]
def cases141 : List IsoRule := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert141 : row 7 (1216813612,12) (stages 8) := by
  refine ⟨cones141,cases141,?_,?_,?_⟩ <;> decide +kernel
def cones142 : List CopyRule := [(24, 86459907), (66, 67593041), (14, 67269397), (21, 20082758), (35, 69235987), (41, 38105142), (44, 4420182), (49, 20279366), (52, 50689062), (73, 38101107), (69, 20082788), (84, 22045300), (97, 38105187), (76, 4420197)]
def cases142 : List IsoRule := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert142 : row 7 (1221003820,12) (stages 8) := by
  refine ⟨cones142,cases142,?_,?_,?_⟩ <;> decide +kernel
def cones143 : List CopyRule := [(3, 24461411), (5, 41238627), (6, 41181493), (12, 41181973), (96, 67592981), (25, 23412851), (26, 6582581), (74, 38822259), (88, 85226336)]
def cases143 : List IsoRule := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert143 : row 7 (214112812,12) (stages 8) := by
  refine ⟨cones143,cases143,?_,?_,?_⟩ <;> decide +kernel
def cones144 : List CopyRule := [(13, 22179892), (19, 38891587), (25, 22429811), (14, 5402934), (35, 69408112), (41, 37834867), (42, 39866739), (49, 20074612), (52, 23089780), (67, 38826339), (73, 22442036), (74, 5529971), (81, 22442051), (82, 5534051), (76, 5468772), (69, 22049380), (98, 3301749), (56, 102069056)]
def cases144 : List IsoRule := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert144 : row 7 (145168924,12) (stages 8) := by
  refine ⟨cones144,cases144,?_,?_,?_⟩ <;> decide +kernel
def cones145 : List CopyRule := [(32, 122765411), (64, 123813971), (5, 40976467), (24, 23543891), (3, 24526931)]
def cases145 : List IsoRule := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert145 : row 7 (213917244,12) (stages 8) := by
  refine ⟨cones145,cases145,?_,?_,?_⟩ <;> decide +kernel
def cones146 : List CopyRule := [(8, 120676436), (16, 121725011), (32, 122765411), (64, 123813971), (5, 40976467), (3, 24526931)]
def cases146 : List IsoRule := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert146 : row 7 (1287659068,13) (stages 8) := by
  refine ⟨cones146,cases146,?_,?_,?_⟩ <;> decide +kernel
def cones147 : List CopyRule := [(8, 120676436), (16, 121725011), (32, 122773571), (64, 123818051), (3, 24531011), (5, 40980547), (6, 40915267)]
def cases147 : List IsoRule := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert147 : row 7 (1289756220,14) (stages 8) := by
  refine ⟨cones147,cases147,?_,?_,?_⟩ <;> decide +kernel
def cones148 : List CopyRule := [(4, 119739488), (72, 108270416), (11, 37842997), (19, 87126086), (25, 39927923), (26, 39862643), (35, 37843027), (41, 37834867), (42, 37769587), (49, 39932020), (50, 39866740), (67, 87126116)]
def cases148 : List IsoRule := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert148 : row 7 (138747452,12) (stages 8) := by
  refine ⟨cones148,cases148,?_,?_,?_⟩ <;> decide +kernel
def cones149 : List CopyRule := [(5, 51848768), (17, 51856928), (10, 34027089), (34, 34035249), (20, 51856898), (104, 33912369)]
def cases149 : List IsoRule := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert149 : row 7 (1220876842,12) (stages 8) := by
  refine ⟨cones149,cases149,?_,?_,?_⟩ <;> decide +kernel
def cones150 : List CopyRule := [(18, 74473781), (6, 40919349), (80, 22503460), (66, 34039089), (12, 40919829), (35, 69300310), (52, 23425600), (41, 69431382), (73, 69431397), (97, 69296245)]
def cases150 : List IsoRule := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert150 : row 7 (1086659130,12) (stages 8) := by
  refine ⟨cones150,cases150,?_,?_,?_⟩ <;> decide +kernel
def cones151 : List CopyRule := [(20, 22495330), (6, 40919349), (18, 74473781), (68, 22503490), (80, 22503460), (11, 39874869), (13, 22245414), (25, 22245446), (97, 69296245), (104, 33977649)]
def cases151 : List IsoRule := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert151 : row 7 (147135034,12) (stages 8) := by
  refine ⟨cones151,cases151,?_,?_,?_⟩ <;> decide +kernel
def cones152 : List CopyRule := [(6, 40919349), (20, 22495330), (18, 74473781), (10, 34026849), (12, 58024512), (24, 74474261), (68, 22503490), (66, 34039089), (80, 22503460), (35, 69300310), (37, 51541254), (41, 69431382), (49, 51672326), (73, 69431397), (97, 69296245), (104, 33977649)]
def cases152 : List IsoRule := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert152 : row 7 (1220876858,13) (stages 8) := by
  refine ⟨cones152,cases152,?_,?_,?_⟩ <;> decide +kernel
def cones153 : List CopyRule := [(3, 24530980), (9, 58085412), (6, 24531460), (12, 58085892), (42, 4550966), (52, 51737632), (74, 4546931), (69, 55996452), (98, 4551011), (81, 51733616), (88, 5534561)]
def cases153 : List IsoRule := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert153 : row 7 (1220744730,12) (stages 8) := by
  refine ⟨cones153,cases153,?_,?_,?_⟩ <;> decide +kernel
def cones154 : List CopyRule := [(48, 23547940), (68, 56057922), (7, 55668772), (19, 86077510), (13, 21196837), (26, 5534486), (11, 37777718), (67, 86077540), (81, 86073460), (82, 87056756), (97, 69427317), (98, 4551011)]
def cases154 : List IsoRule := [(46, 2311796282, 1985229328)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert154 : row 7 (147002938,12) (stages 8) := by
  refine ⟨cones154,cases154,?_,?_,?_⟩ <;> decide +kernel
def cones155 : List CopyRule := [(20, 22495330), (68, 22503490), (80, 22503460), (7, 55668772), (25, 22245446), (11, 37777717), (13, 21196838), (49, 102846580), (26, 5652851), (67, 55668836), (97, 69427317), (98, 4616531)]
def cases155 : List IsoRule := [(46, 2311925306, 1985229328)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert155 : row 7 (147131962,12) (stages 8) := by
  refine ⟨cones155,cases155,?_,?_,?_⟩ <;> decide +kernel
def cones156 : List CopyRule := [(4, 119623780), (8, 120607076), (19, 55668806), (67, 55668836), (81, 55664756), (82, 87056756)]
def cases156 : List IsoRule := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert156 : row 7 (1212227130,12) (stages 8) := by
  refine ⟨cones156,cases156,?_,?_,?_⟩ <;> decide +kernel
def cones157 : List CopyRule := [(1, 117854787), (4, 119951427), (8, 121000002), (16, 122048562), (32, 123093042), (64, 124076082)]
def cases157 : List IsoRule := [(2, 12281905786, 1698918928)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert157 : row 7 (1290240062,15) (stages 8) := by
  refine ⟨cones157,cases157,?_,?_,?_⟩ <;> decide +kernel
def cones158 : List CopyRule := [(8, 137827920), (5, 42037349), (6, 41972069), (17, 75591781), (3, 25325669), (18, 75526501), (20, 75526757), (48, 75961696), (97, 40984709), (98, 40919429), (100, 24142469)]
def cases158 : List IsoRule := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert158 : row 8 (12239911024,16) (stages 9) := by
  refine ⟨cones158,cases158,?_,?_,?_⟩ <;> decide +kernel
def cones159 : List CopyRule := [(8, 137827680), (5, 42037349), (6, 41972069), (3, 25325669), (17, 75591781), (18, 75526501), (20, 75526757), (48, 75961696), (97, 40984709), (98, 40919429), (100, 24142469)]
def cases159 : List IsoRule := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert159 : row 8 (12235716720,16) (stages 9) := by
  refine ⟨cones159,cases159,?_,?_,?_⟩ <;> decide +kernel
def cones160 : List CopyRule := [(5, 42037349), (9, 58814565), (6, 41972069), (3, 25325669), (10, 58749285), (12, 58749541), (17, 75591781), (18, 75526501), (20, 75526757), (24, 75527013), (48, 75961696), (97, 40984709), (98, 40919429), (100, 24142469), (104, 24142725)]
def cases160 : List IsoRule := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert160 : row 8 (12109887600,16) (stages 9) := by
  refine ⟨cones160,cases160,?_,?_,?_⟩ <;> decide +kernel
def cones161 : List CopyRule := [(5, 42033269), (9, 58810485), (6, 41967989), (3, 25321589), (10, 58745205), (12, 58745461), (17, 75587701), (18, 75522421), (20, 75522677), (24, 75522933), (48, 75896176), (97, 40984709), (98, 40919429), (100, 24142469), (104, 24142725)]
def cases161 : List IsoRule := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert161 : row 8 (11170363504,16) (stages 9) := by
  refine ⟨cones161,cases161,?_,?_,?_⟩ <;> decide +kernel
def cones162 : List CopyRule := [(16, 138876496), (3, 25325669), (5, 42037349), (6, 41972069), (9, 58814565), (10, 58749285), (12, 58749541), (97, 40984709), (98, 40919429), (100, 24142469), (104, 24142725), (161, 39940229), (162, 39874949), (164, 23097989), (168, 23098245), (193, 22179974), (194, 5403014), (196, 5337734), (200, 5337990)]
def cases162 : List IsoRule := [(224, 67572101344, 31764001296)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert162 : row 8 (12244105328,17) (stages 9) := by
  refine ⟨cones162,cases162,?_,?_,?_⟩ <;> decide +kernel
def cones163 : List CopyRule := [(16, 138810736), (3, 25321589), (5, 42033269), (6, 41967989), (9, 58810485), (10, 58745205), (12, 58745461), (97, 24273029), (98, 7496069), (100, 7430789), (104, 7431045)]
def cases163 : List IsoRule := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert163 : row 8 (10969036912,16) (stages 9) := by
  refine ⟨cones163,cases163,?_,?_,?_⟩ <;> decide +kernel
def cones164 : List CopyRule := [(4, 136713584), (8, 137762160), (16, 138810736), (35, 39944279), (97, 40984709), (98, 40919429), (131, 39944309)]
def cases164 : List IsoRule := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert164 : row 8 (2647537776,16) (stages 9) := by
  refine ⟨cones164,cases164,?_,?_,?_⟩ <;> decide +kernel
def cones165 : List CopyRule := [(3, 25321589), (5, 42033269), (6, 41967989), (9, 58810485), (10, 58745205), (12, 58745461), (17, 75587701), (18, 75522421), (20, 75522677), (24, 75522933), (97, 40984709), (98, 40919429), (100, 24142469), (104, 24142725), (112, 24142981), (161, 39940229), (162, 39874949), (164, 23097989), (168, 23098245), (176, 23098501), (193, 38891654), (194, 38826374), (196, 22049414), (200, 22049670), (208, 22049926)]
def cases165 : List IsoRule := [(224, 60055908576, 31767933456)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert165 : row 8 (11237472368,17) (stages 9) := by
  refine ⟨cones165,cases165,?_,?_,?_⟩ <;> decide +kernel
def cones166 : List CopyRule := [(1, 134686049), (2, 135734624), (4, 136779104), (8, 137827680), (16, 138876256)]
def cases166 : List IsoRule := [(96, 67572101344, 27238085136), (160, 67572101344, 31516275216), (192, 67572101344, 31767933456)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert166 : row 8 (12311214192,18) (stages 9) := by
  refine ⟨cones166,cases166,?_,?_,?_⟩ <;> decide +kernel
def cones167 : List CopyRule := [(16, 138506326), (32, 139554886), (2, 135747136), (4, 136795712), (9, 59203668)]
def cases167 : List IsoRule := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert167 : row 8 (12306886776,16) (stages 9) := by
  refine ⟨cones167,cases167,?_,?_,?_⟩ <;> decide +kernel
def cones168 : List CopyRule := [(19, 103093376), (21, 102048896), (22, 101000321), (35, 103028096), (37, 101983616), (38, 100935041), (49, 39932036), (50, 39866756), (52, 23089796), (67, 86251136), (69, 85206656), (70, 84158081), (81, 38887556), (82, 38822276), (84, 22045316), (97, 37838981), (98, 37773701), (100, 20996741), (56, 23090052), (131, 86251392), (133, 85206912), (134, 84158337), (145, 38891652), (146, 38826372), (148, 22049412), (161, 37843077), (162, 37777797), (164, 21000837), (193, 37843078), (194, 37777798), (196, 21000838), (88, 22045572), (104, 20996997)]
def cases168 : List IsoRule := [(15, 1071544560, 13439104596), (240, 1071544560, 31764001296)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert168 : row 8 (32455800,16) (stages 9) := by
  refine ⟨cones168,cases168,?_,?_,?_⟩ <;> decide +kernel
def cones169 : List CopyRule := [(3, 25325622), (5, 42037302), (6, 41972038), (17, 75591734), (10, 58749254), (12, 58749526), (33, 92368950), (34, 92303686), (20, 75526742), (24, 75592454), (129, 68711984), (130, 50886209), (132, 50886226), (40, 92369670), (48, 92304406)]
def cases169 : List IsoRule := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert169 : row 8 (12239909988,16) (stages 9) := by
  refine ⟨cones169,cases169,?_,?_,?_⟩ <;> decide +kernel
def cones170 : List CopyRule := [(32, 139944002), (64, 140988482), (128, 141971522), (3, 25579586), (9, 59134018), (20, 124272722)]
def cases170 : List IsoRule := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert170 : row 8 (12281905786,16) (stages 9) := by
  refine ⟨cones170,cases170,?_,?_,?_⟩ <;> decide +kernel
def cones171 : List CopyRule := [(24, 41435491), (48, 23613476), (68, 56123458), (192, 4747574), (7, 55672868), (19, 86081606), (13, 21200933), (37, 21450882), (11, 37781814), (14, 4358455), (67, 86081636), (81, 86073476), (97, 69427333), (98, 4555107), (138, 4551043), (145, 56066114), (146, 87191940), (161, 21463122), (162, 4555123), (140, 67338869)]
def cases171 : List IsoRule := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert171 : row 8 (2311796282,16) (stages 9) := by
  refine ⟨cones171,cases171,?_,?_,?_⟩ <;> decide +kernel
def cones172 : List CopyRule := [(20, 22560866), (40, 4739443), (68, 22569026), (80, 22568996), (136, 4747603), (7, 55672868), (25, 119767110), (37, 21450882), (49, 102846596), (67, 119636068), (97, 69427333), (98, 4620627), (13, 21200934), (145, 22511682), (162, 4686163), (193, 21463138)]
def cases172 : List IsoRule := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem cert172 : row 8 (2311925306,16) (stages 9) := by
  refine ⟨cones172,cases172,?_,?_,?_⟩ <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem stage1 : ∀ s ∈ stages 1, row 1 s (stages 2) := by
  intro s hs
  simp only [stages,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl
  · exact cert0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem stage2 : ∀ s ∈ stages 2, row 2 s (stages 3) := by
  intro s hs
  simp only [stages,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl
  · exact cert1
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem stage3 : ∀ s ∈ stages 3, row 3 s (stages 4) := by
  intro s hs
  simp only [stages,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact cert2
  · exact cert3
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem stage4 : ∀ s ∈ stages 4, row 4 s (stages 5) := by
  intro s hs
  simp only [stages,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact cert4
  · exact cert5
  · exact cert6
  · exact cert7
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem stage5 : ∀ s ∈ stages 5, row 5 s (stages 6) := by
  intro s hs
  simp only [stages,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert8
  · exact cert9
  · exact cert10
  · exact cert11
  · exact cert12
  · exact cert13
  · exact cert14
  · exact cert15
  · exact cert16
  · exact cert17
  · exact cert18
  · exact cert19
  · exact cert20
  · exact cert21
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem stage6 : ∀ s ∈ stages 6, row 6 s (stages 7) := by
  intro s hs
  simp only [stages,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert22
  · exact cert23
  · exact cert24
  · exact cert25
  · exact cert26
  · exact cert27
  · exact cert28
  · exact cert29
  · exact cert30
  · exact cert31
  · exact cert32
  · exact cert33
  · exact cert34
  · exact cert35
  · exact cert36
  · exact cert37
  · exact cert38
  · exact cert39
  · exact cert40
  · exact cert41
  · exact cert42
  · exact cert43
  · exact cert44
  · exact cert45
  · exact cert46
  · exact cert47
  · exact cert48
  · exact cert49
  · exact cert50
  · exact cert51
  · exact cert52
  · exact cert53
  · exact cert54
  · exact cert55
  · exact cert56
  · exact cert57
  · exact cert58
  · exact cert59
  · exact cert60
  · exact cert61
  · exact cert62
  · exact cert63
  · exact cert64
  · exact cert65
  · exact cert66
  · exact cert67
  · exact cert68
  · exact cert69
  · exact cert70
  · exact cert71
  · exact cert72
  · exact cert73
  · exact cert74
  · exact cert75
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem stage7 : ∀ s ∈ stages 7, row 7 s (stages 8) := by
  intro s hs
  simp only [stages,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert76
  · exact cert77
  · exact cert78
  · exact cert79
  · exact cert80
  · exact cert81
  · exact cert82
  · exact cert83
  · exact cert84
  · exact cert85
  · exact cert86
  · exact cert87
  · exact cert88
  · exact cert89
  · exact cert90
  · exact cert91
  · exact cert92
  · exact cert93
  · exact cert94
  · exact cert95
  · exact cert96
  · exact cert97
  · exact cert98
  · exact cert99
  · exact cert100
  · exact cert101
  · exact cert102
  · exact cert103
  · exact cert104
  · exact cert105
  · exact cert106
  · exact cert107
  · exact cert108
  · exact cert109
  · exact cert110
  · exact cert111
  · exact cert112
  · exact cert113
  · exact cert114
  · exact cert115
  · exact cert116
  · exact cert117
  · exact cert118
  · exact cert119
  · exact cert120
  · exact cert121
  · exact cert122
  · exact cert123
  · exact cert124
  · exact cert125
  · exact cert126
  · exact cert127
  · exact cert128
  · exact cert129
  · exact cert130
  · exact cert131
  · exact cert132
  · exact cert133
  · exact cert134
  · exact cert135
  · exact cert136
  · exact cert137
  · exact cert138
  · exact cert139
  · exact cert140
  · exact cert141
  · exact cert142
  · exact cert143
  · exact cert144
  · exact cert145
  · exact cert146
  · exact cert147
  · exact cert148
  · exact cert149
  · exact cert150
  · exact cert151
  · exact cert152
  · exact cert153
  · exact cert154
  · exact cert155
  · exact cert156
  · exact cert157
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem stage8 : ∀ s ∈ stages 8, row 8 s (stages 9) := by
  intro s hs
  simp only [stages,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert158
  · exact cert159
  · exact cert160
  · exact cert161
  · exact cert162
  · exact cert163
  · exact cert164
  · exact cert165
  · exact cert166
  · exact cert167
  · exact cert168
  · exact cert169
  · exact cert170
  · exact cert171
  · exact cert172
set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
theorem allRows : ∀ n : Fin 9, 0<n.val → ∀ s ∈ stages n.val, row n.val s (stages (n.val+1)) := by
  intro n h
  fin_cases n
  · exact (by decide : ¬0<0) h |>.elim
  · exact stage1
  · exact stage2
  · exact stage3
  · exact stage4
  · exact stage5
  · exact stage6
  · exact stage7
  · exact stage8
end Astra1182.Nine

/- At order nine, every graph avoiding the seven-vertex core in the complement
has a disconnected original graph. -/
namespace Astra1182.Nine
open SimpleGraph
abbrev V := Fin 9
def target (u v : V) := (2251801971660822 : ℕ).testBit ((min u v).val*9+(max u v).val)
def incl := Fin.castLEEmb (by decide : 7≤9)

theorem active : ∀ u v : V, target u v=true → ∃ i j : Fin 7, incl i=u ∧ incl j=v ∧ core i j=true := by decide
theorem cuts : ∀ s∈stages 9, ∃ c∈[127,63,31], ∃ x y : V, c.testBit x.val ≠ c.testBit y.val ∧
    ∀ i j : V, c.testBit i.val ≠ c.testBit j.val → pair s.1 i.val j.val=true := by decide +kernel

theorem rowNine (G : SimpleGraph V) (conn : G.Connected) (size : G.edgeSet.ncard=16) :
    ∃ m ∈ [2251801971660822], ∃ e : V ↪ V, ∀ i j, G.Adj i j →
      m.testBit ((min (e i) (e j)).val*9+(max (e i) (e j)).val)=false := by
  classical
  have count : G.edgeFinset.card=16 := by
    rwa [←show G.edgeSet.ncard=G.edgeFinset.card from Set.ncard_eq_toFinset_card' _]
  have csize : Gᶜ.edgeFinset.card=20 := by
    have sets : Gᶜ.edgeFinset = (⊤ : SimpleGraph V).edgeFinset \ G.edgeFinset := by
      apply Finset.coe_injective
      simp only [Finset.coe_sdiff,coe_edgeFinset,←edgeSet_sdiff,top_sdiff]
    rw [sets,Finset.card_sdiff_of_subset (edgeFinset_mono le_top),
      card_edgeFinset_top_eq_card_choose_two,Fintype.card_fin,count]
    decide
  obtain hc | ⟨s,hs,_,e,rel⟩ := classify stages (by decide) allRows 8 (by decide) V Gᶜ
    (by simp) (by rw [csize]; decide) (by rw [csize])
  · obtain ⟨f,hf⟩ := hc
    obtain ⟨π,map⟩ := Equiv.Perm.exists_extending_pair incl f incl.injective f.injective
    refine ⟨2251801971660822,by simp,π.symm.toEmbedding,?_⟩
    intro u v huv
    change target (π.symm u) (π.symm v)=false
    apply Bool.eq_false_iff.mpr
    intro bad
    obtain ⟨i,j,ha,hb,hit⟩ := active _ _ bad
    have ui : f i=u := by rw [←map i,ha,π.apply_symm_apply]
    have vj : f j=v := by rw [←map j,hb,π.apply_symm_apply]
    exact (hf i j hit).2 (by simpa [ui,vj] using huv)
  · obtain ⟨cut,_,a,b,apart,cross⟩ := cuts s hs
    let tag (x : V) := cut.testBit (e.symm x).val
    have same {x y} (xy : G.Adj x y) : tag x=tag y := by
      by_contra hn
      have h := (rel (e.symm x) (e.symm y)).2 (cross _ _ hn)
      exact h.2 (by simpa using xy)
    have along {x y : V} (p : G.Walk x y) : tag x=tag y := by
      induction p with
      | nil => rfl
      | cons h _ ih => exact (same h).trans ih
    exact (apart (by simpa [tag] using along (conn.preconnected (e a) (e b)).some)).elim
end Astra1182.Nine

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R1_H1_R1.H2 := Astra1182.Nine.rowNine
