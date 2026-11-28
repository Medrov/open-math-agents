import Equivalence

/-! Pairs which are the only unordered representation of their sum are forced
in every subfamily that still covers that sum. -/

namespace Astra.Erdos28.ForcedPairs

open Finset AdditiveCombinatorics
open scoped Classical

private noncomputable def pairs (A : Set ℕ) (n : ℕ) : Finset (ℕ × ℕ) :=
  (antidiagonal n).filter fun p => p.1∈A ∧ p.2∈A

private theorem mem_pairs {A : Set ℕ} {n x y : ℕ} :
    (x,y) ∈ pairs A n ↔ x+y=n ∧ x∈A ∧ y∈A := by
  simp only [pairs,mem_filter,HasAntidiagonal.mem_antidiagonal]

private theorem three {A : Set ℕ} {n : ℕ} {p q w : ℕ×ℕ}
    (small : sumRep A n ≤ 2) (hp : p∈pairs A n) (hq : q∈pairs A n) (hw : w∈pairs A n)
    (pq : p≠q) (pw : p≠w) (qw : q≠w) : False := by
  have sub : ({p,q,w} : Finset (ℕ×ℕ)) ⊆ pairs A n := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨hp,hq,hw⟩
  have h := card_le_card sub
  have c : ({p,q,w} : Finset (ℕ×ℕ)).card=3 := by simp [pq,pw,qw]
  have count : sumRep A n = (pairs A n).card := sumRep_def A n
  rw [c,←count] at h
  omega

/-- At a sum with at most two ordered representations, any two
representations have the same unordered pair of summands. -/
theorem same_pair {A : Set ℕ} {n a b x y : ℕ} (small : sumRep A n ≤ 2)
    (ha : a∈A) (hb : b∈A) (hx : x∈A) (hy : y∈A)
    (ab : a+b=n) (xy : x+y=n) : (a,b)=(x,y) ∨ (b,a)=(x,y) := by
  by_contra no
  obtain ⟨h₁,h₂⟩ := not_or.mp no
  have p := mem_pairs.mpr ⟨ab,ha,hb⟩
  have q := mem_pairs.mpr ⟨xy,hx,hy⟩
  by_cases eq : a=b
  · have diff : x≠y := by
      intro same
      apply h₁
      exact Prod.ext (by dsimp; omega) (by dsimp; omega)
    have reverse := (mem_pairs (A := A)).mpr ⟨show y+x=n by omega,hy,hx⟩
    apply three small p q reverse h₁
    · intro swap
      apply h₂
      exact Prod.ext (congrArg Prod.snd swap) (congrArg Prod.fst swap)
    · intro swap
      exact diff (congrArg Prod.fst swap)
  · have reverse := (mem_pairs (A := A)).mpr ⟨show b+a=n by omega,hb,ha⟩
    exact three small p reverse q (fun e => eq (congrArg Prod.fst e)) h₁ h₂

/-- A covering subset contains both endpoints of the unique unordered representation. -/
theorem retained {A B : Set ℕ} {n a b : ℕ} (sub : B⊆A) (small : sumRep A n≤2)
    (ha : a∈A) (hb : b∈A) (ab : a+b=n)
    (represented : ∃ x∈B, ∃ y∈B, x+y=n) : a∈B ∧ b∈B := by
  obtain ⟨x,hx,y,hy,xy⟩ := represented
  rcases same_pair small ha hb (sub hx) (sub hy) ab xy with e | e
  · obtain ⟨rfl,rfl⟩ : a=x ∧ b=y := Prod.mk.inj e
    exact ⟨hx,hy⟩
  · obtain ⟨rfl,rfl⟩ : b=x ∧ a=y := Prod.mk.inj e
    exact ⟨hy,hx⟩

/-- If each member of a family covers a uniquely represented sum, the
intersection of the entire family covers that same sum. -/
theorem intersection_covers {ι : Type*} {A : Set ℕ} {n : ℕ} (B : ι→Set ℕ)
    (sub : ∀ i, B i⊆A) (positive : 0<sumRep A n) (small : sumRep A n≤2)
    (cover : ∀ i, ∃ a∈B i, ∃ b∈B i, a+b=n) :
    ∃ a∈(⋂ i,B i), ∃ b∈(⋂ i,B i), a+b=n := by
  have count : sumRep A n = (pairs A n).card := sumRep_def A n
  have nonempty : (pairs A n).Nonempty := card_pos.mp (count ▸ positive)
  obtain ⟨⟨a,b⟩,mem⟩ := nonempty
  obtain ⟨eq,ha,hb⟩ := mem_pairs.mp mem
  have keep (i : ι) := retained (sub i) small ha hb eq (cover i)
  exact ⟨a,Set.mem_iInter.mpr (fun i => (keep i).1),
    b,Set.mem_iInter.mpr (fun i => (keep i).2),eq⟩

end Astra.Erdos28.ForcedPairs
