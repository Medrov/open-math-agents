import OMAReductions.R_Erdos28_erdos_28_R1_H1_R2_H2_R1

/-!
# Imposing one sparse modulus on a bounded additive basis

Use an unrestricted quotient from the old basis and a remainder in its prefix.
An integer sum has two possible carries. This construction preserves exact
coverage and the prefix, and costs at most a factor `2*g` in a cap `g`.
-/

namespace OMA.Erdos28DigitHandoff

open Finset AdditiveCombinatorics
open scoped Classical

/-- In base `m`, both the remainder and the quotient lie in `A`. -/
def lift (A : Set ℕ) (m : ℕ) : Set ℕ := {x | x%m ∈ A ∧ x/m ∈ A}

private noncomputable def reps (A : Set ℕ) (n : ℕ) : Finset (ℕ × ℕ) :=
  (antidiagonal n).filter (fun p => p.1 ∈ A ∧ p.2 ∈ A)

private theorem mem_reps {A : Set ℕ} {n : ℕ} {p : ℕ × ℕ} :
    p ∈ reps A n ↔ p.1+p.2=n ∧ p.1∈A ∧ p.2∈A := by
  simp only [reps,mem_filter,HasAntidiagonal.mem_antidiagonal]

private theorem rep_card (A : Set ℕ) (n : ℕ) : (reps A n).card = sumRep A n :=
  (sumRep_def A n).symm

theorem prefix_unchanged {A : Set ℕ} (zero : 0 ∈ A) {m x : ℕ} (hx : x < m) :
    x ∈ lift A m ↔ x ∈ A := by
  change x%m ∈ A ∧ x/m ∈ A ↔ x ∈ A
  simp [Nat.mod_eq_of_lt hx, Nat.div_eq_of_lt hx, zero]

theorem exact_cover {A : Set ℕ} (covers : ∀ n, ∃ a ∈ A, ∃ b ∈ A, a+b=n)
    {m : ℕ} (hm : 0 < m) (n : ℕ) :
    ∃ x ∈ lift A m, ∃ y ∈ lift A m, x+y=n := by
  obtain ⟨a,ha,b,hb,er⟩ := covers (n%m)
  obtain ⟨c,hc,d,hd,eq⟩ := covers (n/m)
  have small := Nat.mod_lt n hm
  have member {i j : ℕ} (bound : i < m) (hi : i ∈ A) (hj : j ∈ A) : i+m*j ∈ lift A m := by
    change (i+m*j)%m ∈ A ∧ (i+m*j)/m ∈ A
    simp [Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hm,
      Nat.div_eq_of_lt bound, Nat.mod_eq_of_lt bound, hi, hj]
  refine ⟨a+m*c, member (by omega) ha hc, b+m*d, member (by omega) hb hd, ?_⟩
  calc
    (a+m*c)+(b+m*d) = (a+b)+m*(c+d) := by ring
    _ = n := by rw [er,eq,Nat.mod_add_div]

private def joinPairs (m : ℕ) (p : (ℕ × ℕ) × (ℕ × ℕ)) : ℕ × ℕ :=
  (p.1.1+m*p.2.1, p.1.2+m*p.2.2)

/-- The two possible carries each contribute at most `g^2` ordered pairs. -/
theorem lift_cap {A : Set ℕ} {g m : ℕ} (hm : 0 < m) (cap : ∀ n, sumRep A n ≤ g) (n : ℕ) :
    sumRep (lift A m) n ≤ 2*g^2 := by
  classical
  let piece (r q : ℕ) := (reps A r ×ˢ reps A q).image (joinPairs m)
  have size (r q : ℕ) : (piece r q).card ≤ g^2 := by
    calc
      _ ≤ (reps A r ×ˢ reps A q).card := card_image_le
      _ ≤ g^2 := by rw [card_product,rep_card,rep_card,pow_two]; exact Nat.mul_le_mul (cap _) (cap _)
  have sub : reps (lift A m) n ⊆ piece (n%m) (n/m) ∪ piece (n%m+m) (n/m-1) := by
    rintro ⟨x,y⟩ h
    obtain ⟨hs,hx,hy⟩ := mem_reps.mp h
    change x%m ∈ A ∧ x/m ∈ A at hx
    change y%m ∈ A ∧ y/m ∈ A at hy
    change x+y=n at hs
    let s := x%m+y%m
    let q := x/m+y/m
    have decomposition : s+m*q=n := by
      dsimp [s,q]
      rw [Nat.mul_add]
      have h₁ := Nat.mod_add_div x m
      have h₂ := Nat.mod_add_div y m
      omega
    have residue : s%m=n%m := by rw [← decomposition,Nat.add_mul_mod_self_left]
    have quotient : s/m+q=n/m := by rw [← decomposition,Nat.add_mul_div_left _ _ hm]
    have sm : s<2*m := by
      have h₁ := Nat.mod_lt x hm
      have h₂ := Nat.mod_lt y hm
      dsimp [s]
      omega
    have carry : s/m < 2 := (Nat.div_lt_iff_lt_mul hm).mpr sm
    have recover := Nat.mod_add_div s m
    rw [residue] at recover
    have which (r t : ℕ) (er : s=r) (et : q=t) : (x,y) ∈ piece r t := by
      apply mem_image.mpr
      exact ⟨((x%m,y%m),(x/m,y/m)), mem_product.mpr
        ⟨mem_reps.mpr ⟨er,hx.1,hy.1⟩,mem_reps.mpr ⟨et,hx.2,hy.2⟩⟩,
        Prod.ext (Nat.mod_add_div x m) (Nat.mod_add_div y m)⟩
    have cases' (k : ℕ) (bound : k < 2) : k = 0 ∨ k = 1 := by omega
    rcases cases' _ carry with h₀ | h₁
    · simp only [h₀,Nat.mul_zero,Nat.add_zero,Nat.zero_add] at recover quotient
      exact mem_union_left _ (which _ _ recover.symm quotient)
    · simp only [h₁,Nat.mul_one] at recover quotient
      have subtractOne (a b : ℕ) (e : 1+a=b) : a=b-1 := by omega
      exact mem_union_right _ (which _ _ recover.symm (subtractOne _ _ quotient))
  rw [← rep_card]
  exact (card_le_card sub).trans ((card_union_le ..).trans (by
    have a := size (n%m) (n/m)
    have b := size (n%m+m) (n/m-1)
    omega))

end OMA.Erdos28DigitHandoff

theorem OMA.solution : OMA.R_Erdos28_erdos_28_R1_H1_R2_H2_R1.H1 := by
  intro A g m hm cover cap
  exact ⟨OMA.Erdos28DigitHandoff.exact_cover cover hm,
    OMA.Erdos28DigitHandoff.lift_cap hm cap⟩
