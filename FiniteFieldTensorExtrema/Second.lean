module
public import FiniteFieldTensorExtrema.SecondEstimate

/-! The sharp line for at least two graphs on q+1 symbols, with q at least three. -/

public section
namespace FiniteFieldTensorExtrema

open Finset Second

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {G : Finset (I ≃ J)} {q h : ℕ}

/-- The two endpoints are the only equality cases. The subtractions in the
    inequality take place in the integers. -/
theorem second_line (hq : 3 ≤ q) (hi : Fintype.card I = q+1) (hj : Fintype.card J = q+1)
    (ht : 2 ≤ G.card) (hd : ThreeDetermined G) (hcard : (graphUnion G).card = q+1+h) :
    let l := ((q:ℤ)^2+1)*((G.card:ℤ)-2)
    let r := ((q:ℤ)^3-q-2)*((h:ℤ)-(q-1:ℤ))
    l ≤ r ∧ (l = r ↔ (h = q-1 ∧ G.card = 2) ∨ (h = q*(q+1) ∧ G.card = q^3-q)) := by
  obtain ⟨x,y,z,hxy,hxz,hyz,hab,hbc,harea⟩ := least_three hq hi hcard
  let a : ℤ := (values G x).card
  let b : ℤ := (values G y).card
  let c : ℤ := (values G z).card
  let j : ℤ := (values G x ∩ values G y).card
  have ha : 1 ≤ a := by
    have hn := values_pos (G := G) (card_pos.mp (by omega)) x
    omega
  have hab' : a ≤ b := Int.ofNat_le.mpr hab
  have hbc' : b ≤ c := Int.ofNat_le.mpr hbc
  have hbq : b ≤ (q:ℤ)+1 := by
    have := card_le_univ (values G y)
    omega
  have hq' : 3 ≤ (q:ℤ) := by omega
  have ht' : 2 ≤ (G.card:ℤ) := by omega
  have hh : a+b+((q:ℤ)-1)*c ≤ q+1+(h:ℤ) := by
    have h' := Int.ofNat_le.mpr harea
    push_cast [Int.ofNat_sub (show 1 ≤ q by omega)] at h'
    exact h'
  have hp : (G.card:ℤ) + ((q:ℤ)-1)*j ≤ ((q:ℤ)-1)*(a*b) := by
    have h' := Int.ofNat_le.mpr (pair_count (by omega) hi hj hd hxy)
    push_cast [Int.ofNat_sub (show 1 ≤ q by omega)] at h'
    exact h'
  have eq₁ : (h:ℤ) = (q:ℤ)-1 ↔ h = q-1 := by omega
  have eq₂ : (h:ℤ) = (q:ℤ)*(q+1) ↔ h = q*(q+1) := by norm_cast
  have eq₃ : (G.card:ℤ) = (q:ℤ)^3-q ↔ G.card = q^3-q := by
    have hn : q ≤ q^3 := by
      simpa using Nat.pow_le_pow_right (by omega : 0 < q) (show 1 ≤ 3 by decide)
    rw [← Int.ofNat_inj,Int.ofNat_sub hn,Nat.cast_pow]
  dsimp only
  rw [← eq₁,← eq₂,← eq₃,← Int.ofNat_inj (m := G.card) (n := 2)]
  push_cast
  have back :
      ((h:ℤ) = (q:ℤ)-1 ∧ (G.card:ℤ) = 2) ∨
      ((h:ℤ) = (q:ℤ)*(q+1) ∧ (G.card:ℤ) = (q:ℤ)^3-q) →
      ((q:ℤ)^2+1)*((G.card:ℤ)-2) = ((q:ℤ)^3-q-2)*((h:ℤ)-(q-1:ℤ)) := by
    rintro (⟨eh,et⟩|⟨eh,et⟩) <;> rw [eh,et] <;> ring
  by_cases hb : b ≤ 2
  · have hp' : (G.card:ℤ) ≤ ((q:ℤ)-1)*(a*b) := by
      have hj₀ : 0 ≤ j := Int.natCast_nonneg _
      linarith only [hp,mul_nonneg (by omega : 0 ≤ (q:ℤ)-1) hj₀]
    have htr : (G.card:ℤ) ≤ a*b*c := by
      have h' := Int.ofNat_le.mpr (triple_count hd hxy hxz hyz)
      push_cast at h'
      exact h'
    have hf : (q:ℤ) = 3 → a = 2 → b = 2 → c = 2 → (G.card:ℤ) ≤ 6 := by
      intro hq₃ h₁ h₂ h₃
      exact Int.ofNat_le.mpr (four_symbols (by omega) (by omega) hd hxy hxz hyz
        (by omega) (by omega) (by omega))
    obtain ⟨hle,he⟩ := sparse hq' ht' ha hab' hbc' hb hh hp' htr hf
    exact ⟨hle,fun h => .inl (he h),back⟩
  have hj' : a+b ≤ (q:ℤ)+1+j := by
    have := card_union_add_card_inter (values G x) (values G y)
    have := card_le_univ (values G x ∪ values G y)
    omega
  have hp' : (G.card:ℤ) ≤ ((q:ℤ)-1)*(a*b+q+1-a-b) := by
    linarith only [hp,mul_le_mul_of_nonneg_left hj' (by omega : 0 ≤ (q:ℤ)-1)]
  obtain ⟨hle,he⟩ := dense hq' hab' hbc' (by omega) hbq hh hp'
  exact ⟨hle,fun h => .inr (he h),back⟩

end FiniteFieldTensorExtrema
