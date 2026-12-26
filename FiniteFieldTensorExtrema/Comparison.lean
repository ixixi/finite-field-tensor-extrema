module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Arithmetic of the two candidate sizes, with no field hypothesis. -/

@[expose] public section

namespace FiniteFieldTensorExtrema

/-- Size for one projective class. The final argument is the total excess
of the other factor sizes over the sizes of their distinguished lines. -/
def size (q : ℤ) (s t : ℕ) (B : ℤ) : ℤ :=
  (q + 1) * (q^s + q^t) - q^2 * (q + 1) - 1 + q * (q+1) * B

theorem size_mod (q : ℤ) {s t : ℕ} (hs : 0 < s) (ht : 0 < t) (B : ℤ) :
    size q s t B ≡ -1 [ZMOD q] := by
  rw [Int.modEq_iff_dvd]
  obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  obtain ⟨v, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  refine ⟨-(q+1) * (q^u + q^v - q + B), ?_⟩
  unfold size
  rw [pow_succ q u, pow_succ q v]
  ring

theorem linear_mod (q : ℤ) {m : ℕ} (hm : 0 < m) :
    q^(2*m) ≡ 0 [ZMOD q] := by
  exact Int.modEq_zero_iff_dvd.mpr (dvd_pow_self q (by omega))

theorem no_tie {q : ℤ} (hq : 2 ≤ q) {s t m : ℕ} (hs : 0 < s) (ht : 0 < t)
    (hm : 0 < m) (B : ℤ) : size q s t B ≠ q^(2*m) := by
  intro he
  have h := size_mod q hs ht B
  rw [he] at h
  have h1 := Int.modEq_iff_dvd.mp (h.symm.trans (linear_mod q hm))
  norm_num at h1
  exact absurd (Int.le_of_dvd (by decide : (0:ℤ) < 1) h1) (by omega)

/-- Size when the total excess over *all* distinguished lines is given. -/
def pairSize (q A : ℤ) (s t : ℕ) : ℤ :=
  size q s t (A - (q^s-q) - (q^t-q))

theorem pair_loss (q A : ℤ) (s t u v : ℕ) :
    pairSize q A s t - pairSize q A u v =
      (q^2 - 1) * ((q^u - q^s) + (q^v - q^t)) := by
  unfold pairSize size
  ring

theorem pair_optimal {q : ℤ} (hq : 2 ≤ q) (A : ℤ)
    {s t u v : ℕ} (hs : s ≤ u) (ht : t ≤ v) :
    pairSize q A u v ≤ pairSize q A s t ∧
      (pairSize q A u v = pairSize q A s t ↔ u = s ∧ v = t) := by
  have hs' := pow_right_strictMono₀ (show 1 < q by omega)
  have hsu : q^s ≤ q^u := hs'.monotone hs
  have htv : q^t ≤ q^v := hs'.monotone ht
  have hpos : 0 < q^2 - 1 := by nlinarith
  have h := pair_loss q A s t u v
  have hnn := mul_nonneg hpos.le (add_nonneg (sub_nonneg.mpr hsu) (sub_nonneg.mpr htv))
  refine ⟨by omega, ?_⟩
  constructor
  · intro he
    have hz : (q^u - q^s) + (q^v - q^t) = 0 :=
      (mul_eq_zero.mp (by rw [← h, he, sub_self] :
        (q^2 - 1) * ((q^u - q^s) + (q^v - q^t)) = 0)).resolve_left hpos.ne'
    exact ⟨hs'.injective (by omega), hs'.injective (by omega)⟩
  · rintro ⟨rfl, rfl⟩
    rfl

end FiniteFieldTensorExtrema
