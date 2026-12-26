module
public import FiniteFieldTensorExtrema.Containment

/-! The second affine bound, converted from graph counts to tensor counts. -/

@[expose] public section
namespace FiniteFieldTensorExtrema

def width (q : ℤ) := q*(q+1) - minExtra q

def rise (q : ℤ) := q^3-q-2

def pairLoss (q B : ℤ) := width q * B - (q-1)*rise q

theorem width_pos {q : ℤ} (hq : 2 ≤ q) : 0 < width q ∧ rise q < q * width q := by
  by_cases he : q = 2
  · rw [he]; norm_num [width,rise,minExtra]
  rw [width,minExtra,max_eq_right (by omega),rise]
  constructor <;> nlinarith

theorem pairLoss_pos {q B : ℤ} (hq : 2 ≤ q) (hb : q*(q-1) ≤ B) : 0 < pairLoss q B := by
  obtain ⟨hw,hr⟩ := width_pos hq
  have hu := mul_lt_mul_of_pos_left hr (show 0 < q-1 by omega)
  have hv := mul_le_mul_of_nonneg_left hb hw.le
  unfold pairLoss
  linarith only [hu,hv]

theorem gap_transfer {q B E n t h : ℤ} (hq : 2 ≤ q)
    (hn : n ≤ E - h*B + (t-1)*(q-1))
    (hg : width q * (t-2) ≤ rise q * (h-minExtra q)) :
    let lhs := pairLoss q B * (h-minExtra q)
    let rhs := width q * (pairTarget q B E - n)
    lhs ≤ rhs ∧ (lhs = rhs ↔ n = E - h*B + (t-1)*(q-1) ∧
      width q * (t-2) = rise q * (h-minExtra q)) := by
  have hw := (width_pos hq).1
  have hq' : 0 < q-1 := by omega
  have h₁ := mul_le_mul_of_nonneg_left hn hw.le
  have h₂ := mul_le_mul_of_nonneg_left hg hq'.le
  dsimp only
  unfold pairLoss pairTarget
  refine ⟨by linarith only [h₁,h₂],fun he => ?_,?_⟩
  · constructor
    · apply le_antisymm hn
      apply le_of_mul_le_mul_left _ hw
      linarith only [h₂,he]
    · apply le_antisymm hg
      apply le_of_mul_le_mul_left _ hq'
      linarith only [h₁,he]
  · rintro ⟨rfl,he⟩
    linear_combination (q-1)*he

theorem pair_cases {q B E : ℤ} (hq : 2 ≤ q) :
    (q = 2 → pairTarget q B E = E - 2*B + 1) ∧
    (3 ≤ q → pairTarget q B E = E - (q-1)*(B-1)) := by
  constructor
  · rintro rfl; norm_num [pairTarget,minExtra]; ring
  · intro h
    rw [pairTarget,minExtra,max_eq_right (by omega)]
    ring

theorem pair_below {q B : ℤ} (hq : 2 ≤ q) (hb : q*(q-1) ≤ B) (E : ℤ) :
    pairTarget q B E < E := by
  have hm : 2 ≤ minExtra q := le_max_left _ _
  have hp : q-1 < B := lt_of_lt_of_le (by nlinarith) hb
  unfold pairTarget
  nlinarith

/-- Difference between the first and second affine inequalities. -/
theorem compare_lines {q : ℤ} (hq : 2 ≤ q) (t h : ℤ) :
    let Q := q*(q+1)
    let K := (q^3-q-1)*minExtra q - Q
    0 < K ∧ width q * ((q^3-q-1)*h - Q*(t-1)) =
      Q * (rise q*(h-minExtra q) - width q*(t-2)) + K*(Q-h) := by
  dsimp only
  constructor
  · have hm : 2 ≤ minExtra q := le_max_left _ _
    have hp : q*(q+1) < 2*(q^3-q-1) := by
      nlinarith [mul_nonneg (show 0 ≤ q-2 by omega) (sq_nonneg q)]
    have ht : 0 < q^3-q-1 := by nlinarith
    nlinarith
  · unfold width rise
    ring

theorem integral_form {q t h : ℤ} (hq : 2 ≤ q) (hh : 0 < h) (hu : h ≤ q*(q+1)) :
    q*(q+1)*(t-1) ≤ (q^3-q-1)*h ↔ t ≤ (q-1)*h := by
  have hQ : 0 ≤ q*(q+1) := by positivity
  constructor
  · intro h₁
    by_contra! h₂
    have h₃ := mul_le_mul_of_nonneg_left (show (q-1)*h+1 ≤ t by omega) hQ
    linarith only [h₁,h₃,hh]
  · intro h₁
    linarith only [hu,mul_le_mul_of_nonneg_left h₁ hQ]

end FiniteFieldTensorExtrema
