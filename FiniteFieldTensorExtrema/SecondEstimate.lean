module
public import FiniteFieldTensorExtrema.SecondColumns

/-! Integer estimates for the line joining the two extremal sizes among
families with at least two members. -/

public section
namespace FiniteFieldTensorExtrema.Second

variable {q t h a b c : ℤ}

/-- After clearing the denominator, the slope lies strictly between q−1 and q. -/
theorem slope_window (hq : 3 ≤ q) :
    (q^2+1)*(q-1) < q^3-q-2 ∧ q^3-q-2 < (q^2+1)*q := by
  constructor <;> nlinarith

/-- If the second smallest column has size one or two, a slope of q−1 suffices. -/
theorem small_columns (hq : 3 ≤ q) (ht : 2 ≤ t) (ha : 1 ≤ a) (hab : a ≤ b)
    (hbc : b ≤ c) (hb : b ≤ 2) (hh : a+b+(q-1)*c ≤ q+1+h)
    (hpair : t ≤ (q-1)*(a*b)) (htr : t ≤ a*b*c)
    (hfour : q = 3 → a = 2 → b = 2 → c = 2 → t ≤ 6) :
    q-1 ≤ h ∧ t-2 ≤ (q-1)*(h-(q-1)) := by
  have hq' : 2 ≤ q-1 := by omega
  rcases (show b = 1 ∨ b = 2 by omega) with rfl | rfl
  · have ha' : a = 1 := by omega
    rw [ha',one_mul,one_mul] at htr
    have h₁ : (q-1)*(t-2) ≤ h-(q-1) := by
      linarith only [ha',hh,mul_le_mul_of_nonneg_left htr (by omega : 0 ≤ q-1)]
    have h₂ : t-2 ≤ h-(q-1) :=
      (le_mul_of_one_le_left (by omega : 0 ≤ t-2) (by omega : 1 ≤ q-1)).trans h₁
    exact ⟨by omega,h₂.trans (le_mul_of_one_le_left (by omega) (by omega))⟩
  have ha' : a ≤ h-(q-1) := by
    linarith only [hh,mul_le_mul_of_nonneg_left hbc (by omega : 0 ≤ q-1)]
  refine ⟨by omega,?_⟩
  by_cases hc : c = 2
  · have hm : t-2 ≤ (q-1)*a := by
      rw [hc] at htr
      by_cases hq₃ : q = 3
      · have hf := hfour hq₃
        rw [hq₃]
        rcases (show a = 1 ∨ a = 2 by omega) with ha₀ | ha₀
        · omega
        · have := hf ha₀ rfl hc; omega
      · have hle := mul_le_mul_of_nonneg_right (by omega : 3 ≤ q-1) (by omega : 0 ≤ a)
        linarith
    exact hm.trans (mul_le_mul_of_nonneg_left ha' (by omega))
  have hlarge : 2*a ≤ h-(q-1) := by
    have hle := mul_le_mul_of_nonneg_left (show 3 ≤ c by omega) (by omega : 0 ≤ q-1)
    linarith
  linarith only [hpair,mul_le_mul_of_nonneg_left hlarge (by omega : 0 ≤ q-1)]

theorem sparse (hq : 3 ≤ q) (ht : 2 ≤ t) (ha : 1 ≤ a) (hab : a ≤ b)
    (hbc : b ≤ c) (hb : b ≤ 2) (hh : a+b+(q-1)*c ≤ q+1+h)
    (hpair : t ≤ (q-1)*(a*b)) (htr : t ≤ a*b*c)
    (hfour : q = 3 → a = 2 → b = 2 → c = 2 → t ≤ 6) :
    (q^2+1)*(t-2) ≤ (q^3-q-2)*(h-(q-1)) ∧
    ((q^2+1)*(t-2) = (q^3-q-2)*(h-(q-1)) → h = q-1 ∧ t = 2) := by
  obtain ⟨hmin,hle⟩ := small_columns hq ht ha hab hbc hb hh hpair htr hfour
  rcases hmin.eq_or_lt with he | hlt
  · have ht' : t = 2 := by rw [← he,sub_self,mul_zero] at hle; omega
    simp [← he,ht']
  have hs : (q^2+1)*(t-2) < (q^3-q-2)*(h-(q-1)) := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle (by nlinarith : 0 ≤ q^2+1))
    rw [← mul_assoc]
    exact mul_lt_mul_of_pos_right (slope_window hq).1 (sub_pos.mpr hlt)
  exact ⟨hs.le,fun he => (hs.ne he).elim⟩

/-- The gap obtained by substituting the two-column count and the area bound. -/
theorem gap_identity (q t h a b : ℤ) :
    let D := q^2+1
    let T := q^3-q-2
    T*(h-(q-1)) - D*(t-2) =
      T*(h-(q-1)-(a+q*(b-2))) + D*((q-1)*(a*b+q+1-a-b)-t) +
      (b-a)*(D*(q-1)*(b-1)-T) + (q+1-b)*(D*(q-1)*(b-3)+4*q) := by
  dsimp only
  ring

/-- For second smallest size at least three, equality forces every column to be full. -/
theorem dense (hq : 3 ≤ q) (hab : a ≤ b) (hbc : b ≤ c)
    (hb : 3 ≤ b) (hbq : b ≤ q+1) (hh : a+b+(q-1)*c ≤ q+1+h)
    (hp : t ≤ (q-1)*(a*b+q+1-a-b)) :
    (q^2+1)*(t-2) ≤ (q^3-q-2)*(h-(q-1)) ∧
    ((q^2+1)*(t-2) = (q^3-q-2)*(h-(q-1)) → h = q*(q+1) ∧ t = q^3-q) := by
  let D := q^2+1
  let T := q^3-q-2
  have hD : 0 < D := by unfold D; nlinarith
  obtain ⟨hlo,hhi⟩ := slope_window hq
  have hT : 0 < T := lt_trans (mul_pos hD (by omega : 0 < q-1)) hlo
  have h₁ : 0 < D*(q-1)*(b-1)-T := by
    apply sub_pos.mpr
    rw [mul_assoc]
    exact hhi.trans_le (mul_le_mul_of_nonneg_left (by nlinarith : q ≤ (q-1)*(b-1)) hD.le)
  have h₂ : 0 < D*(q-1)*(b-3)+4*q :=
    add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg hD.le (by omega)) (by omega)) (by omega)
  have hu : 0 ≤ h-(q-1)-(a+q*(b-2)) := by
    linarith only [hh,mul_le_mul_of_nonneg_left hbc (by omega : 0 ≤ q-1)]
  have ha := mul_nonneg hT.le hu
  have he := mul_nonneg hD.le (sub_nonneg.mpr hp)
  have hf := mul_nonneg (sub_nonneg.mpr hab) h₁.le
  have hg := mul_nonneg (sub_nonneg.mpr hbq) h₂.le
  have hid : T*(h-(q-1)) - D*(t-2) =
      T*(h-(q-1)-(a+q*(b-2))) + D*((q-1)*(a*b+q+1-a-b)-t) +
      (b-a)*(D*(q-1)*(b-1)-T) + (q+1-b)*(D*(q-1)*(b-3)+4*q) :=
    gap_identity q t h a b
  change D*(t-2) ≤ T*(h-(q-1)) ∧ (D*(t-2) = T*(h-(q-1)) → _)
  refine ⟨sub_nonneg.mp (hid.symm ▸ add_nonneg (add_nonneg (add_nonneg ha he) hf) hg),?_⟩
  intro hlt
  have eq₁ : (b-a)*(D*(q-1)*(b-1)-T) = 0 := by linarith only [ha,he,hf,hg,hid,hlt]
  have eq₂ : (q+1-b)*(D*(q-1)*(b-3)+4*q) = 0 := by linarith only [ha,he,hf,hg,hid,hlt]
  have eq₃ : T*(h-(q-1)-(a+q*(b-2))) = 0 := by linarith only [ha,he,hf,hg,hid,hlt]
  have e₁ := sub_eq_zero.mp ((mul_eq_zero.mp eq₁).resolve_right h₁.ne')
  have e₂ := sub_eq_zero.mp ((mul_eq_zero.mp eq₂).resolve_right h₂.ne')
  have e₃ := sub_eq_zero.mp ((mul_eq_zero.mp eq₃).resolve_left hT.ne')
  have eh : h = q*(q+1) := by rw [←e₁,←e₂] at e₃; linarith
  refine ⟨eh,?_⟩
  apply mul_left_cancel₀ hD.ne'
  rw [mul_sub] at hlt
  rw [eh] at hlt
  unfold T D at *
  linarith only [hlt]

end FiniteFieldTensorExtrema.Second
