module

public import FiniteFieldTensorExtrema.Graph
public import Mathlib.Data.Fintype.Option
public import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.LinearCombination

/-! Forbidden pairs on two projective lines. -/

public section

namespace FiniteFieldTensorExtrema.PLine

variable {F : Type*} [Field F]

/-- First homogeneous coordinate, with infinity represented by `none`. -/
@[expose] def x0 : Option F → F
  | none => 0
  | some _ => 1

/-- Second homogeneous coordinate. -/
@[expose] def x1 : Option F → F
  | none => 1
  | some t => t

private def num (b d : F) (u : Option F) := b * x1 u - d * x0 u
private def den (a c : F) (u : Option F) := a * x1 u - c * x0 u

private theorem pair_ne (a b c d : F) (h : a*d - b*c ≠ 0) (u : Option F) :
    num b d u ≠ 0 ∨ den a c u ≠ 0 := by
  by_contra! hn
  obtain ⟨h₁, h₂⟩ := hn
  apply h
  cases u with
  | none =>
    simp only [num, den, x0, x1, mul_zero, mul_one, sub_zero] at h₁ h₂
    simp [h₁, h₂]
  | some u =>
    simp only [num, den, x0, x1, mul_one] at h₁ h₂
    linear_combination b * h₂ - a * h₁

private theorem line_point (s t : F) (hne : s ≠ 0 ∨ t ≠ 0) :
    ∃ v : Option F, ∀ w : Option F, v = w ↔ s * x0 w = t * x1 w := by
  by_cases ht : t = 0
  · have hs := hne.resolve_right (not_not.mpr ht)
    refine ⟨none, fun w => ?_⟩
    cases w <;> simp [x0, x1, ht, hs]
  · refine ⟨some (s / t), fun w => ?_⟩
    cases w with
    | none => simp [x0, x1, Ne.symm ht]
    | some v =>
      simp only [x0, x1, mul_one, Option.some.injEq]
      rw [eq_comm, eq_div_iff ht, mul_comm v, eq_comm]

private noncomputable def value (a b c d : F) (h : a*d - b*c ≠ 0) (u : Option F) :=
  (line_point _ _ (pair_ne a b c d h u)).choose

private theorem value_iff (a b c d : F) (h : a*d - b*c ≠ 0) (u v : Option F) :
    value a b c d h u = v ↔ num b d u * x0 v = den a c u * x1 v :=
  (line_point _ _ (pair_ne a b c d h u)).choose_spec v

private theorem swap_iff (a b c d : F) (h : a*d - b*c ≠ 0)
    (ht : a*d - c*b ≠ 0) (u v : Option F) :
    value a b c d h u = v ↔ value a c b d ht v = u := by
  rw [value_iff, value_iff]
  unfold num den
  constructor <;> intro he <;> linear_combination he

/-- The transformation taking the first direction to its unique forbidden partner. -/
noncomputable def proj (a b c d : F) (h : a*d - b*c ≠ 0) : Option F ≃ Option F :=
  let ht : a*d - c*b ≠ 0 := by rw [mul_comm c]; exact h
  { toFun := value a b c d h
    invFun := value a c b d ht
    left_inv := fun u => (swap_iff a b c d h ht u _).mp rfl
    right_inv := fun v => (swap_iff a b c d h ht _ v).mpr rfl }

/-- Homogeneous incidence criterion, also valid when one or both inputs are infinite. -/
theorem proj_iff (a b c d : F) (h : a*d - b*c ≠ 0) (u v : Option F) :
    proj a b c d h u = v ↔
      d*x0 u*x0 v - b*x1 u*x0 v - c*x0 u*x1 v + a*x1 u*x1 v = 0 := by
  change value a b c d h u = v ↔ _
  rw [value_iff]
  unfold num den
  constructor <;> intro he <;> linear_combination -he

private theorem same_iff (a b c d e f g k : F) (h : a*d - b*c ≠ 0)
    (h' : e*k - f*g ≠ 0) (u : Option F) :
    proj a b c d h u = proj e f g k h' u ↔
    num b d u * den e g u - num f k u * den a c u = 0 := by
  let v := value e f g k h' u
  have hv : num f k u * x0 v = den e g u * x1 v :=
    (value_iff e f g k h' u v).mp rfl
  change value a b c d h u = v ↔ _
  rw [value_iff]
  constructor
  · intro hu
    clear_value v
    cases v with
    | none =>
      simp only [x0, x1, mul_zero, mul_one] at hu hv
      rw [← hu, ← hv]; ring
    | some v =>
      simp only [x0, x1, mul_one] at hu hv
      rw [hu, hv]; ring
  · intro he
    rcases pair_ne e f g k h' u with ht | ht
    · apply mul_left_cancel₀ ht
      linear_combination num b d u * hv + x1 v * he
    · apply mul_left_cancel₀ ht
      linear_combination den a c u * hv + x0 v * he

private def wedge (u v : Option F) := x0 u * x1 v - x1 u * x0 v

private theorem wedge_ne {u v : Option F} (h : u ≠ v) : wedge u v ≠ 0 := by
  cases u <;> cases v <;> simp_all [wedge, x0, x1, sub_eq_zero, ne_comm]

private def quad (A B C : F) (u : Option F) :=
  A * x0 u ^ 2 + B * x0 u * x1 u + C * x1 u ^ 2

private theorem interp (A B C : F) (u v w : Option F)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hu : quad A B C u = 0) (hv : quad A B C v = 0) (hw : quad A B C w = 0) (z : Option F) :
    quad A B C z = 0 := by
  apply (mul_eq_zero.mp (show wedge u v * wedge u w * wedge v w * quad A B C z = 0 from ?_)).resolve_left
    (mul_ne_zero (mul_ne_zero (wedge_ne huv) (wedge_ne huw)) (wedge_ne hvw))
  calc
    _ = wedge v w * wedge z v * wedge z w * quad A B C u -
        wedge u w * wedge z u * wedge z w * quad A B C v +
        wedge u v * wedge z u * wedge z v * quad A B C w := by
          unfold wedge quad
          ring
    _ = 0 := by rw [hu, hv, hw]; ring

/-- The agreement polynomial is a homogeneous quadratic, so three agreements
force equality on the whole projective line over any field. -/
theorem proj_ext (a b c d e f g k : F) (h : a*d - b*c ≠ 0) (h' : e*k - f*g ≠ 0)
    {u v w : Option F} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hu : proj a b c d h u = proj e f g k h' u)
    (hv : proj a b c d h v = proj e f g k h' v)
    (hw : proj a b c d h w = proj e f g k h' w) :
    proj a b c d h = proj e f g k h' := by
  have ha (z : Option F) :
      proj a b c d h z = proj e f g k h' z ↔
      quad (d*g-k*c) (k*a+f*c-b*g-d*e) (b*e-f*a) z = 0 := by
    rw [same_iff]
    unfold quad num den
    constructor <;> intro he <;> linear_combination he
  ext z : 1
  exact (ha z).mpr (interp _ _ _ u v w huv huw hvw
    ((ha u).mp hu) ((ha v).mp hv) ((ha w).mp hw) z)

/-- Counting distinct forbidden graphs counts matrices modulo nonzero scalars. -/
theorem proj_eq_iff (a b c d e f g k : F) (h : a*d - b*c ≠ 0) (h' : e*k - f*g ≠ 0) :
    proj a b c d h = proj e f g k h' ↔
    ∃ t : F, t ≠ 0 ∧ e = t*a ∧ f = t*b ∧ g = t*c ∧ k = t*d := by
  constructor
  · intro he
    have hm (u : Option F) := (same_iff a b c d e f g k h h' u).mp
      (congrArg (fun j : Option F ≃ Option F => j u) he)
    have h₀ := hm (some 0)
    have h₁ := hm (some 1)
    have h₂ := hm none
    simp only [num, den, x0, x1, mul_one, mul_zero, sub_zero, zero_sub] at h₀ h₁ h₂
    let t := (d*e - f*c) / (a*d - b*c)
    have ht : t * (a*d - b*c) = d*e - f*c := div_mul_cancel₀ _ h
    have he' : e = t*a := by
      apply mul_right_cancel₀ h
      linear_combination -a * ht - c * h₂
    have hf' : f = t*b := by
      apply mul_right_cancel₀ h
      linear_combination -b * ht - d * h₂
    have hg' : g = t*c := by
      apply mul_right_cancel₀ h
      linear_combination -c * ht + (a-c) * h₀ + c * h₁ - c * h₂
    have hk' : k = t*d := by
      apply mul_right_cancel₀ h
      linear_combination -d * ht + (b-d) * h₀ + d * h₁ - d * h₂
    refine ⟨t, ?_, he', hf', hg', hk'⟩
    intro hz
    exact h' (by rw [he', hf', hz]; ring)
  · rintro ⟨t, _, rfl, rfl, rfl, rfl⟩
    ext u : 1
    rw [same_iff]
    unfold num den
    ring

/-- Projective transformations satisfy the hypothesis of the graph bound. -/
theorem threeDetermined [Fintype F] [DecidableEq F] {G : Finset (Option F ≃ Option F)}
    (hg : ∀ g ∈ G, ∃ a b c d : F, ∃ h : a*d - b*c ≠ 0, g = proj a b c d h) :
    ThreeDetermined G := by
  intro g hg' f hf hne
  obtain ⟨a,b,c,d,h,rfl⟩ := hg g hg'
  obtain ⟨e,f,g,k,h',rfl⟩ := hg f hf
  by_contra! hlt
  obtain ⟨u,hu,v,hv,w,hw,huv,huw,hvw⟩ := Finset.two_lt_card.mp hlt
  apply hne
  exact proj_ext a b c d e f g k h h' huv huw hvw (Finset.mem_filter.mp hu).2
    (Finset.mem_filter.mp hv).2 (Finset.mem_filter.mp hw).2

end FiniteFieldTensorExtrema.PLine
