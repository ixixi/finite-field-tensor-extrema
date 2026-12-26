module
public import FiniteFieldTensorExtrema.Basic

/-! Pure tensors on the remaining axes and a one-coordinate cut. -/

@[expose] public section
namespace FiniteFieldTensorExtrema

variable {F I : Type} {U : I → Type} [Field F]

noncomputable section
open scoped Classical

def delta (z : Grid U) : F := if z = z0 then 1 else 0

@[simp] theorem delta_base : delta (z0 : Grid U) = (1 : F) := ite_eq_left rfl
theorem delta_off {z : Grid U} (hz : z ≠ z0) : delta z = (0 : F) := ite_eq_right hz

theorem pure_delta [Fintype I] : Pure (delta : Grid U → F) := by
  refine ⟨fun _ t => if t = none then 1 else 0, fun z => ?_⟩
  by_cases hz : z = z0
  · subst z; simp [z0, delta]
  · rw [delta_off hz]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)).symm

def pin (i : I) (a : Option (U i)) : Grid U := Function.update z0 i a

@[simp] theorem pin_none (i : I) : pin (U := U) i none = z0 := by
  change Function.update (z0 : Grid U) i (z0 i) = _
  exact Function.update_eq_self _ _

@[simp] theorem pin_eq (i : I) (t : Option (U i)) : pin i t i = t :=
  Function.update_self _ _ _

theorem pin_ne {i j : I} (h : j ≠ i) (t : Option (U i)) : pin i t j = none :=
  Function.update_of_ne h _ _

theorem pin_off (i : I) (t : U i) : pin i (some t) ≠ z0 :=
  fun h => by simpa [z0] using congrFun h i

def wire (i : I) (v : Option (U i) → F) (z : Grid U) : F :=
  if z = pin i (z i) then v (z i) else 0

@[simp] theorem wire_pin (i : I) (v : Option (U i) → F) (a : Option (U i)) :
    wire i v (pin i a) = v a := by simp [wire]
@[simp] theorem wire_base (i : I) (v : Option (U i) → F) :
    wire i v z0 = v none := by simp [wire, show (z0 : Grid U) i = none from rfl]

theorem wire_other {i j : I} (h : j ≠ i) (v : Option (U i) → F) (t : U j) :
    wire i v (pin j (some t)) = 0 := by
  rw [wire, pin_ne (Ne.symm h), pin_none, ite_eq_right (pin_off j t)]

theorem pure_wire [Fintype I] (i : I) (v : Option (U i) → F) : Pure (wire i v) := by
  let a : ∀ j, Option (U j) → F :=
    Function.update (fun _ t => if t = none then 1 else 0) i v
  refine ⟨a, fun z => ?_⟩
  by_cases hz : z = pin i (z i)
  · rw [wire, ite_eq_left hz, Finset.prod_eq_single i]
    · simp [a]
    · intro j _ h
      have : z j = none := (congrFun hz j).trans (pin_ne h _)
      simp [a, Function.update_of_ne h, this]
    · simp
  · rw [wire, ite_eq_right hz]
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hz
    have h : j ≠ i := by rintro rfl; simp at hj
    rw [pin_ne h] at hj
    exact (Finset.prod_eq_zero (Finset.mem_univ j) (by
      simp [a, Function.update_of_ne h, hj])).symm

end
end FiniteFieldTensorExtrema
