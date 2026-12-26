module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Positivity
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Int.ModEq

/-! Two coordinates are distinguished on each of the first two axes.
The remaining axes have one distinguished coordinate apiece. -/

@[expose] public section
namespace FiniteFieldTensorExtrema

abbrev Ax (R : Type) := Option (Option R)
abbrev Grid {I : Type} (U : I → Type) := ∀ i, Option (U i)
abbrev Tensor (F R C : Type) {I : Type} (U : I → Type) :=
  Ax R → Ax C → Grid U → F

variable {F R C I : Type} {U : I → Type}

def z0 : Grid U := fun _ => none

def p0 : Ax R := none
def p1 : Ax R := some none
def more (r : R) : Ax R := some (some r)

variable [Field F]

def vec (x y : F) : Ax R → F
  | none => x
  | some none => y
  | some (some _) => 0

@[simp] theorem vec_p0 (x y : F) : vec x y (p0 : Ax R) = x := rfl
@[simp] theorem vec_p1 (x y : F) : vec x y (p1 : Ax R) = y := rfl
@[simp] theorem vec_more (x y : F) (r : R) : vec x y (more r) = 0 := rfl

def InPlane (f : Ax R → F) : Prop := ∀ r, f (more r) = 0

theorem InPlane.expand {f : Ax R → F} (h : InPlane f) : f = vec (f p0) (f p1) := by
  funext x
  rcases x with _ | (_ | r)
  · rfl
  · rfl
  · exact h r

variable [Fintype I]

def Pure (w : Grid U → F) : Prop :=
  ∃ a : ∀ i, Option (U i) → F, ∀ z, w z = ∏ i, a i (z i)

def Simple (X : Tensor F R C U) : Prop :=
  ∃ (f : Ax R → F) (g : Ax C → F) (w : Grid U → F), Pure w ∧
    ∀ x y z, X x y z = f x * g y * w z

def Two (X : Tensor F R C U) : Prop :=
  ∃ A B, Simple A ∧ Simple B ∧ ∀ x y z, X x y z = A x y z + B x y z

def CP (S : Set (Tensor F R C U)) : Prop := ∀ X ∈ S, ∀ Y ∈ S, Two (X - Y)

def Noncentral (S : Set (Tensor F R C U)) : Prop :=
  ¬ ∃ D, ∀ X ∈ S, Simple (X - D)

def shift (D : Tensor F R C U) (S : Set (Tensor F R C U)) : Set (Tensor F R C U) :=
  {X | X - D ∈ S}

theorem shift_cp (D : Tensor F R C U) {S : Set (Tensor F R C U)}
    (hs : CP S) : CP (shift D S) := by
  intro X hX Y hY
  simpa using hs (X - D) hX (Y - D) hY

theorem shift_nc (D : Tensor F R C U) {S : Set (Tensor F R C U)}
    (hs : Noncentral S) : Noncentral (shift D S) := by
  rintro ⟨A, h⟩
  refine hs ⟨A - D, fun X hX => ?_⟩
  rw [show X - (A - D) = X + D - A by abel]
  exact h (X+D) (by change X + D - D ∈ S; simpa)

def shiftEquiv (D : Tensor F R C U) (S : Set (Tensor F R C U)) :
    S ≃ shift D S where
  toFun X := ⟨X.val + D, by change X.val + D - D ∈ S; simp only [add_sub_cancel_right]; exact X.property⟩
  invFun X := ⟨X.val - D, X.property⟩
  left_inv X := Subtype.ext (add_sub_cancel_right _ _)
  right_inv X := Subtype.ext (sub_add_cancel _ _)

theorem Simple.neg {X : Tensor F R C U} (h : Simple X) : Simple (-X) := by
  obtain ⟨f, g, w, hw, H⟩ := h
  exact ⟨-f, g, w, hw, by intro x y z; simp [H]⟩

theorem Two.neg {X : Tensor F R C U} (h : Two X) : Two (-X) := by
  obtain ⟨A,B,ha,hb,H⟩ := h
  exact ⟨-A,-B,ha.neg,hb.neg,by intro x y z; simp [H, add_comm]⟩

theorem Simple.sub {X Y : Tensor F R C U} (h : Simple X) (h' : Simple Y) :
    Two (X - Y) := ⟨X,-Y,h,h'.neg, by intro x y z; simp [sub_eq_add_neg]⟩

theorem Simple.minor {X : Tensor F R C U} (h : Simple X)
    (x u : Ax R) (y v : Ax C) (z : Grid U) :
    X x y z * X u v z - X x v z * X u y z = 0 := by
  obtain ⟨f, g, w, hw, H⟩ := h
  simp only [H]
  ring

end FiniteFieldTensorExtrema
