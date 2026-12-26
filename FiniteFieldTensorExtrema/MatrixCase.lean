module
public import FiniteFieldTensorExtrema.Block

/-! With no remaining factors, the base slice is the entire matrix. -/

@[expose] public section
namespace FiniteFieldTensorExtrema
noncomputable section
variable {F R C I : Type} {U : I → Type} [IsEmpty I]

def emptyMatrix : Tensor F R C U ≃ (Ax R → Ax C → F) where
  toFun X := fun x y => X x y z0
  invFun M := fun x y _ => M x y
  left_inv X := by
    funext x y z
    exact congrArg (X x y) (Subsingleton.elim _ _)
  right_inv _ := rfl

variable [Field F]

theorem empty_block (M : Block F) :
    emptyMatrix (embed M : Tensor F R C U) = M.entry := by
  funext x y
  change M.entry x y * delta (z0 : Grid U) = _
  rw [delta_base,mul_one]

theorem empty_simple [Fintype I] (X : Tensor F R C U) :
    Simple X ↔ ∃ (f : Ax R → F) (g : Ax C → F), ∀ x y, emptyMatrix X x y = f x * g y := by
  constructor
  · rintro ⟨f,g,w,⟨a,ha⟩,h⟩
    refine ⟨f,g,fun x y => ?_⟩
    change X x y z0 = _
    rw [h,ha,Finset.prod_of_isEmpty,mul_one]
  · rintro ⟨f,g,h⟩
    refine ⟨f,g,fun _ => 1,⟨fun _ _ => 1,fun _ => by simp⟩,fun x y z => ?_⟩
    rw [Subsingleton.elim z (z0 : Grid U),mul_one]
    exact h x y

end
end FiniteFieldTensorExtrema
