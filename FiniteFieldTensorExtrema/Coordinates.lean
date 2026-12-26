module
public import FiniteFieldTensorExtrema.Local
public import Mathlib.Algebra.Module.Equiv.Basic

/-! Independent changes of coordinates on all tensor axes. -/

@[expose] public section
namespace FiniteFieldTensorExtrema
noncomputable section
open scoped Classical
open Finset
variable {F R C I : Type} {U : I → Type} [Field F] [Fintype I]

/-- The properties needed to transport the extremal theorem. -/
structure Chart (F R C : Type) {I : Type} (U : I → Type) [Field F] [Fintype I] where
  e : Tensor F R C U ≃ Tensor F R C U
  add : ∀ X Y, e (X + Y) = e X + e Y
  simple : ∀ X, Simple (e X) ↔ Simple X

namespace Chart

def refl : Chart F R C U :=
  ⟨Equiv.refl _,fun _ _ => rfl,fun _ => Iff.rfl⟩

def trans (A B : Chart F R C U) : Chart F R C U :=
  ⟨A.e.trans B.e,fun X Y => by simp only [Equiv.trans_apply,A.add,B.add],fun X =>
    (B.simple (A.e X)).trans (A.simple X)⟩

def ofPair (f g : Tensor F R C U → Tensor F R C U)
    (l : ∀ X, g (f X) = X) (r : ∀ X, f (g X) = X)
    (a : ∀ X Y, f (X + Y) = f X + f Y)
    (p : ∀ X, Simple X → Simple (f X)) (s : ∀ X, Simple X → Simple (g X)) :
    Chart F R C U :=
  ⟨⟨f,g,l,r⟩,a,fun X => ⟨fun h => l X ▸ s (f X) h,p X⟩⟩

def firstMap (L : (Ax R → F) ≃ₗ[F] (Ax R → F)) (X : Tensor F R C U) :
    Tensor F R C U := fun x y z => L (fun i => X i y z) x

theorem first_simple (L : (Ax R → F) ≃ₗ[F] (Ax R → F)) (X : Tensor F R C U)
    (hs : Simple X) : Simple (firstMap L X) := by
  obtain ⟨f,g,w,hw,h⟩ := hs
  refine ⟨L f,g,w,hw,fun x y z => ?_⟩
  have he : (fun i => X i y z) = (g y * w z) • f := by
    funext i; simp [h]; ring
  rw [firstMap,he,map_smul]
  simp; ring

def first (L : (Ax R → F) ≃ₗ[F] (Ax R → F)) : Chart F R C U :=
  ofPair (firstMap L) (firstMap L.symm)
    (by intro X; funext x y z; simp [firstMap])
    (by intro X; funext x y z; simp [firstMap])
    (by
      intro X Y
      funext x y z
      exact congrFun (map_add L (fun i => X i y z) (fun i => Y i y z)) x)
    (first_simple _) (first_simple _)

def secondMap (L : (Ax C → F) ≃ₗ[F] (Ax C → F)) (X : Tensor F R C U) :
    Tensor F R C U := fun x y z => L (fun j => X x j z) y

theorem second_simple (L : (Ax C → F) ≃ₗ[F] (Ax C → F)) (X : Tensor F R C U)
    (hs : Simple X) : Simple (secondMap L X) := by
  obtain ⟨f,g,w,hw,h⟩ := hs
  refine ⟨f,L g,w,hw,fun x y z => ?_⟩
  have he : (fun j => X x j z) = (f x * w z) • g := by
    funext j; simp [h]; ring
  rw [secondMap,he,map_smul]
  simp; ring

def second (L : (Ax C → F) ≃ₗ[F] (Ax C → F)) : Chart F R C U :=
  ofPair (secondMap L) (secondMap L.symm)
    (by intro X; funext x y z; simp [secondMap])
    (by intro X; funext x y z; simp [secondMap])
    (by
      intro X Y
      funext x y z
      exact congrFun (map_add L (fun j => X x j z) (fun j => Y x j z)) y)
    (second_simple _) (second_simple _)

def otherMap (i : I) (L : (Option (U i) → F) ≃ₗ[F] (Option (U i) → F))
    (X : Tensor F R C U) : Tensor F R C U :=
  fun x y z => L (fun t => X x y (Function.update z i t)) (z i)

omit [Fintype I] in
theorem other_inverse (i : I) (L : (Option (U i) → F) ≃ₗ[F] (Option (U i) → F))
    (X : Tensor F R C U) : otherMap i L.symm (otherMap i L X) = X := by
  funext x y z
  simp [otherMap, Function.update_idem]

theorem other_simple (i : I) (L : (Option (U i) → F) ≃ₗ[F] (Option (U i) → F))
    (X : Tensor F R C U) (hs : Simple X) : Simple (otherMap i L X) := by
  obtain ⟨f,g,w,⟨a,ha⟩,h⟩ := hs
  let b := Function.update a i (L (a i))
  refine ⟨f,g,fun z => ∏ j, b j (z j),⟨b,fun _ => rfl⟩,fun x y z => ?_⟩
  let r := ∏ j ∈ univ.erase i, a j (z j)
  have he : (fun t => X x y (Function.update z i t)) = (f x * g y * r) • a i := by
    funext t
    rw [h,ha,← mul_prod_erase _ _ (mem_univ i),Function.update_self]
    have hh : (∏ j ∈ univ.erase i, a j (Function.update z i t j)) = r :=
      prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
    rw [hh]; simp; ring
  have hr : (∏ j ∈ univ.erase i, b j (z j)) = r :=
    prod_congr rfl fun j hj => by unfold b; rw [Function.update_of_ne (mem_erase.mp hj).1]
  dsimp only
  rw [otherMap,he,map_smul,← mul_prod_erase _ _ (mem_univ i),hr]
  simp [b]; ring

def other (i : I) (L : (Option (U i) → F) ≃ₗ[F] (Option (U i) → F)) :
    Chart F R C U :=
  ofPair (otherMap i L) (otherMap i L.symm)
    (other_inverse i L) (other_inverse i L.symm)
    (by
      intro X Y
      funext x y z
      exact congrFun (map_add L (fun t => X x y (Function.update z i t))
        (fun t => Y x y (Function.update z i t))) (z i))
    (other_simple _ _) (other_simple _ _)

end Chart
end
end FiniteFieldTensorExtrema
