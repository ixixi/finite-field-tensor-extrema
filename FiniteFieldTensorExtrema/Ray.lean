module
public import FiniteFieldTensorExtrema.Pencil
public import FiniteFieldTensorExtrema.Projectivities
public import Mathlib.Data.Set.Card

/-! Nonzero points on a two-plane have a unique affine or infinite label. -/

@[expose] public section
namespace FiniteFieldTensorExtrema
noncomputable section
open PLine
variable {F R C I : Type} {U : I → Type} [Field F]

def ray (u : Option F) : Ax R → F := vec (x0 u) (x1 u)

def pick : Option F → Ax R
  | none => p1
  | some _ => p0

@[simp] theorem ray_pick (u : Option F) : ray u (pick u : Ax R) = 1 := by
  cases u <;> rfl

theorem ray_plane (u : Option F) : InPlane (ray u : Ax R → F) := fun _ => rfl

theorem normalize_ray {f : Ax R → F} (hp : InPlane f) (hn : f ≠ 0) :
    ∃ (u : Option F) (l : F), l ≠ 0 ∧ ∀ x, f x = l * ray u x := by
  by_cases hh : f p0 = 0
  · have h : f p1 ≠ 0 := by
      intro h'
      apply hn
      funext x
      rcases x with _ | (_ | r)
      · exact hh
      · exact h'
      · exact hp r
    refine ⟨none,f p1,h,fun x => ?_⟩
    rcases x with _ | (_ | r)
    · simpa [ray,x0,x1,vec] using (show f none = 0 from hh)
    · simp [ray,x1,vec,p1]
    · change f (more r) = _
      rw [hp r]; simp [ray,vec]
  · refine ⟨some (f p1 / f p0), f p0, hh, fun x => ?_⟩
    rcases x with _ | (_ | r)
    · simp [ray,x0,vec,p0]
    · change f p1 = f p0 * (f p1 / f p0)
      field_simp
    · change f (more r) = _
      rw [hp r]; simp [ray,vec]

theorem ray_unique {u v : Option F} {a b : F} (ha : a ≠ 0)
    (he : ∀ x : Ax R, a * ray u x = b * ray v x) : u = v := by
  have h := he p0
  have h' := he p1
  cases u <;> cases v <;> simp [ray,x0,x1,ha] at h h' ⊢
  · exact ha (by simpa [← h] using h')
  · subst b; exact mul_left_cancel₀ ha h'

theorem slab_rows (f : Ax R → F) (g : Ax C → F) (h : InPlane f) :
    (slab f g : Tensor F R C U) =
      rows (fun y => f p0 * g y) (fun y => f p1 * g y) := by
  funext x y z
  rcases x with _ | (_ | r)
  · simp [slab,rows,vec,p0]
  · simp [slab,rows,vec,p1]
  · change f (more r) * _ * _ = _
    rw [h r]; simp [slab,rows,vec]

theorem slab_columns (f : Ax R → F) (g : Ax C → F) (h : InPlane g) :
    (slab f g : Tensor F R C U) =
      columns (fun x => f x * g p0) (fun x => f x * g p1) := by
  funext x y z
  rcases y with _ | (_ | c)
  · simp [slab,columns,vec,p0]
  · simp [slab,columns,vec,p1]
  · change _ * g (more c) * _ = _
    rw [h c]; simp [slab,columns,vec]

variable [Fintype I]

theorem base_two (M : Block F) (f : Ax R → F) (g : Ax C → F)
    (hp : InPlane f ∨ InPlane g) : Two (embed M - slab f g : Tensor F R C U) := by
  rcases hp with h | h
  · rw [embed_rows, slab_rows f g h]
    convert (rows_two (vec M.a M.b - fun y => f p0 * g y)
      (vec M.c M.d - fun y => f p1 * g y) : Two (_ : Tensor F R C U)) using 1
    funext x y z
    simp only [rows, slab, Pi.add_apply, Pi.sub_apply]
    ring
  · rw [embed_columns,slab_columns f g h]
    apply columns_sub

end
end FiniteFieldTensorExtrema
