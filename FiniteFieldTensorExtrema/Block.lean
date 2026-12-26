module
public import FiniteFieldTensorExtrema.Tail

/-! Two by two blocks and two rulings of the simple cone. -/

@[expose] public section
namespace FiniteFieldTensorExtrema
noncomputable section
variable {F R C I : Type} {U : I → Type} [Field F]

@[ext] structure Block (F : Type) where
  a : F
  b : F
  c : F
  d : F

def Block.det (M : Block F) := M.a * M.d - M.b * M.c

def Block.cross (M : Block F) (x y s t : F) :=
  M.d*x*s - M.b*y*s - M.c*x*t + M.a*y*t

def Block.scale (l : F) (M : Block F) : Block F :=
  ⟨l*M.a, l*M.b, l*M.c, l*M.d⟩

theorem Block.det_scale (l : F) (M : Block F) :
    (M.scale l).det = l^2 * M.det := by simp only [scale, det]; ring

def Block.entry (M : Block F) (x : Ax R) (y : Ax C) : F :=
  vec M.a M.c x * vec 1 0 y + vec M.b M.d x * vec 0 1 y

@[simp] theorem Block.e00 (M : Block F) :
    M.entry (p0 : Ax R) (p0 : Ax C) = M.a := by simp [entry]
@[simp] theorem Block.e01 (M : Block F) :
    M.entry (p0 : Ax R) (p1 : Ax C) = M.b := by simp [entry]
@[simp] theorem Block.e10 (M : Block F) :
    M.entry (p1 : Ax R) (p0 : Ax C) = M.c := by simp [entry]
@[simp] theorem Block.e11 (M : Block F) :
    M.entry (p1 : Ax R) (p1 : Ax C) = M.d := by simp [entry]
@[simp] theorem Block.emx (M : Block F) (r : R) (y : Ax C) :
    M.entry (more r) y = 0 := by simp [entry]
@[simp] theorem Block.emy (M : Block F) (x : Ax R) (c : C) :
    M.entry x (more c) = 0 := by simp [entry]

def embed (M : Block F) : Tensor F R C U := fun x y z => M.entry x y * delta z

theorem embed_injective : Function.Injective (embed : Block F → Tensor F R C U) := by
  intro M N h
  ext
  · simpa [embed] using congrFun (congrFun (congrFun h p0) p0) z0
  · simpa [embed] using congrFun (congrFun (congrFun h p0) p1) z0
  · simpa [embed] using congrFun (congrFun (congrFun h p1) p0) z0
  · simpa [embed] using congrFun (congrFun (congrFun h p1) p1) z0

def slab (f : Ax R → F) (g : Ax C → F) : Tensor F R C U :=
  fun x y z => f x * g y * delta z

def columns (f g : Ax R → F) : Tensor F R C U :=
  slab f (vec 1 0) + slab g (vec 0 1)

def rows (f g : Ax C → F) : Tensor F R C U :=
  slab (vec 1 0) f + slab (vec 0 1) g

theorem embed_columns (M : Block F) :
    (embed M : Tensor F R C U) = columns (vec M.a M.c) (vec M.b M.d) := by
  funext x y z
  simp [embed, Block.entry, columns, slab, add_mul]

theorem embed_rows (M : Block F) :
    (embed M : Tensor F R C U) = rows (vec M.a M.b) (vec M.c M.d) := by
  funext x y z
  rcases x with _ | (_ | r) <;> rcases y with _ | (_ | c) <;>
    simp [embed, Block.entry, rows, slab, vec]

variable [Fintype I]

theorem slab_simple (f : Ax R → F) (g : Ax C → F) :
    Simple (slab f g : Tensor F R C U) := ⟨f,g,delta,pure_delta, fun _ _ _ => rfl⟩

theorem columns_two (f g : Ax R → F) : Two (columns f g : Tensor F R C U) :=
  ⟨_,_,slab_simple f (vec 1 0),slab_simple g (vec 0 1), fun _ _ _ => rfl⟩

theorem rows_two (f g : Ax C → F) : Two (rows f g : Tensor F R C U) :=
  ⟨_,_,slab_simple (vec 1 0) f,slab_simple (vec 0 1) g, fun _ _ _ => rfl⟩

theorem columns_sub (f g f' g' : Ax R → F) :
    Two (columns f g - columns f' g' : Tensor F R C U) := by
  convert (columns_two (f-f') (g-g') : Two (_ : Tensor F R C U)) using 1
  funext x y z
  simp only [columns, slab, Pi.add_apply, Pi.sub_apply]
  ring

theorem embed_sub (M N : Block F) : Two (embed M - embed N : Tensor F R C U) := by
  rw [embed_columns, embed_columns]
  apply columns_sub

theorem embed_nonsimple {M : Block F} (h : M.det ≠ 0) :
    ¬ Simple (embed M : Tensor F R C U) := by
  intro hs
  apply h
  simpa [embed, Block.det] using hs.minor p0 p1 p0 p1 z0

end
end FiniteFieldTensorExtrema
