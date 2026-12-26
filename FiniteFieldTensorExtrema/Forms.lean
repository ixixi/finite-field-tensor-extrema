module
public import FiniteFieldTensorExtrema.Cut

/-! Apart from the base slice, only one extra axis can vary. -/

@[expose] public section
namespace FiniteFieldTensorExtrema

noncomputable section
open scoped Classical
variable {F R C I : Type} {U : I → Type} [Field F]

def leaf (f : Ax R → F) (g : Ax C → F) (i : I) (v : Option (U i) → F) :
    Tensor F R C U := fun x y z => f x * g y * wire i v z

def Off (X : Tensor F R C U) : Prop := ∃ x y z, z ≠ z0 ∧ X x y z ≠ 0

theorem slab_not_off (f : Ax R → F) (g : Ax C → F) :
    ¬Off (slab f g : Tensor F R C U) := by
  rintro ⟨x,y,z,hz,h⟩; simp [slab, delta_off hz] at h

variable [Fintype I]
theorem leaf_simple (f : Ax R → F) (g : Ax C → F) (i : I) (v : Option (U i) → F) :
    Simple (leaf f g i v : Tensor F R C U) :=
  ⟨f,g,wire i v,pure_wire i v,fun _ _ _ => rfl⟩

theorem Simple.exchange {X : Tensor F R C U} (hs : Simple X) (A : I → Prop)
    (x x' : Ax R) (y y' : Ax C) (z t : Grid U) :
    X x y z * X x' y' t = X x y' (mix A z t) * X x' y (mix A t z) := by
  obtain ⟨l,r,h⟩ := hs.cut A
  have hb x y z : X x y z = l x z * r y z := by simpa using h x y z z
  rw [h, h, hb, hb]
  ring

theorem base_form {X : Tensor F R C U} (hs : Simple X) {M : Block F}
    (hm : M.det ≠ 0) (ht : Two (embed M - X)) (ho : ¬Off X) :
    ∃ (f : Ax R → F) (g : Ax C → F), X = slab f g ∧ (InPlane f ∨ InPlane g) := by
  obtain ⟨f,g,w,_,he⟩ := show Simple X from hs
  let f' := fun x => f x * w z0
  have h : X = slab f' g := by
    funext x y z
    by_cases hz : z = z0
    · subst z; simp [he, slab, f']; ring
    · have hx : X x y z = 0 := by by_contra hn; exact ho ⟨_,_,_,hz,hn⟩
      simp [hx, slab, delta_off hz]
  refine ⟨f',g,h,?_⟩
  by_cases hp : InPlane f'
  · exact .inl hp
  unfold InPlane at hp
  obtain ⟨r,hr⟩ := not_forall.mp hp
  right
  intro c
  have he' := outside_vanish hs hm ht (fun _ => True) (more r) (more c) z0
    (.inl ⟨_,rfl⟩) (.inl ⟨_,rfl⟩)
  rw [h] at he'
  simpa [slab,hr] using he'

theorem single_tail {X : Tensor F R C U} (hs : Simple X) {M : Block F}
    (hm : M.det ≠ 0) (ht : Two (embed M - X)) {x y z} (h : X x y z ≠ 0)
    {i : I} (hi : z i ≠ none) (x' y' t) (hn : X x' y' t ≠ 0) :
    t = pin i (t i) := by
  funext j
  by_cases hj : j = i
  · subst j; simp
  rw [pin_ne hj]
  by_contra htj
  let A := fun k => k = i
  have he := hs.exchange A x x' y y' z t
  have hl : mix A (mix A z t) z0 ≠ z0 := by
    intro hz
    apply hi
    simpa [A,mix,z0] using congrFun hz i
  have hr : mix A z0 (mix A z t) ≠ z0 := by
    intro hz
    apply htj
    simpa [A,mix,z0,hj] using congrFun hz j
  rw [outside_vanish hs hm ht A x y' _ (.inr hl) (.inr hr), zero_mul] at he
  exact mul_ne_zero h hn he

theorem leaf_form {X : Tensor F R C U} (hs : Simple X) {M : Block F}
    (hm : M.det ≠ 0) (ht : Two (embed M - X)) (ho : Off X) :
    ∃ (f : Ax R → F) (g : Ax C → F) (i : I) (v : Option (U i) → F),
      X = leaf f g i v ∧ InPlane f ∧ InPlane g := by
  obtain ⟨x,y,z,hz,h⟩ := ho
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
  obtain ⟨f,g,w,_,he⟩ := show Simple X from hs
  obtain ⟨hxy, hw⟩ := mul_ne_zero_iff.mp (show f x * g y * w z ≠ 0 by rwa [← he])
  obtain ⟨hf,hg⟩ := mul_ne_zero_iff.mp hxy
  refine ⟨f,g,i,fun t => w (pin i t),?_,?_,?_⟩
  · funext x' y' t
    by_cases hp : t = pin i (t i)
    · rw [he, leaf, wire, ite_eq_left hp]
      rw [←hp]
    · have hx : X x' y' t = 0 := by
        by_contra hn; exact hp (single_tail hs hm ht h hi x' y' t hn)
      rw [hx, leaf, wire, ite_eq_right hp, mul_zero]
  · intro r
    have hv : mix (fun _ => False) z0 z = z := by funext k; simp [mix]
    have he' := outside_vanish hs hm ht (fun _ => False) (more r) y z
      (.inl ⟨_,rfl⟩) (.inr (by rw [hv]; exact hz))
    rw [he] at he'
    exact (mul_eq_zero.mp ((mul_eq_zero.mp he').resolve_right hw)).resolve_right hg
  · intro c
    have hv : mix (fun _ => True) z z0 = z := by funext k; simp [mix]
    have he' := outside_vanish hs hm ht (fun _ => True) x (more c) z
      (.inr (by rw [hv]; exact hz)) (.inl ⟨_,rfl⟩)
    rw [he] at he'
    exact (mul_eq_zero.mp ((mul_eq_zero.mp he').resolve_right hw)).resolve_left hf

end
end FiniteFieldTensorExtrema
