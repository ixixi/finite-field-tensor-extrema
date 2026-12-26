module
public import FiniteFieldTensorExtrema.Block

/-! A rank-two difference can meet the complement of the support
of a nonsingular block in at most one position. -/

@[expose] public section
namespace FiniteFieldTensorExtrema
noncomputable section
open scoped Classical
variable {F R C I : Type} {U : I → Type} [Field F]

def mix (A : I → Prop) (z w : Grid U) : Grid U :=
  fun i => if A i then z i else w i

@[simp] theorem mix_same (A : I → Prop) (z : Grid U) : mix A z z = z :=
  funext fun _ => ite_self _

def det3 (a b c d e f g h i : F) : F :=
  a*(e*i - f*h) - b*(d*i-f*g) + c*(d*h-e*g)

theorem det3_two (x y z a b c u v w d e f : F) :
    det3 (x*a+u*d) (x*b+u*e) (x*c+u*f)
         (y*a+v*d) (y*b+v*e) (y*c+v*f)
         (z*a+w*d) (z*b+w*e) (z*c+w*f) = 0 := by
  unfold det3
  ring

theorem det3_block (M : Block F) (x y z a b c : F) :
    det3 (M.a-x*a) (M.b-x*b) (0-x*c)
         (M.c-y*a) (M.d-y*b) (0-y*c)
         (0-z*a) (0-z*b) (0-z*c) = -(M.det * (z*c)) := by
  unfold det3 Block.det
  ring

variable [Fintype I]

theorem Simple.cut {X : Tensor F R C U} (h : Simple X) (A : I → Prop) :
    ∃ (l : Ax R → Grid U → F) (r : Ax C → Grid U → F),
      ∀ x y z w, X x y (mix A z w) = l x z * r y w := by
  obtain ⟨f,g,u,⟨a,ha⟩,he⟩ := h
  refine ⟨fun x z => f x * ∏ i ∈ Finset.univ.filter A, a i (z i),
    fun y w => g y * ∏ i ∈ Finset.univ.filter (fun i => ¬A i), a i (w i),
    fun x y z w => ?_⟩
  rw [he, ha, ←Finset.prod_filter_mul_prod_filter_not Finset.univ A]
  have h₁ : (∏ i ∈ Finset.univ.filter A, a i (mix A z w i)) =
      ∏ i ∈ Finset.univ.filter A, a i (z i) := by
    exact Finset.prod_congr rfl fun i hi => by simp [mix, (Finset.mem_filter.mp hi).2]
  have h₂ : (∏ i ∈ Finset.univ.filter (fun i => ¬ A i), a i (mix A z w i)) =
      ∏ i ∈ Finset.univ.filter (fun i => ¬ A i), a i (w i) := by
    exact Finset.prod_congr rfl fun i hi => by simp [mix, (Finset.mem_filter.mp hi).2]
  rw [h₁, h₂]
  ring

theorem Two.cut_minor {X : Tensor F R C U} (h : Two X) (A : I → Prop)
    (x : Ax R) (y : Ax C) (z : Grid U) :
    det3 (X p0 p0 z0) (X p0 p1 z0) (X p0 y (mix A z0 z))
         (X p1 p0 z0) (X p1 p1 z0) (X p1 y (mix A z0 z))
         (X x p0 (mix A z z0)) (X x p1 (mix A z z0)) (X x y z) = 0 := by
  obtain ⟨P,Q,hP,hQ,he⟩ := h
  obtain ⟨l,r,hl⟩ := hP.cut A
  obtain ⟨u,v,hu⟩ := hQ.cut A
  have hb x y z : X x y z = l x z * r y z + u x z * v y z := by
    rw [he, ← mix_same A z, hl, hu, mix_same]
  have hm x y z w : X x y (mix A z w) = l x z * r y w + u x z * v y w :=
    by rw [he, hl, hu]
  simp only [hm, hb]
  apply det3_two

theorem outside_vanish {X : Tensor F R C U} (h : Simple X) {M : Block F}
    (hm : M.det ≠ 0) (ht : Two (embed M - X)) (A : I → Prop)
    (x : Ax R) (y : Ax C) (z : Grid U)
    (hx : (∃ r, x = more r) ∨ mix A z z0 ≠ z0)
    (hy : (∃ c, y = more c) ∨ mix A z0 z ≠ z0) : X x y z = 0 := by
  have hr (b : Ax C) : (embed M : Tensor F R C U) x b (mix A z z0) = 0 := by
    rcases hx with ⟨r,rfl⟩ | h'
    · simp [embed]
    · simp [embed, delta_off h']
  have hc (a : Ax R) : (embed M : Tensor F R C U) a y (mix A z0 z) = 0 := by
    rcases hy with ⟨c,rfl⟩ | h'
    · simp [embed]
    · simp [embed, delta_off h']
  have hxy : (embed M : Tensor F R C U) x y z = 0 := by
    rcases hx with ⟨r,rfl⟩ | h'
    · simp [embed]
    · have hz : z ≠ z0 := by intro hzz; simp [hzz] at h'
      simp [embed, delta_off hz]
  obtain ⟨l,r,hl⟩ := h.cut A
  have hb x y z : X x y z = l x z * r y z := by simpa using hl x y z z
  have hd := ht.cut_minor A x y z
  simp only [Pi.sub_apply, hr, hc, hxy, hl, hb] at hd
  simp only [embed, Block.e00, Block.e01, Block.e10, Block.e11, delta_base, mul_one,
    det3_block, neg_eq_zero] at hd
  rw [hb]
  exact (mul_eq_zero.mp hd).resolve_left hm

end
end FiniteFieldTensorExtrema
