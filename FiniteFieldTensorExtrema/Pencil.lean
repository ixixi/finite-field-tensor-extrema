module
public import FiniteFieldTensorExtrema.Forms

/-! A pair of nonproportional slices has to contain a second singular direction. -/

@[expose] public section
namespace FiniteFieldTensorExtrema
noncomputable section
open scoped Classical
variable {F R C I : Type} {U : I → Type} [Field F]

def Block.bump (M : Block F) (l x y s t : F) : Block F :=
  ⟨M.a-l*x*s, M.b-l*x*t, M.c-l*y*s, M.d-l*y*t⟩

theorem Block.det_bump (M : Block F) (l x y s t : F) :
    (M.bump l x y s t).det = M.det - l * M.cross x y s t := by
  unfold det bump cross
  ring

theorem Block.singular {M : Block F} (h : M.det = 0) :
    ∃ x y s t : F, M.a=x*s ∧ M.b=x*t ∧ M.c=y*s ∧ M.d=y*t := by
  unfold det at h
  by_cases ha : M.a = 0
  · rw [ha, zero_mul, zero_sub, neg_eq_zero] at h
    rcases mul_eq_zero.mp h with hb | hc
    · exact ⟨0,1,M.c,M.d,by simp [ha,hb]⟩
    · exact ⟨M.b,M.d,0,1,by simp [ha,hc]⟩
  · refine ⟨M.a,M.c,1,M.b/M.a,by simp,by field_simp,by simp,?_⟩
    field_simp
    linear_combination h

theorem Block.simple {M : Block F} (h : M.det = 0) [Fintype I] :
    Simple (embed M : Tensor F R C U) := by
  obtain ⟨a,b,c,d,e,f,g,k⟩ := M.singular h
  refine ⟨vec a b,vec c d,delta,pure_delta,fun x y z => ?_⟩
  rcases x with _ | (_ | r) <;> rcases y with _ | (_ | s) <;>
    simp [embed,Block.entry,e,f,g,k,vec]

variable [Fintype I]

theorem eliminate {D : Tensor F R C U} (h : Two D) {x y z} (hz : D x y z ≠ 0) :
    ∃ l : F, ∃ (f : Ax R → F) (g : Ax C → F), ∀ s t,
      D s t z0 - l * D s t z = f s * g t := by
  obtain ⟨P,Q,⟨a,b,u,_,hP⟩,⟨c,d,v,_,hQ⟩,he⟩ := h
  by_cases hu : u z = 0
  · have hv : v z ≠ 0 := by intro hv; simp [he,hP,hQ,hu,hv] at hz
    refine ⟨v z0 / v z, fun x => a x * (u z0 - (v z0/v z)*u z), b, fun i j => ?_⟩
    simp only [he,hP,hQ]
    field_simp
    ring
  · refine ⟨u z0 / u z, fun x => c x * (v z0 - (u z0/u z)*v z), d, fun i j => ?_⟩
    simp only [he,hP,hQ]
    field_simp
    ring

theorem cross_ne {X : Tensor F R C U} {M : Block F} (hm : M.det ≠ 0)
    (ht : Two (embed M - X)) (ho : Off X)
    (a : Ax R → F) (b : Ax C → F) (u : Grid U → F)
    (he : ∀ x y z, X x y z = a x * b y * u z) :
    M.cross (a p0) (a p1) (b p0) (b p1) ≠ 0 := by
  obtain ⟨x,y,z,hz,h⟩ := ho
  have hh : (embed M - X : Tensor F R C U) x y z ≠ 0 := by simp [embed, delta_off hz, h]
  obtain ⟨l,f,g,hfg⟩ := eliminate ht hh
  let N := M.bump (u z0 - l*u z) (a p0) (a p1) (b p0) (b p1)
  have hk s t : M.entry s t - (u z0 - l*u z) * a s * b t = f s * g t := by
    rw [←hfg]
    simp only [Pi.sub_apply,embed,delta_base,delta_off hz,he]
    ring
  have hn : N.det = 0 := by
    have h₁ := hk p0 p0
    have h₂ := hk p0 p1
    have h₃ := hk p1 p0
    have h₄ := hk p1 p1
    simp only [Block.e00,Block.e01,Block.e10,Block.e11] at h₁ h₂ h₃ h₄
    simp only [N,Block.det,Block.bump,h₁,h₂,h₃,h₄]
    ring
  intro hbad
  rw [Block.det_bump, hbad, mul_zero, sub_zero] at hn
  exact hm hn

omit [Fintype I] in
theorem wire_residual (i : I) (v : Option (U i) → F) (l : F) (z : Grid U) :
    wire i (fun t => l * (if t = none then 1 else 0) - v t) z =
      l * delta z - wire i v z := by
  classical
  by_cases he : z = pin i (z i)
  · have h : z = z0 ↔ z i = none := by
      constructor
      · rintro rfl; rfl
      · intro hi; exact he.trans (by rw [hi,pin_none])
    simp only [wire, ite_eq_left he, delta, h]
  · have hn : z ≠ z0 := by
      intro h; subst z; exact he (pin_none i).symm
    simp only [wire,ite_eq_right he, delta_off hn,mul_zero,sub_zero]

theorem leaf_two {M : Block F} {a : Ax R → F} {b : Ax C → F}
    (ha : InPlane a) (hb : InPlane b)
    (hc : M.cross (a p0) (a p1) (b p0) (b p1) ≠ 0) (i : I) (v : Option (U i) → F) :
    Two (embed M - leaf a b i v : Tensor F R C U) := by
  classical
  let l := M.det / M.cross (a p0) (a p1) (b p0) (b p1)
  let N := M.bump l (a p0) (a p1) (b p0) (b p1)
  have hn : N.det = 0 := by
    unfold N l
    rw [Block.det_bump, div_mul_cancel₀ _ hc, sub_self]
  have he (x : Ax R) (y : Ax C) : N.entry x y = M.entry x y - l * a x * b y := by
    rcases x with _ | (_ | r) <;> rcases y with _ | (_ | c)
    all_goals first
      | change _ = _ - l * a (more r) * _; rw [ha r]; simp [Block.entry,vec]
      | change _ = _ - l * _ * b (more c); rw [hb c]; simp [Block.entry,vec]
      | simp [N,Block.entry,Block.bump,vec,p0,p1]
  refine ⟨embed N,_, Block.simple hn,
    leaf_simple a b i (fun t => l*(if t = none then 1 else 0) - v t), fun x y z => ?_⟩
  simp only [Pi.sub_apply,embed,leaf,he,wire_residual]
  ring

end
end FiniteFieldTensorExtrema
