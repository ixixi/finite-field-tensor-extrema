module
public import FiniteFieldTensorExtrema.Ray

/-! Disjoint parametrization of the simple points in the base slice. -/

@[expose] public section
namespace FiniteFieldTensorExtrema
noncomputable section
open scoped Classical
variable {F R C I : Type} {U : I → Type} [Field F]

def base : Set (Tensor F R C U) :=
  {X | ∃ f g, X = slab f g ∧ (InPlane f ∨ InPlane g)}

theorem base_zero : (0 : Tensor F R C U) ∈ base :=
  ⟨0,0,by funext x y z; simp [slab], .inl (fun _ => rfl)⟩

theorem base_simple [Fintype I] {X : Tensor F R C U} (h : X ∈ base) :
    Simple X := by
  obtain ⟨f,g,rfl,_⟩ := h; exact slab_simple _ _

theorem base_not_off {X : Tensor F R C U} (h : X ∈ base) : ¬Off X := by
  obtain ⟨f,g,rfl,_⟩ := h; exact slab_not_off _ _

abbrev NZ (A : Type) [Zero A] := {v : A // v ≠ 0}
abbrev Out (F R : Type) [Field F] := {f : Ax R → F // ¬InPlane f}

def colMap (s : NZ (Ax R → F) × Option F) : Tensor F R C U := slab s.1.1 (ray s.2)
def rowMap (s : Option F × Out F C) : Tensor F R C U := slab (ray s.1) s.2.1

theorem col_inj : Function.Injective (colMap : _ → Tensor F R C U) := by
  rintro ⟨⟨f,hf⟩,u⟩ ⟨⟨g,hg⟩,v⟩ h
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hf
  have he s (t : Ax C) : f s * ray u t = g s * ray v t := by
    simpa [colMap,slab] using congrFun (congrFun (congrFun h s) t) z0
  obtain rfl := ray_unique hx (he x)
  have : f = g := funext fun i => by simpa using he i (pick u)
  subst g; rfl

theorem row_inj : Function.Injective (rowMap : _ → Tensor F R C U) := by
  rintro ⟨u,⟨f,hf⟩⟩ ⟨v,⟨g,hg⟩⟩ h
  obtain ⟨x,hx⟩ := not_forall.mp hf
  have he (s : Ax R) t : f t * ray u s = g t * ray v s := by
    simpa [rowMap,slab,mul_comm] using congrFun (congrFun (congrFun h s) t) z0
  obtain rfl := ray_unique hx (fun i => he i (more x))
  have : f = g := funext fun i => by simpa using he (pick u) i
  subst g; rfl

theorem base_decomposition :
    (base : Set (Tensor F R C U)) =
    ({0} ∪ Set.range colMap) ∪ Set.range rowMap := by
  ext X
  constructor
  · rintro ⟨f,g,rfl,hp⟩
    by_cases h : (slab f g : Tensor F R C U) = 0
    · exact .inl (.inl h)
    have hf : f ≠ 0 := by rintro rfl; apply h; funext x y z; simp [slab]
    have hg : g ≠ 0 := by rintro rfl; apply h; funext x y z; simp [slab]
    by_cases hpg : InPlane g
    · obtain ⟨u,l,hl,he⟩ := normalize_ray hpg hg
      refine .inl (.inr ⟨(⟨fun x => f x*l,?_⟩,u),?_⟩)
      · obtain ⟨x,hx⟩ := Function.ne_iff.mp hf
        exact fun hz => mul_ne_zero hx hl (congrFun hz x)
      · funext x y z
        simp only [colMap,slab,he]
        ring
    · obtain ⟨u,l,hl,he⟩ := normalize_ray (hp.resolve_right hpg) hf
      refine .inr ⟨(u,⟨fun y => l*g y,?_⟩),?_⟩
      · obtain ⟨y,hy⟩ := not_forall.mp hpg
        exact fun hz => mul_ne_zero hl hy (hz y)
      · funext x y z
        simp only [rowMap,slab,he]
        ring
  · rintro ((he|⟨a,rfl⟩)|⟨a,rfl⟩)
    · rw [Set.mem_singleton_iff] at he; exact he.symm ▸ base_zero
    · exact ⟨_,_,rfl,.inr (ray_plane _)⟩
    · exact ⟨_,_,rfl,.inl (ray_plane _)⟩

theorem base_sep₁ :
    Disjoint ({0} : Set (Tensor F R C U)) (Set.range colMap) := by
  rw [Set.disjoint_left]
  rintro X hx ⟨⟨f,u⟩,rfl⟩
  rw [Set.mem_singleton_iff] at hx
  apply f.property
  funext x
  simpa [colMap,slab] using congrFun (congrFun (congrFun hx x) (pick u)) z0

theorem base_sep₂ :
    Disjoint (({0} : Set (Tensor F R C U)) ∪ Set.range colMap) (Set.range rowMap) := by
  rw [Set.disjoint_left]
  rintro X hx ⟨⟨u,g⟩,rfl⟩
  apply g.property
  intro c
  rcases hx with h | ⟨⟨f,v⟩,h⟩
  · rw [Set.mem_singleton_iff] at h
    simpa [rowMap,slab] using congrFun (congrFun (congrFun h (pick u)) (more c)) z0
  · have hv : ray v (more c) = 0 := rfl
    simpa [rowMap,colMap,slab,hv] using
      congrFun (congrFun (congrFun h.symm (pick u)) (more c)) z0

theorem count_compl {A : Type} [Fintype A] (p : A → Prop)
    [Fintype {a // p a}] [Fintype {a // ¬p a}] :
    (Fintype.card {a // ¬ p a} : ℤ) = Fintype.card A - (Fintype.card {a // p a} : ℤ) := by
  rw [Fintype.card_subtype_compl p, Nat.cast_sub]
  exact Fintype.card_le_of_injective _ (Subtype.val_injective (p := p))

theorem count_nz {A : Type} [Zero A] [Fintype A] [Fintype (NZ A)] :
    (Fintype.card (NZ A) : ℤ) = Fintype.card A - 1 := by
  simpa using count_compl (fun a : A => a = 0)

theorem count_plane [Fintype F] [Fintype C] :
    Fintype.card {g : Ax C → F // InPlane g} = Fintype.card F ^ 2 := by
  let e : (F × F) ≃ {g : Ax C → F // InPlane g} := {
    toFun := fun v => ⟨vec v.1 v.2,fun _ => rfl⟩
    invFun := fun g => (g.1 p0,g.1 p1)
    left_inv := fun _ => rfl
    right_inv := fun g => Subtype.ext g.property.expand.symm }
  rw [←Fintype.card_congr e,Fintype.card_prod,sq]

theorem count_base [Fintype F] [Fintype R] [Fintype C] [Fintype I] [∀ i,Fintype (U i)] :
    let q : ℤ := Fintype.card F
    ((base : Set (Tensor F R C U)).ncard : ℤ) =
      1 + (q+1) * (q^(Fintype.card R+2)-1) + (q+1) * (q^(Fintype.card C+2)-q^2) := by
  dsimp
  rw [base_decomposition, Set.ncard_union_eq base_sep₂, Set.ncard_union_eq base_sep₁,
    Set.ncard_singleton, Set.ncard_range_of_injective col_inj, Set.ncard_range_of_injective row_inj,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_prod,Fintype.card_prod]
  push_cast
  rw [count_nz, count_compl InPlane, count_plane]
  simp only [Fintype.card_fun,Ax,Fintype.card_option, add_assoc]
  push_cast
  ring

end
end FiniteFieldTensorExtrema
