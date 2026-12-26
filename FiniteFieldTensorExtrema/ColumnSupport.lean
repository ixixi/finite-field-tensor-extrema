module
public import FiniteFieldTensorExtrema.Linear

/-! When can the two-column space satisfy the common block condition?
The answer is independent of the size comparison with singleton completions. -/

@[expose] public section
namespace FiniteFieldTensorExtrema
noncomputable section
open scoped Classical
variable {F R C I : Type} {U : I → Type} [Field F]

theorem columns_add (f g a b : Ax R → F) :
    (columns (f+a) (g+b) : Tensor F R C U) = columns f g + columns a b := by
  funext x y z
  simp only [columns,slab,Pi.add_apply]
  ring

theorem column_subspace :
    let V := columnFamily F R C U
    0 ∈ V ∧ (∀ X ∈ V, ∀ Y ∈ V, X+Y ∈ V) ∧ (∀ c : F, ∀ X ∈ V, c • X ∈ V) := by
  refine ⟨⟨(0,0),?_⟩,?_,?_⟩
  · funext x y z
    simp [columns,slab]
  · rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
    exact ⟨(a.1+b.1,a.2+b.2),columns_add _ _ _ _⟩
  · rintro c _ ⟨a,rfl⟩
    refine ⟨(c • a.1,c • a.2),?_⟩
    funext x y z
    simp [columns,slab]
    ring

theorem column_plane [IsEmpty R] :
    columnFamily F R C U = Set.range (embed : Block F → Tensor F R C U) := by
  ext X
  constructor
  · rintro ⟨⟨f,g⟩,rfl⟩
    refine ⟨⟨f p0,g p0,f p1,g p1⟩,?_⟩
    have hf : InPlane f := fun i => isEmptyElim i
    have hg : InPlane g := fun i => isEmptyElim i
    rw [embed_columns]
    exact congrArg₂ columns hf.expand.symm hg.expand.symm
  · rintro ⟨M,rfl⟩
    exact ⟨(vec M.a M.c,vec M.b M.d),(embed_columns _).symm⟩

variable [Fintype I]

namespace Chart
variable (A : Chart F R C U)

def imageBlock : Set (Tensor F R C U) := Set.range (fun M : Block F => A.e (embed M))

theorem imageBlock_add {X Y : Tensor F R C U} (hx : X ∈ A.imageBlock)
    (hy : Y ∈ A.imageBlock) : X+Y ∈ A.imageBlock := by
  obtain ⟨M,rfl⟩ := hx
  obtain ⟨N,rfl⟩ := hy
  refine ⟨⟨M.a+N.a,M.b+N.b,M.c+N.c,M.d+N.d⟩,?_⟩
  rw [← A.add]
  apply congrArg A.e
  funext x y z
  rcases x with _ | (_ | i) <;>
    simp [embed,Block.entry,vec] <;> ring

theorem imageBlock_sub (M N : Block F) :
    A.e (embed M) - A.e (embed N) ∈ A.imageBlock := by
  refine ⟨⟨M.a-N.a,M.b-N.b,M.c-N.c,M.d-N.d⟩,?_⟩
  rw [← A.sub]
  apply congrArg A.e
  funext x y z
  rcases x with _ | (_ | i) <;>
    simp [embed,Block.entry,vec] <;> ring

theorem count_imageBlock [Fintype F] :
    (A.imageBlock.ncard : ℤ) = (Fintype.card F : ℤ)^4 := by
  let e : Block F ≃ (F × F) × (F × F) :=
    ⟨fun M => ((M.a,M.b),(M.c,M.d)),
      fun p => ⟨p.1.1,p.1.2,p.2.1,p.2.2⟩,fun _ => rfl,fun _ => rfl⟩
  have hi : Function.Injective (fun M : Block F => A.e (embed M)) :=
    A.e.injective.comp embed_injective
  rw [imageBlock,Set.ncard_range_of_injective hi,Nat.card_congr e,Nat.card_eq_fintype_card]
  simp only [Fintype.card_prod,Nat.cast_mul]
  ring

/-- Vary any rows outside two reserved rows. Their minor can be fixed to 1
even after translation, forcing both points into the same affine block. -/
theorem spare_rows {D : Tensor F R C U} (hs : A.supported D (columnFamily F R C U))
    {i j : Ax R} (hij : i ≠ j) {f g : Ax R → F}
    (hfi : f i = 0) (hfj : f j = 0) (hgi : g i = 0) (hgj : g j = 0) :
    columns f g ∈ A.imageBlock := by
  let a := fun x : Ax R => D x p0 z0 + if x = i then 1 else 0
  let b := fun x : Ax R => D x p1 z0 + if x = j then 1 else 0
  have anchor (u v : Ax R → F) (hui : u i = a i) (huj : u j = a j)
      (hvi : v i = b i) (hvj : v j = b j) :
      ∃ M, columns u v = A.position D (embed M) := by
    rcases hs (columns u v) ⟨(u,v),rfl⟩ with h | h
    · have hh := h.minor i j p0 p1 z0
      simp [columns,slab,hui,huj,hvi,hvj,a,b,hij,hij.symm] at hh
    · exact h
  obtain ⟨N,hN⟩ := anchor a b rfl rfl rfl rfl
  obtain ⟨M,hM⟩ := anchor (f+a) (g+b) (by simp [hfi]) (by simp [hfj])
    (by simp [hgi]) (by simp [hgj])
  have he : columns f g = A.e (embed M) - A.e (embed N) := by
    rw [← A.sub,← A.diff D,hN.symm,hM.symm,columns_add,add_sub_cancel_right]
  rw [he]
  exact A.imageBlock_sub _ _

/-- Separate the first row, the second row and the remaining rows. -/
theorem columns_subset [Nonempty R] {D : Tensor F R C U}
    (hs : A.supported D (columnFamily F R C U)) :
    columnFamily F R C U ⊆ A.imageBlock := by
  rintro _ ⟨⟨f,g⟩,rfl⟩
  obtain ⟨i⟩ := ‹Nonempty R›
  let u := fun f : Ax R → F => (vec (f p0) 0 : Ax R → F)
  let v := fun f : Ax R → F => (vec 0 (f p1) : Ax R → F)
  let w := fun f : Ax R → F => f - (u f + v f)
  have hu : columns (u f) (u g) ∈ A.imageBlock :=
    A.spare_rows hs (show p1 ≠ more i by simp [p1,more]) rfl rfl rfl rfl
  have hv : columns (v f) (v g) ∈ A.imageBlock :=
    A.spare_rows hs (show p0 ≠ more i by simp [p0,more]) rfl rfl rfl rfl
  have hw : columns (w f) (w g) ∈ A.imageBlock := by
    apply A.spare_rows hs (show (p0 : Ax R) ≠ p1 by simp [p0,p1]) <;> simp [u,v,w]
  have he := A.imageBlock_add hw (A.imageBlock_add hu hv)
  rw [← columns_add,← columns_add] at he
  simpa [w] using he

end Chart

theorem column_support_iff [Fintype F] [Fintype R] [Fintype C] [∀ i, Fintype (U i)] :
    (∃ (A : Chart F R C U) (D : Tensor F R C U), A.supported D (columnFamily F R C U)) ↔
      Fintype.card R + 2 = 2 := by
  constructor
  · rintro ⟨A,D,hs⟩
    by_contra hn
    have : Nonempty R := Fintype.card_pos_iff.mp (by omega)
    have h := Int.ofNat_le.mpr (Set.ncard_le_ncard (A.columns_subset hs))
    rw [count_columns,Chart.count_imageBlock] at h
    have hq : 1 < (Fintype.card F : ℤ) := by exact_mod_cast Fintype.one_lt_card
    exact (pow_lt_pow_right₀ hq (by omega)).not_ge h
  · intro hr
    have : IsEmpty R := Fintype.card_eq_zero_iff.mp (by omega)
    refine ⟨Chart.refl,0,?_⟩
    rw [column_plane]
    rintro _ ⟨M,rfl⟩
    exact .inr ⟨M,(add_zero _).symm⟩

end
end FiniteFieldTensorExtrema
