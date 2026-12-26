module
public import FiniteFieldTensorExtrema.Containment

/-! A missing invertible label witnesses failure of affine closure. -/

@[expose] public section
namespace FiniteFieldTensorExtrema
noncomputable section
variable {F R C I : Type} {U : I → Type} [Field F] [Fintype I]

theorem missing_sum {G : MapSet F} {M : Block F} (hm : M.det ≠ 0)
    (hx : M.project hm ∉ G) :
    let S := (completion G : Set (Tensor F R C U))
    ∃ X ∈ S, ∃ Y ∈ S, X + Y = embed M ∧ X + Y ∉ S := by
  let X := (slab (vec M.a M.c) (vec 1 0) : Tensor F R C U)
  let Y := (slab (vec M.b M.d) (vec 0 1) : Tensor F R C U)
  have he : X + Y = embed M := (embed_columns _).symm
  refine ⟨X,.inl (.inl ⟨_,_,rfl,.inl (fun _ => rfl)⟩),
    Y,.inl (.inl ⟨_,_,rfl,.inl (fun _ => rfl)⟩),he,?_⟩
  rw [he]
  rintro (hs | ⟨N,hn,hg,he'⟩)
  · exact embed_nonsimple hm (shell_simple hs)
  · obtain rfl := embed_injective he'
    exact hx hg

/-- Even an additive change of coordinates and a translation cannot turn the
completion of a proper subset of projectivities into an affine subspace. -/
theorem Chart.not_affine [Fintype F] (A : Chart F R C U) (D : Tensor F R C U)
    {G : MapSet F} (hG : ¬projectivities F ⊆ G) :
    let S := A.place D (completion G)
    ∃ X ∈ S, ∃ Y ∈ S, ∃ Z ∈ S, X + Y - Z ∉ S := by
  obtain ⟨g,hg,hx⟩ := Finset.not_subset.mp hG
  obtain ⟨M,hm,rfl⟩ := all_realized g hg
  obtain ⟨X,hX,Y,hY,_,hn⟩ := missing_sum (R := R) (C := C) (U := U) hm hx
  refine ⟨_,⟨X,hX,rfl⟩,_,⟨Y,hY,rfl⟩,_,⟨0,.inl (.inl base_zero),rfl⟩,?_⟩
  have he : A.position D X + A.position D Y - A.position D 0 = A.position D (X+Y) := by
    have hz : A.e 0 = 0 := by simpa using A.sub (0 : Tensor F R C U) 0
    change A.e X + D + (A.e Y + D) - (A.e 0 + D) = A.e (X+Y) + D
    rw [A.add,hz]
    abel
  rw [he]
  rintro ⟨W,hW,h⟩
  exact hn ((A.position D).injective h ▸ hW)

theorem Chart.single_not_affine [Fintype F] (A : Chart F R C U) (D : Tensor F R C U)
    (g : Option F ≃ Option F) :
    let S := A.place D (completion {g})
    ∃ X ∈ S, ∃ Y ∈ S, ∃ Z ∈ S, X + Y - Z ∉ S := by
  classical
  apply A.not_affine
  intro h
  obtain ⟨G,hG,ht,_⟩ := minimum_pair (F := F)
  have he := Finset.card_le_card ((realized_subset hG).trans h)
  rw [ht,Finset.card_singleton] at he
  omega

end
end FiniteFieldTensorExtrema
