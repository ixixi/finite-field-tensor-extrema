module
public import FiniteFieldTensorExtrema.Classes

/-! A precise description of the simple points compatible with all prescribed blocks. -/

@[expose] public section
namespace FiniteFieldTensorExtrema
noncomputable section
open scoped Classical
variable {F R C I : Type} {U : I → Type} [Field F]
variable {G : MapSet F} {X : Tensor F R C U}

def shell (G : MapSet F) : Set (Tensor F R C U) :=
  base ∪ Set.range (leafMap G)

def completion (G : MapSet F) : Set (Tensor F R C U) :=
  shell G ∪ core G

theorem core_nonempty (hG : Realized G) (hne : G.Nonempty) :
    (core G : Set (Tensor F R C U)).Nonempty := by
  obtain ⟨g,hg⟩ := hne
  obtain ⟨M,hm,rfl⟩ := hG g hg
  exact ⟨embed M,M,hm,hg,rfl⟩

variable [Fintype I]

theorem shell_simple (hx : X ∈ shell G) : Simple X := by
  rcases hx with hx | ⟨⟨⟨⟨u,v⟩,_⟩,⟨i,w⟩⟩,rfl⟩
  · exact base_simple hx
  · exact leaf_simple (ray u) (ray v) i w.1

theorem shell_core (hx : X ∈ shell G) {Y : Tensor F R C U} (hy : Y ∈ core G) :
    Two (Y - X) := by
  obtain ⟨M,hm,hg,rfl⟩ := hy
  rcases hx with ⟨f,g,rfl,hp⟩ | ⟨⟨⟨⟨u,v⟩,h⟩,⟨i,w⟩⟩,rfl⟩
  · exact base_two M f g hp
  · apply leaf_two (ray_plane _) (ray_plane _)
    exact mt (M.project_iff hm u v).mpr (h _ hg)

/-- Testing a single representative already detects its entire forbidden graph. -/
theorem single_compatible {M : Block F} (hm : M.det ≠ 0) :
    X ∈ shell {M.project hm} ↔ Simple X ∧ Two (embed M - X) := by
  constructor
  · intro hx
    exact ⟨shell_simple hx, shell_core hx ⟨M,hm,Finset.mem_singleton_self _,rfl⟩⟩
  · rintro ⟨hs,ht⟩
    by_cases ho : Off X
    · obtain ⟨u,v,i,w,rfl⟩ := off_normal hs hm ht ho
      refine .inr ⟨(⟨(u,v),?_⟩,⟨i,w⟩),rfl⟩
      intro g hg
      rw [Finset.mem_singleton.mp hg]
      exact mt (M.project_iff hm u v).mp
        (cross_ne hm ht ho (ray u) (ray v) (wire i w.1) (fun _ _ _ => rfl))
    · exact .inl (base_form hs hm ht ho)

/-- The labels in the completion are exact even over an infinite field. -/
theorem label_iff (hG : Realized G) {g : Option F ≃ Option F} :
    (∃ M : Block F, ∃ hm : M.det ≠ 0,
      M.project hm = g ∧ embed M ∈ (completion G : Set (Tensor F R C U))) ↔ g ∈ G := by
  constructor
  · rintro ⟨M,hm,rfl,h | ⟨N,hn,hg,he⟩⟩
    · exact (embed_nonsimple hm (shell_simple h)).elim
    · obtain rfl := embed_injective he
      exact hg
  · intro hg
    obtain ⟨M,hm,rfl⟩ := hG g hg
    exact ⟨M,hm,rfl,.inr ⟨_,hm,hg,rfl⟩⟩

theorem compatible_iff (hG : Realized G) (hne : G.Nonempty) :
    X ∈ shell G ↔ Simple X ∧ ∀ Y ∈ core G, Two (Y - X) := by
  refine ⟨fun hx => ⟨shell_simple hx, fun _ => shell_core hx⟩,?_⟩
  rintro ⟨hs,hh⟩
  obtain ⟨Y,⟨M,hm,hg,rfl⟩⟩ := core_nonempty (R := R) (C := C) (U := U) hG hne
  have ht := hh _ ⟨M,hm,hg,rfl⟩
  by_cases ho : Off X
  · obtain ⟨u,v,i,w,rfl⟩ := off_normal hs hm ht ho
    refine .inr ⟨(⟨(u,v),?_⟩,⟨i,w⟩),rfl⟩
    intro g h
    obtain ⟨N,hn,rfl⟩ := hG g h
    exact mt (N.project_iff hn u v).mp
      (cross_ne hn (hh _ ⟨N,hn,h,rfl⟩) ho (ray u) (ray v) (wire i w.1) (fun _ _ _ => rfl))
  · exact .inl (base_form hs hm ht ho)

theorem completion_cp (G : MapSet F) :
    CP (completion G : Set (Tensor F R C U)) := by
  intro X hx Y hy
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact (shell_simple hx).sub (shell_simple hy)
  · simpa using (shell_core hx hy).neg
  · exact shell_core hy hx
  · obtain ⟨M,_,_,rfl⟩ := hx
    obtain ⟨N,_,_,rfl⟩ := hy
    exact embed_sub M N

/-- A singular translate at the origin and at the four matrix units
forces all four entries of the translating block to vanish. -/
theorem zero_pivots (D : Tensor F R C U) (hz : Simple (0 - D))
    (hh : ∀ a b c d, Simple (slab (vec a b) (vec c d) - D)) :
    D p0 p0 z0 = 0 ∧ D p0 p1 z0 = 0 ∧ D p1 p0 z0 = 0 ∧ D p1 p1 z0 = 0 := by
  have d := hz.minor p0 p1 p0 p1 z0
  have h a b c e := (hh a b c e).minor p0 p1 p0 p1 z0
  have u := h 1 0 1 0
  have v := h 1 0 0 1
  have w := h 0 1 1 0
  have t := h 0 1 0 1
  simp only [Pi.sub_apply,Pi.zero_apply,slab,delta_base,vec_p0,vec_p1] at d u v w t
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination d - t
  · linear_combination w - d
  · linear_combination v - d
  · linear_combination d - u

theorem no_center {S : Set (Tensor F R C U)} (h0 : (0 : Tensor F R C U) ∈ S)
    (hb : ∀ a b c d, slab (vec a b) (vec c d) ∈ S)
    {M : Block F} (hm : M.det ≠ 0) (he : embed M ∈ S) : Noncentral S := by
  rintro ⟨D,h⟩
  obtain ⟨ha,hb,hc,hd⟩ := zero_pivots D (h _ h0) (fun a b c d => h _ (hb a b c d))
  apply hm
  simpa [embed,Block.det,ha,hb,hc,hd] using (h _ he).minor p0 p1 p0 p1 z0

theorem completion_nc (hG : Realized G) (hne : G.Nonempty) :
    Noncentral (completion G : Set (Tensor F R C U)) := by
  obtain ⟨g,hg⟩ := hne
  obtain ⟨M,hm,rfl⟩ := hG g hg
  exact no_center (.inl (.inl base_zero))
    (fun a b c d => .inl (.inl ⟨_,_,rfl,.inl (fun _ => rfl)⟩))
    hm (.inr ⟨_,hm,hg,rfl⟩)

end
end FiniteFieldTensorExtrema
