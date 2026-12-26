module
public import FiniteFieldTensorExtrema.Counting
public import Mathlib.Data.Fintype.Perm

/-! Sharp extremal theorem when the nonsimple points share a two-by-two block. -/

@[expose] public section
namespace FiniteFieldTensorExtrema
noncomputable section
open scoped Classical
variable {F R C I : Type} {U : I → Type} [Field F] {G : MapSet F}

theorem realized_one {M : Block F} (hm : M.det ≠ 0) : Realized {M.project hm} := by
  intro g hg
  exact ⟨M,hm,(Finset.mem_singleton.mp hg).symm⟩

theorem shift_count (D : Tensor F R C U) (S : Set (Tensor F R C U)) :
    (shift D S).ncard = S.ncard := by
  rw [← Nat.card_coe_set_eq,← Nat.card_coe_set_eq S]
  exact Nat.card_congr (shiftEquiv D S).symm

theorem shift_back (D : Tensor F R C U) (S : Set (Tensor F R C U)) :
    shift D (shift (-D) S) = S := by
  ext X
  change X - D - -D ∈ S ↔ _
  simp

variable [Fintype I] {S : Set (Tensor F R C U)}

/-- After choosing an origin and coordinates, all nonsimple points
lie in the distinguished block. -/
def Framed (S : Set (Tensor F R C U)) : Prop :=
  ∀ X ∈ S, Simple X ∨ ∃ M : Block F, X = embed M

theorem completion_framed (G : MapSet F) :
    Framed (completion G : Set (Tensor F R C U)) := by
  rintro X (hx | ⟨M,_,_,he⟩)
  · exact .inl (shell_simple hx)
  · exact .inr ⟨M,he⟩

variable [Fintype F]

def labels (S : Set (Tensor F R C U)) : MapSet F :=
  Finset.univ.filter fun g => ∃ M : Block F, ∃ hm : M.det ≠ 0,
    M.project hm = g ∧ embed M ∈ S

omit [Fintype I] in
@[simp] theorem mem_labels {g : Option F ≃ Option F} :
    g ∈ labels S ↔ ∃ M : Block F, ∃ hm : M.det ≠ 0, M.project hm = g ∧ embed M ∈ S := by
  simp [labels]

omit [Fintype I] in
theorem labels_realized (S : Set (Tensor F R C U)) : Realized (labels S) := by
  intro g hg
  obtain ⟨M,hm,he,_⟩ := mem_labels.mp hg
  exact ⟨M,hm,he⟩

theorem labels_nonempty (hf : Framed S) (hn : Noncentral S) : (labels S).Nonempty := by
  by_contra hempty
  apply hn
  refine ⟨0,fun X hx => ?_⟩
  rw [sub_zero]
  rcases hf X hx with hs | ⟨M,rfl⟩
  · exact hs
  by_cases hm : M.det = 0
  · exact Block.simple hm
  exact (hempty ⟨_,mem_labels.mpr ⟨M,hm,rfl,hx⟩⟩).elim

/-- A single representative per observed class enforces the full forbidden graph. -/
theorem local_cover (hf : Framed S) (hn : Noncentral S) (hp : CP S) :
    S ⊆ completion (labels S) := by
  have hne := labels_nonempty hf hn
  intro X hx
  have hs : Simple X ∨ X ∈ core (labels S) := by
    rcases hf X hx with hs | ⟨M,rfl⟩
    · exact .inl hs
    by_cases hm : M.det = 0
    · exact .inl (Block.simple hm)
    · exact .inr ⟨M,hm,mem_labels.mpr ⟨M,hm,rfl,hx⟩,rfl⟩
  rcases hs with hs | h
  · left
    obtain ⟨g,hg⟩ := hne
    obtain ⟨M,hm,_,hy⟩ := mem_labels.mp hg
    by_cases ho : Off X
    · obtain ⟨u,v,i,w,rfl⟩ := off_normal hs hm (hp _ hy _ hx) ho
      refine .inr ⟨(⟨(u,v),?_⟩,⟨i,w⟩),rfl⟩
      intro f hf'
      obtain ⟨N,hn',rfl,hz⟩ := mem_labels.mp hf'
      exact mt (N.project_iff hn' u v).mp
        (cross_ne hn' (hp _ hz _ hx) ho (ray u) (ray v) (wire i w.1) (fun _ _ _ => rfl))
    · exact .inl (base_form hs hm (hp _ hy _ hx) ho)
  · exact .inr h

variable [Fintype R] [Fintype C] [∀ i,Fintype (U i)]

theorem local_bound (hf : Framed S) (hn : Noncentral S) (hp : CP S)
    (hB : (Fintype.card F : ℤ) * (Fintype.card F - 1) ≤ excess (Fintype.card F) U) :
    (S.ncard : ℤ) ≤ target F R C U := by
  obtain ⟨ha,hb,_⟩ := completion_optimal (R := R) (C := C) (labels_realized S)
    (labels_nonempty hf hn) hB
  exact le_trans (Int.ofNat_le.mpr (Set.ncard_le_ncard (local_cover hf hn hp))) (ha.trans hb)

theorem local_extrema (hf : Framed S) (hn : Noncentral S) (hp : CP S)
    (hB : (Fintype.card F : ℤ) * (Fintype.card F - 1) < excess (Fintype.card F) U) :
    (S.ncard : ℤ) ≤ target F R C U ∧
    ((S.ncard : ℤ) = target F R C U ↔
      ∃ M : Block F, ∃ hm : M.det ≠ 0, S = completion {M.project hm}) := by
  refine ⟨local_bound hf hn hp hB.le,?_,?_⟩
  · intro he
    have hsub := local_cover hf hn hp
    obtain ⟨ha,hb,hc⟩ := completion_optimal (R := R) (C := C) (labels_realized S)
      (labels_nonempty hf hn) hB.le
    have hu := ha.trans hb
    rw [← he] at hu
    have hfull := Set.eq_of_subset_of_ncard_le hsub (Int.ofNat_le.mp hu)
    have ho := (hc hB).mp (by rw [← hfull,he])
    obtain ⟨g,hg⟩ := Finset.card_eq_one.mp ho
    obtain ⟨M,hm,rfl⟩ := labels_realized S g (by rw [hg]; simp)
    exact ⟨M,hm,hfull.trans (by rw [hg])⟩
  · rintro ⟨M,hm,rfl⟩
    exact count_one (realized_one hm) (Finset.card_singleton _)

theorem translated_extrema (D : Tensor F R C U) (hf : Framed (shift (-D) S))
    (hn : Noncentral S) (hp : CP S)
    (hB : (Fintype.card F : ℤ) * (Fintype.card F - 1) < excess (Fintype.card F) U) :
    (S.ncard : ℤ) ≤ target F R C U ∧
    ((S.ncard : ℤ) = target F R C U ↔
      ∃ M : Block F, ∃ hm : M.det ≠ 0, S = shift D (completion {M.project hm})) := by
  have h := local_extrema hf (shift_nc _ hn) (shift_cp _ hp) hB
  rw [shift_count] at h
  refine ⟨h.1,fun he => ?_,?_⟩
  · obtain ⟨M,hm,he⟩ := h.2.mp he
    exact ⟨M,hm,by rw [← he,shift_back]⟩
  · rintro ⟨M,hm,rfl⟩
    rw [shift_count]
    exact count_one (realized_one hm) (Finset.card_singleton _)

end
end FiniteFieldTensorExtrema
