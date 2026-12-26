module
public import FiniteFieldTensorExtrema.Rigidity

/-! The smallest three-axis boundary case. -/

@[expose] public section
namespace FiniteFieldTensorExtrema
noncomputable section
open scoped Classical
variable {F : Type} [Field F] [Fintype F]

theorem single_excess {T : Type} [Fintype T] (ht : Fintype.card T = 1) (q : ℤ) :
    excess q (fun _ : Unit => T) = q*(q-1) := by
  simp only [excess,Fintype.sum_unique,ht]
  ring

abbrev BinaryCube (F : Type) := Tensor F Empty Empty (fun _ : Unit => Unit)

theorem binary_boundary (hq : Fintype.card F = 2) :
    let U := fun _ : Unit => Unit
    excess (Fintype.card F) U = 2 ∧ target F Empty Empty U = 23 ∧
    loss (Fintype.card F) (excess (Fintype.card F) U) = 7 ∧
    (completion (projectivities F) : Set (BinaryCube F)).ncard = 16 ∧
    ∀ S : Set (BinaryCube F), Framed S → Noncentral S → CP S → 21 ≤ S.ncard →
      ∃! g : Option F ≃ Option F, g ∈ projectivities F ∧ S ⊆ completion {g} := by
  let U := fun _ : Unit => Unit
  have hb : excess (Fintype.card F) U = 2 := by
    rw [single_excess (T := Unit) (by simp),hq]; norm_num
  have he : target F Empty Empty U = 23 := by
    rw [target,hb,hq]
    norm_num [size]
  have hd : loss (Fintype.card F) (excess (Fintype.card F) U) = 7 := by
    rw [hb,hq]; norm_num [loss]
  refine ⟨hb,he,hd,?_,?_⟩
  · have h := count_all (F := F) (U := U) (R := Empty) (C := Empty)
    dsimp only at h
    rw [he,hd] at h
    exact Int.ofNat_inj.mp (h.trans (by norm_num))
  · intro S hf hn hp hs
    have ha : Chart.refl.supported 0 S := by
      intro X hx
      simpa [Chart.position,Chart.refl] using hf X hx
    have h := Chart.stability Chart.refl 0 ha hn hp ⟨(),inferInstance⟩ (by
      dsimp only
      rw [he,hd,hq]
      omega)
    simpa [Chart.place,Chart.position,Chart.refl] using h

/-- The projectivity fixing infinity and adding c on the affine line. -/
def translation (c : F) : Option F ≃ Option F :=
  (⟨0,-1,1,c⟩ : Block F).project (by simp [Block.det])

omit [Fintype F] in
theorem translation_apply (c : F) (x : Option F) :
    translation c x = x.map (fun u => u + c) := by
  unfold translation
  rw [Block.project_iff]
  cases x <;> simp [Block.cross,PLine.x0,PLine.x1]
  ring

theorem translation_pair [DecidableEq F] :
    let G := ({translation (0 : F),translation 1} : MapSet F)
    Realized G ∧ G.card = 2 ∧ extraPairs G = Fintype.card F := by
  dsimp only
  have hn : translation (0 : F) ≠ translation 1 := by
    intro he
    have := DFunLike.congr_fun he (some 0)
    simp [translation_apply] at this
  refine ⟨?_,Finset.card_pair hn,?_⟩
  · intro g hg
    simp only [Finset.mem_insert,Finset.mem_singleton] at hg
    rcases hg with rfl | rfl
    · exact ⟨⟨0,-1,1,0⟩,by simp [Block.det],rfl⟩
    · exact ⟨⟨0,-1,1,1⟩,by simp [Block.det],rfl⟩
  · have he : (Finset.univ.filter fun x => translation (1 : F) x = translation 0 x)
        = {none} := by
      ext x
      cases x <;> simp [translation_apply]
    have hc := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun x => translation (1 : F) x = translation 0 x)
    rw [he,Finset.card_singleton,Finset.card_univ,Fintype.card_option] at hc
    rw [extraPairs,pair_union,Fintype.card_option]
    simp only [Ne]
    omega

theorem binary_twenty (hq : Fintype.card F = 2)
    (A : Chart F Empty Empty (fun _ : Unit => Unit)) (D : BinaryCube F) :
    let G := ({translation (0 : F),translation 1} : MapSet F)
    let S := A.place D (completion G)
    A.supported D S ∧ CP S ∧ Noncentral S ∧ S.ncard = 20 ∧
    ∀ g ∈ projectivities F, ¬S ⊆ A.place D (completion {g}) := by
  let G := ({translation (0 : F),translation 1} : MapSet F)
  obtain ⟨hG,ht,hh⟩ := translation_pair (F := F)
  have hne : G.Nonempty := Finset.card_pos.mp (ht ▸ (by decide : 0 < 2))
  obtain ⟨hf,hp,hn,hc⟩ := A.construction D hG hne
  refine ⟨hf,hp,hn,hc.trans ?_,?_⟩
  · have hx := count_completion (R := Empty) (C := Empty) (U := fun _ : Unit => Unit) hG hne
    obtain ⟨hb,he,_⟩ := binary_boundary hq
    rw [he,hb,ht,hh,hq] at hx
    omega
  · intro g hg hs
    have hsub : (completion G : Set (BinaryCube F)) ⊆ completion {g} := by
      rw [← A.pull_place D (completion G),← A.pull_place D (completion {g})]
      exact Set.preimage_mono hs
    have hr : Realized ({g} : MapSet F) := by
      intro f hf
      rw [Finset.mem_singleton.mp hf]
      exact all_realized g hg
    have hmono := Finset.card_le_card (labels_mono hsub)
    rw [completion_labels hG,completion_labels hr,ht,Finset.card_singleton] at hmono
    omega

end
end FiniteFieldTensorExtrema
