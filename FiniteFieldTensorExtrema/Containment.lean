module
public import FiniteFieldTensorExtrema.Pairs

/-! A one-label container exists exactly when the observed label set is a singleton. -/

@[expose] public section
namespace FiniteFieldTensorExtrema
noncomputable section
open scoped Classical
variable {F R C I : Type} {U : I → Type} [Field F] [Fintype I] [Fintype F]
variable {S : Set (Tensor F R C U)}
namespace Chart
variable (A : Chart F R C U) (D : Tensor F R C U)

theorem singleton_iff (hf : A.supported D S) (hn : Noncentral S) (hp : CP S)
    (g : Option F ≃ Option F) :
    g ∈ projectivities F ∧ S ⊆ A.place D (completion {g}) ↔ labels (A.pull D S) = {g} := by
  let T := A.pull D S
  have ht : Framed T := (A.framed_iff D).mpr hf
  have hc : Noncentral T := (A.nc_iff D).mpr hn
  have hd : CP T := (A.cp_iff D).mpr hp
  constructor
  · rintro ⟨hg,hs⟩
    have hv : T ⊆ completion {g} := by
      rw [← A.pull_place D (completion {g})]
      exact Set.preimage_mono hs
    have hr : Realized ({g} : MapSet F) := by
      intro u hu
      rw [Finset.mem_singleton.mp hu]
      exact all_realized g hg
    have hsub := labels_mono hv
    rw [completion_labels hr] at hsub
    exact Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_singleton]
      exact Finset.card_pos.mpr (labels_nonempty ht hc))
  · intro he
    refine ⟨realized_subset (labels_realized T) ?_,?_⟩
    · change g ∈ labels (A.pull D S)
      rw [he]; simp
    · intro X hx
      obtain ⟨X,rfl⟩ := (A.position D).surjective X
      have hv := local_cover ht hc hd (show X ∈ T from hx)
      rw [he] at hv
      exact ⟨X,hv,rfl⟩

theorem unique_iff (hf : A.supported D S) (hn : Noncentral S) (hp : CP S) :
    (∃! g : Option F ≃ Option F, g ∈ projectivities F ∧ S ⊆ A.place D (completion {g})) ↔
        (labels (A.pull D S)).card = 1 := by
  constructor
  · rintro ⟨g,hg,_⟩
    exact Finset.card_eq_one.mpr ⟨_,(A.singleton_iff D hf hn hp g).mp hg⟩
  · intro he
    obtain ⟨g,hg⟩ := Finset.card_eq_one.mp he
    refine ⟨g,(A.singleton_iff D hf hn hp g).mpr hg,?_⟩
    intro f hf'
    have hh := (A.singleton_iff D hf hn hp f).mp hf'
    exact Finset.singleton_inj.mp (hh.symm.trans hg)

theorem multiple_iff (hf : A.supported D S) (hn : Noncentral S) (hp : CP S) :
    (∀ g ∈ projectivities F, ¬S ⊆ A.place D (completion {g})) ↔
      2 ≤ (labels (A.pull D S)).card := by
  constructor
  · intro h
    have hne := Finset.card_pos.mpr (labels_nonempty ((A.framed_iff D).mpr hf)
      ((A.nc_iff D).mpr hn))
    by_contra ht
    obtain ⟨g,⟨hg,hg'⟩,_⟩ := (A.unique_iff D hf hn hp).mpr (by omega)
    exact h g hg hg'
  · intro ht g hg hs
    rw [(A.singleton_iff D hf hn hp g).mp ⟨hg,hs⟩,Finset.card_singleton] at ht
    omega

variable [Fintype R] [Fintype C] [∀ i,Fintype (U i)]

theorem pair_example [DecidableEq F] :
    let q : ℤ := Fintype.card F
    ∃ S : Set (Tensor F R C U), A.supported D S ∧ CP S ∧ Noncentral S ∧
      (labels (A.pull D S)).card = 2 ∧
      (extraPairs (labels (A.pull D S)) : ℤ) = minExtra q ∧
      (S.ncard : ℤ) = pairTarget q (excess q U) (target F R C U) ∧
      ∀ g ∈ projectivities F, ¬S ⊆ A.place D (completion {g}) := by
  obtain ⟨G,hG,ht,hh⟩ := minimum_pair (F := F)
  have hne : G.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨hf,hp,hn,hc⟩ := A.construction D hG hne
  refine ⟨_,hf,hp,hn,?_⟩
  rw [(A.multiple_iff D hf hn hp),A.pull_place,completion_labels hG,hc,
    count_completion hG hne,ht,hh]
  refine ⟨rfl,rfl,?_,le_rfl⟩
  unfold pairTarget
  push_cast
  ring

theorem labels_count [DecidableEq F] (hf : A.supported D S) (hn : Noncentral S) (hp : CP S) :
    let G := labels (A.pull D S)
    let q : ℤ := Fintype.card F
    let N := target F R C U - extraPairs G * excess q U + ((G.card : ℤ)-1)*(q-1)
    (S.ncard : ℤ) ≤ N ∧ ((S.ncard : ℤ) = N ↔ S = A.place D (completion G)) := by
  have ht := (A.framed_iff D).mpr hf
  have hc := (A.nc_iff D).mpr hn
  have hd := (A.cp_iff D).mpr hp
  obtain ⟨_,hl,he⟩ := fixed_labels ht hc hd rfl
  dsimp only
  rw [← count_completion (R := R) (C := C) (U := U) (labels_realized _)
    (labels_nonempty ht hc),← A.count D S,← A.pull_eq]
  exact ⟨Int.ofNat_le.mpr hl,Int.ofNat_inj.trans he⟩

end Chart
end
end FiniteFieldTensorExtrema
