module
public import FiniteFieldTensorExtrema.Transport

/-! Quantitative rigidity for subfamilies, with the origin and coordinates fixed. -/

@[expose] public section
namespace FiniteFieldTensorExtrema
noncomputable section
open scoped Classical
section Pair
open Finset
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

theorem pair_union (f g : A ≃ B) :
    (graphUnion {f,g}).card = Fintype.card A + (univ.filter fun x => g x ≠ f x).card := by
  classical
  let S := (univ : Finset A).image fun x => (x,f x)
  let T := (univ.filter fun x => g x ≠ f x).image fun x => (x,g x)
  have hs : S.card = Fintype.card A :=
    (card_image_of_injective _ fun _ _ e => congrArg Prod.fst e).trans card_univ
  have ht : T.card = (univ.filter fun x => g x ≠ f x).card :=
    card_image_of_injective _ fun _ _ e => congrArg Prod.fst e
  have hd : Disjoint S T := by
    rw [disjoint_left]
    rintro _ hx hy
    obtain ⟨x,_,rfl⟩ := mem_image.mp hx
    obtain ⟨y,hy0,he⟩ := mem_image.mp hy
    obtain rfl : y = x := congrArg Prod.fst he
    exact (mem_filter.mp hy0).2 (congrArg Prod.snd he)
  have he : graphUnion {f,g} = S ∪ T := by
    ext ⟨x,y⟩
    simp [S,T]
    grind
  rw [he,card_union_of_disjoint hd,hs,ht]

theorem two_extra {G : Finset (A ≃ B)} (hm : 1 < G.card) :
    Fintype.card A + 2 ≤ (graphUnion G).card := by
  classical
  obtain ⟨f,hf,g,hg,hne⟩ := one_lt_card.mp hm
  obtain ⟨x,hx⟩ : ∃ x, g x ≠ f x := by
    by_contra! hall
    exact hne (Equiv.ext hall).symm
  obtain ⟨y,hy⟩ := g.surjective (f x)
  have hxy : x ≠ y := by rintro rfl; exact hx hy
  have h₂ : 1 < (univ.filter fun z => g z ≠ f z).card :=
    one_lt_card.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩,
      y,mem_filter.mpr ⟨mem_univ _,hy ▸ f.injective.ne hxy⟩,hxy⟩
  have hs : graphUnion {f,g} ⊆ graphUnion G := by
    intro p hp
    obtain ⟨k,hk,he⟩ := mem_graphUnion.mp hp
    exact mem_graphUnion.mpr ⟨k,by
      simp only [mem_insert,mem_singleton] at hk
      rcases hk with rfl | rfl <;> assumption,he⟩
  apply le_trans _ (card_le_card hs)
  rw [pair_union]
  omega

end Pair

variable {F R C I : Type} {U : I → Type} [Field F] [Fintype I] [Fintype F]
variable {G : MapSet F} {S : Set (Tensor F R C U)}

theorem completion_labels (hG : Realized G) :
    labels (completion G : Set (Tensor F R C U)) = G := by
  ext g
  rw [mem_labels, label_iff hG]

omit [Fintype I] in
theorem labels_mono {T : Set (Tensor F R C U)} (hs : S ⊆ T) : labels S ⊆ labels T := by
  intro g hg
  obtain ⟨M,hm,he,hx⟩ := mem_labels.mp hg
  exact mem_labels.mpr ⟨M,hm,he,hs hx⟩

variable [Fintype R] [Fintype C] [∀ i,Fintype (U i)]

theorem fixed_labels (hf : Framed S) (hn : Noncentral S) (hp : CP S) (he : labels S = G) :
    S ⊆ completion G ∧ S.ncard ≤ (completion G : Set (Tensor F R C U)).ncard ∧
    (S.ncard = (completion G : Set (Tensor F R C U)).ncard ↔ S = completion G) := by
  subst G
  have hs := local_cover hf hn hp
  exact ⟨hs,Set.ncard_le_ncard hs,fun h => Set.eq_of_subset_of_ncard_le hs h.ge,
    fun h => congrArg Set.ncard h⟩

namespace Chart
variable (A : Chart F R C U) (D : Tensor F R C U)

theorem deficit [DecidableEq F] (hf : A.supported D S) (hn : Noncentral S) (hp : CP S) :
    let q : ℤ := Fintype.card F
    let G := labels (A.pull D S)
    let left : ℤ := loss q (excess q U) * extraPairs G
    let right : ℤ := q*(q+1)*(target F R C U - S.ncard)
    left ≤ right ∧
    (left = right ↔ S = A.place D (completion G) ∧ (G.card = 1 ∨ G = projectivities F)) := by
  let T := A.pull D S
  have ht : Framed T := (A.framed_iff D).mpr hf
  have hc : Noncentral T := (A.nc_iff D).mpr hn
  have hd : CP T := (A.cp_iff D).mpr hp
  obtain ⟨_,hle,heq⟩ := fixed_labels ht hc hd rfl
  obtain ⟨h₁,h₂⟩ := envelope (R := R) (C := C) (U := U)
    (labels_realized T) (labels_nonempty ht hc)
  have ht' : T.ncard = S.ncard := A.count D S
  have hq : 0 < (Fintype.card F : ℤ)*(Fintype.card F+1) := by positivity
  have h₃ := mul_le_mul_of_nonneg_left (sub_le_sub_left (Int.ofNat_le.mpr hle)
    (target F R C U)) hq.le
  dsimp only
  rw [← ht',← A.pull_eq]
  refine ⟨h₁.trans h₃,fun h => ?_,?_⟩
  · have he := le_antisymm h₃ (h.ge.trans h₁)
    have hh := sub_right_injective (mul_left_cancel₀ hq.ne' he)
    exact ⟨heq.mp (Int.ofNat_inj.mp hh.symm),h₂.mp (h.trans he.symm)⟩
  · rintro ⟨hh,hg⟩
    exact (h₂.mpr hg).trans (by rw [← heq.mpr hh])

theorem stability [DecidableEq F] (hf : A.supported D S) (hn : Noncentral S) (hp : CP S)
    (hi : ∃ i, Nonempty (U i))
    (hclose : let q : ℤ := Fintype.card F
              q*(q+1)*(target F R C U - S.ncard) < loss q (excess q U) * max 2 (q-1)) :
    ∃! g : Option F ≃ Option F, g ∈ projectivities F ∧ S ⊆ A.place D (completion {g}) := by
  let T := A.pull D S
  have ht : Framed T := (A.framed_iff D).mpr hf
  have hc : Noncentral T := (A.nc_iff D).mpr hn
  have hd : CP T := (A.cp_iff D).mpr hp
  have hq : 2 ≤ (Fintype.card F : ℤ) := by exact_mod_cast (Fintype.one_lt_card (α := F))
  have hb := (axis_cases hq).1 hi
  have hl := (loss_sign hq (B := excess (Fintype.card F) U)).1 (by linarith)
  have hh := lt_of_le_of_lt (A.deficit D hf hn hp).1 hclose
  have hs : (extraPairs (labels T) : ℤ) < max 2 ((Fintype.card F : ℤ) - 1) :=
    lt_of_mul_lt_mul_left hh hl.le
  have hne := labels_nonempty ht hc
  have hk := (graph_bounds Fintype.one_lt_card Fintype.card_option Fintype.card_option
    hne (labels_realized T).three (graph_count hne)).1
  have ht1 : (labels T).card = 1 := by
    have := Finset.card_pos.mpr hne
    by_contra he
    have hm : 1 < (labels T).card := by omega
    have hh₁ := hk hm
    have hh₂ := two_extra hm
    rw [Fintype.card_option,graph_count hne] at hh₂
    omega
  obtain ⟨g,hg⟩ := Finset.card_eq_one.mp ht1
  have hm : g ∈ labels T := by rw [hg]; simp
  refine ⟨g,⟨realized_subset (labels_realized T) hm,?_⟩,?_⟩
  · intro X hx
    obtain ⟨X,rfl⟩ := (A.position D).surjective X
    have hv := local_cover ht hc hd (show X ∈ T from hx)
    rw [hg] at hv
    exact ⟨X,hv,rfl⟩
  · rintro f ⟨hf',hh'⟩
    have hv : T ⊆ completion {f} := by
      rw [← A.pull_place D (completion {f})]
      exact Set.preimage_mono hh'
    have hr : Realized ({f} : MapSet F) := by
      intro u hu
      rw [Finset.mem_singleton.mp hu]
      exact all_realized f hf'
    have hk' := labels_mono hv hm
    rw [completion_labels hr,Finset.mem_singleton] at hk'
    exact hk'.symm

end Chart
end
end FiniteFieldTensorExtrema
