module
public import FiniteFieldTensorExtrema.Graph

/-! The sharp line for at least two bijections on a three-by-three board. -/

public section
namespace FiniteFieldTensorExtrema
open Finset
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {G : Finset (I ≃ J)} {h : ℕ}

namespace BinaryLine

omit [Fintype I] [DecidableEq I] in
/-- The images of two distinct inputs determine a bijection onto three symbols. -/
theorem ext (hj : Fintype.card J = 3) {x u : I} (hxu : x ≠ u)
    {f g : I ≃ J} (hx : f x = g x) (hu : f u = g u) : f = g := by
  apply Equiv.ext
  intro z
  by_cases hzx : z = x
  · exact hzx ▸ hx
  by_cases hzu : z = u
  · exact hzu ▸ hu
  have hs : ((univ : Finset J) \ {f x, f u}).card ≤ 1 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, hj, card_pair (f.injective.ne hxu)]
  exact card_le_one.mp hs _ (by simp [hzx,hzu]) _ (by simp [hx,hu,hzx,hzu])

/-- After two graphs share a cell, the unused cells lie on its row and column.
The other graphs inject into pairs of newly occupied cells, one on each. -/
theorem shared (hi : Fintype.card I = 3) (hj : Fintype.card J = 3)
    {x : I} {y : J} (hs : 1 < (G.filter fun k => k x = y).card) :
    ∃ a b : ℕ, a ≤ 2 ∧ b ≤ 2 ∧ G.card ≤ 2 + a*b ∧ 5 + a + b = (graphUnion G).card := by
  obtain ⟨f,hf₀,g,hg₀,hfg⟩ := one_lt_card.mp hs
  obtain ⟨hf,hfx⟩ := mem_filter.mp hf₀
  obtain ⟨hg,hgx⟩ := mem_filter.mp hg₀
  have cover (u : I) (hu : u ≠ x) (v : J) (hv : v ≠ y) : v = f u ∨ v = g u := by
    have hne : f u ≠ g u := fun he => hfg (ext hj hu he (hfx.trans hgx.symm))
    have he : ({f u, g u} : Finset J) = univ.erase y := by
      refine eq_of_subset_of_card_le ?_ ?_
      · intro z hz
        rcases mem_insert.mp hz with rfl|hz
        · exact mem_erase.mpr ⟨hfx ▸ f.injective.ne hu,mem_univ _⟩
        obtain rfl := mem_singleton.mp hz
        exact mem_erase.mpr ⟨hgx ▸ g.injective.ne hu,mem_univ _⟩
      · rw [card_erase_of_mem (mem_univ _), card_univ, hj, card_pair hne]
    simpa only [mem_insert,mem_singleton] using
      (show v ∈ ({f u, g u} : Finset J) by rw [he]; exact mem_erase.mpr ⟨hv,mem_univ _⟩)
  have hthrough : (G.filter fun k => k x = y).card ≤ 2 := by
    obtain ⟨u,hu⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card I) x
    rw [← card_pair hfg]
    apply card_le_card
    intro k hk
    have hkx := (mem_filter.mp hk).2
    have hne : k u ≠ y := hkx ▸ k.injective.ne hu
    rcases cover u hu _ hne with he|he
    · exact mem_insert.mpr (.inl (ext hj hu he (hkx.trans hfx.symm)))
    · exact mem_insert.mpr (.inr (mem_singleton.mpr (ext hj hu he (hkx.trans hgx.symm))))
  let K := G.filter fun k => ¬k x = y
  let A := K.image fun k => k x
  let B := K.image fun k => k.symm y
  have ha : y ∉ A := by
    rintro hv
    obtain ⟨k,hk,he⟩ := mem_image.mp hv
    exact (mem_filter.mp hk).2 he
  have hb : x ∉ B := by
    rintro hu
    obtain ⟨k,hk,he⟩ := mem_image.mp hu
    exact (mem_filter.mp hk).2 (k.eq_symm_apply.mp he.symm)
  refine ⟨A.card,B.card,?_,?_,?_,?_⟩
  · have := card_le_univ (insert y A)
    rw [card_insert_of_notMem ha,hj] at this
    omega
  · have := card_le_univ (insert x B)
    rw [card_insert_of_notMem hb,hi] at this
    omega
  · have hk : K.card ≤ (A ×ˢ B).card := by
      refine card_le_card_of_injOn (fun k : I ≃ J => (k x,k.symm y)) ?_ ?_
      · intro k hk
        exact mem_product.mpr ⟨mem_image_of_mem _ hk,mem_image_of_mem _ hk⟩
      · intro k hk l _ he
        have hne : x ≠ k.symm y := fun he => (mem_filter.mp hk).2 (k.eq_symm_apply.mp he)
        apply ext hj hne (congrArg Prod.fst he)
        have he' : k.symm y = l.symm y := congrArg Prod.snd he
        rw [k.apply_symm_apply,he',l.apply_symm_apply]
    rw [← card_filter_add_card_filter_not (s := G) (fun k => k x = y), ← card_product]
    exact Nat.add_le_add hthrough hk
  · let S := univ.erase x ×ˢ univ.erase y
    let R := {x} ×ˢ insert y A
    let C := B ×ˢ {y}
    have hd : Disjoint S (R ∪ C) := by
      rw [disjoint_left]
      rintro ⟨u,v⟩ h h'
      simp [S,R,C] at h h'
      grind
    have hd' : Disjoint R C := by
      rw [disjoint_left]
      rintro ⟨u,v⟩ h h'
      simp [R,C] at h h'
      grind
    have hsub : S ∪ (R ∪ C) ⊆ graphUnion G := by
      rintro ⟨u,v⟩ hp
      simp only [S,R,C,mem_union,mem_product,mem_erase,mem_univ,and_true,mem_singleton,
        mem_insert] at hp
      apply mem_graphUnion.mpr
      rcases hp with ⟨hu,hv⟩ | ⟨rfl,hv⟩ | ⟨hu,rfl⟩
      · rcases cover u hu v hv with he|he
        · exact ⟨f,hf,he.symm⟩
        · exact ⟨g,hg,he.symm⟩
      · rcases hv with rfl|hv
        · exact ⟨f,hf,hfx⟩
        obtain ⟨k,hk,he⟩ := mem_image.mp hv
        exact ⟨k,(mem_filter.mp hk).1,he⟩
      · obtain ⟨k,hk,he⟩ := mem_image.mp hu
        exact ⟨k,(mem_filter.mp hk).1,k.eq_symm_apply.mp he.symm⟩
    have heq : graphUnion G = S ∪ (R ∪ C) := by
      refine Subset.antisymm ?_ hsub
      rintro ⟨u,v⟩ hp
      obtain ⟨k,hk,hkv⟩ := mem_graphUnion.mp hp
      change k u = v at hkv
      simp only [S,R,C,mem_union,mem_product,mem_erase,mem_univ,and_true,mem_singleton,
        mem_insert]
      by_cases hu : u = x
      · refine .inr (.inl ⟨hu,?_⟩)
        by_cases hv : v = y
        · exact .inl hv
        rw [hu] at hkv
        exact .inr (mem_image.mpr ⟨k,mem_filter.mpr ⟨hk,hkv.symm ▸ hv⟩,hkv⟩)
      by_cases hv : v = y
      · have he : k u = y := hkv.trans hv
        have hne : k x ≠ y := he ▸ k.injective.ne (Ne.symm hu)
        exact .inr (.inr ⟨mem_image.mpr
          ⟨k,mem_filter.mpr ⟨hk,hne⟩,(k.eq_symm_apply.mpr he).symm⟩,hv⟩)
      exact .inl ⟨hu,hv⟩
    rw [heq,card_union_of_disjoint hd,card_union_of_disjoint hd']
    simp only [S,R,C,card_product,card_erase_of_mem (mem_univ _),card_univ,hi,hj,
      card_singleton,card_insert_of_notMem ha,one_mul,mul_one]
    omega

end BinaryLine

/-- For at least two bijections on three symbols the number of graphs is at most
the excess of the occupied area over one graph. Equality occurs only at the two ends. -/
theorem binary_line (hi : Fintype.card I = 3) (hj : Fintype.card J = 3)
    (ht : 2 ≤ G.card) (hcard : (graphUnion G).card = 3+h) :
    G.card ≤ h ∧ (G.card = h ↔ (h = 2 ∧ G.card = 2) ∨ (h = 6 ∧ G.card = 6)) := by
  by_cases hs : ∃ (x : I) (y : J), 1 < (G.filter fun k => k x = y).card
  · obtain ⟨x,y,hxy⟩ := hs
    obtain ⟨a,b,ha,hb,h₁,h₂⟩ := BinaryLine.shared hi hj hxy
    have : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    rcases this with rfl | rfl | rfl <;> omega
  · have hle : (G ×ˢ (univ : Finset I)).card ≤ (graphUnion G).card := by
      refine card_le_card_of_injOn (fun p : (I ≃ J) × I => (p.2,p.1 p.2)) ?_ ?_
      · intro p hp
        exact mem_graphUnion.mpr ⟨p.1,(mem_product.mp hp).1,rfl⟩
      · rintro ⟨f,x⟩ hf ⟨g,y⟩ hg he
        obtain rfl : x = y := congrArg Prod.fst he
        have hc : (G.filter fun k => k x = g x).card ≤ 1 :=
          le_of_not_gt fun h => hs ⟨x,g x,h⟩
        exact Prod.ext (card_le_one.mp hc _
          (mem_filter.mpr ⟨(mem_product.mp hf).1,congrArg Prod.snd he⟩) _
          (mem_filter.mpr ⟨(mem_product.mp hg).1,rfl⟩)) rfl
    rw [card_product,card_univ,hi] at hle
    omega

end FiniteFieldTensorExtrema
