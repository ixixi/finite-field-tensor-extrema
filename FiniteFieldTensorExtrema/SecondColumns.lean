module
public import FiniteFieldTensorExtrema.Incidence

/-! Three input positions with the fewest occupied cells. -/

@[expose] public section
namespace FiniteFieldTensorExtrema.Second

open Finset

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {G : Finset (I ≃ J)} {q h : ℕ} {x y z : I}

/-- The output symbols seen at one input. -/
def values (G : Finset (I ≃ J)) (x : I) := G.image (fun g => g x)

omit [Fintype I] [Fintype J] [DecidableEq I] in
theorem values_pos (hne : G.Nonempty) (x : I) : 1 ≤ (values G x).card :=
  card_pos.mpr (hne.image _)

theorem union_count (G : Finset (I ≃ J)) :
    (graphUnion G).card = ∑ x, (values G x).card := by
  have hm : Set.MapsTo Prod.fst (↑(graphUnion G) : Set (I × J)) (↑(univ : Finset I) : Set I) :=
    fun _ _ => mem_univ _
  rw [card_eq_sum_card_fiberwise hm]
  apply sum_congr rfl
  intro x _
  have he : (graphUnion G).filter (fun p => p.1 = x) =
      (values G x).image (fun y => (x,y)) := by
    ext p
    rcases p with ⟨a,b⟩
    by_cases h : a = x
    · subst a; simp [values]
    · simp [h,Ne.symm h]
  rw [he,card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]

/-- A lower bound on the area in terms of the three smallest column sizes. -/
theorem least_three (hq : 3 ≤ q) (hi : Fintype.card I = q+1)
    (hcard : (graphUnion G).card = q+1+h) :
    ∃ x y z : I, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      (values G x).card ≤ (values G y).card ∧
      (values G y).card ≤ (values G z).card ∧
      (values G x).card + (values G y).card + (q-1)*(values G z).card ≤ q+1+h := by
  let w (x : I) := (values G x).card
  obtain ⟨x,hx,h₁⟩ := exists_min_image (univ : Finset I) w
    (card_pos.mp (by rw [card_univ,hi]; omega))
  let U := (univ : Finset I).erase x
  have hu : U.card = q := by rw [show U = _ from rfl,card_erase_of_mem hx,card_univ,hi]; omega
  obtain ⟨y,hy,h₂⟩ := exists_min_image U w (card_pos.mp (by omega))
  let V := U.erase y
  have hv : V.card = q-1 := by rw [show V = _ from rfl,card_erase_of_mem hy,hu]
  obtain ⟨z,hz,h₃⟩ := exists_min_image V w (card_pos.mp (by omega))
  have hyx := (mem_erase.mp hy).1
  obtain ⟨hzy,hzu⟩ := mem_erase.mp hz
  refine ⟨x,y,z,hyx.symm,(mem_erase.mp hzu).1.symm,hzy.symm,
    h₁ y (mem_univ _),h₂ z hzu,?_⟩
  have hs := sum_le_sum h₃
  rw [sum_const,Nat.nsmul_eq_mul,hv] at hs
  have he : ∑ r, w r = q+1+h := (union_count G).symm.trans hcard
  have ha : (∑ r ∈ U, w r) + w x = q+1+h := (sum_erase_add univ w hx).trans he
  have hb : (∑ r ∈ V, w r) + w y = ∑ r ∈ U, w r := sum_erase_add U w hy
  change w x + w y + (q-1)*w z ≤ _
  omega

omit [Fintype J] in
theorem triple_count (hd : ThreeDetermined G) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    G.card ≤ (values G x).card * (values G y).card * (values G z).card := by
  rw [← card_product,← card_product]
  refine card_le_card_of_injOn (fun g : I ≃ J => ((g x,g y),g z)) ?_ ?_
  · intro g hg
    exact mem_product.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ hg,mem_image_of_mem _ hg⟩,
      mem_image_of_mem _ hg⟩
  · intro g hg k hk he
    obtain ⟨⟨ha,hb⟩,hc⟩ := (show (g x = k x ∧ g y = k y) ∧ g z = k z by
      simpa only [Prod.mk.injEq] using he)
    exact Incidence.at_three hd hxy hxz hyz hg hk ha hb hc

/-- The diagonal pairs among the two sets of outputs cannot occur. -/
theorem pair_count (hq : 2 ≤ q) (hi : Fintype.card I = q+1) (hj : Fintype.card J = q+1)
    (hd : ThreeDetermined G) (hxy : x ≠ y) :
    G.card + (q-1)*(values G x ∩ values G y).card ≤
      (q-1)*((values G x).card * (values G y).card) := by
  let f (g : I ≃ J) := (g x,g y)
  let U := values G x ∩ values G y
  let D := U.image (fun a => (a,a))
  have hdia : D.card = U.card :=
    card_image_of_injective U (fun _ _ h => congrArg Prod.fst h)
  have hs : G.image f ∪ D ⊆ values G x ×ˢ values G y := by
    intro p hp
    rcases mem_union.mp hp with ha | hb
    · obtain ⟨g,hg,rfl⟩ := mem_image.mp ha
      exact mem_product.mpr ⟨mem_image_of_mem _ hg,mem_image_of_mem _ hg⟩
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
      exact mem_product.mpr (mem_inter.mp ha)
  have he : Disjoint (G.image f) D := by
    rw [disjoint_left]
    intro p hp hd'
    obtain ⟨g,_,rfl⟩ := mem_image.mp hp
    obtain ⟨a,_,ha⟩ := mem_image.mp hd'
    exact g.injective.ne hxy ((congrArg Prod.fst ha).symm.trans (congrArg Prod.snd ha))
  have hb := card_le_card hs
  rw [card_union_of_disjoint he,hdia,card_product] at hb
  have hc : G.card ≤ (q-1)*(G.image f).card := by
    apply card_le_mul_card_image
    rintro ⟨u,v⟩ h
    obtain ⟨g,hg,hg'⟩ := mem_image.mp h
    have hvu : v ≠ u := by
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hg'
      exact g.injective.ne hxy.symm
    refine Incidence.at_two hq hi hj hd (filter_subset _ _) hxy hvu ?_ ?_
    · intro k hk; exact congrArg Prod.fst (mem_filter.mp hk).2
    · intro k hk; exact congrArg Prod.snd (mem_filter.mp hk).2
  have hle := Nat.mul_le_mul_left (q-1) hb
  rw [mul_add] at hle
  exact (Nat.add_le_add_right hc ((q-1)*U.card)).trans hle

theorem four_symbols (hi : Fintype.card I = 3+1) (hj : Fintype.card J = 3+1)
    (hd : ThreeDetermined G) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (ha : (values G x).card = 2) (hb : (values G y).card = 2)
    (hc : (values G z).card = 2) : G.card ≤ 6 := by
  have aux {u v : I} (huv : u ≠ v) (hu : (values G u).card = 2)
      (hv : (values G v).card = 2) (h : 0 < (values G u ∩ values G v).card) :
      G.card ≤ 6 := by
    have hh := pair_count (by decide : 2 ≤ 3) hi hj hd huv
    rw [hu,hv] at hh
    omega
  by_cases h : 0 < (values G x ∩ values G y).card
  · exact aux hxy ha hb h
  have hall : values G x ∪ values G y = univ := by
    apply eq_univ_of_card
    have := card_union_add_card_inter (values G x) (values G y)
    omega
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (values G z).card by omega)
  have : v ∈ values G x ∪ values G y := by rw [hall]; exact mem_univ _
  rcases mem_union.mp this with h | h
  · exact aux hxz ha hc (card_pos.mpr ⟨v,mem_inter.mpr ⟨h,hv⟩⟩)
  · exact aux hyz hb hc (card_pos.mpr ⟨v,mem_inter.mpr ⟨h,hv⟩⟩)

end FiniteFieldTensorExtrema.Second
