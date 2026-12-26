module
public import FiniteFieldTensorExtrema.Graph

/-! Sharp weighted counting of the union of three-determined graphs.
An extra pair is counted with a weight depending on the number of
agreements of its graph with one fixed graph. -/

@[expose] public section
namespace FiniteFieldTensorExtrema
namespace Incidence

open Finset
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {G T : Finset (I ≃ J)} {q : ℕ} {x z w : I} {y : J} {f : I ≃ J}

def agreement (f g : I ≃ J) : Finset I := univ.filter fun u => g u = f u

def price (q k : ℤ) : ℤ := q*(q-1) + (q-1)*k + k*(k-1)

theorem price_identity (q : ℤ) (k : ℕ) (hk : k ≤ 2) :
    (q+1-k)*price q k = q*(q-1)*(q+1) := by
  have h : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases h with rfl | rfl | rfl <;> simp [price] <;> ring

omit [Fintype J] in
theorem at_three (hd : ThreeDetermined G) (hxz : x ≠ z) (hxw : x ≠ w) (hzw : z ≠ w)
    {g k : I ≃ J} (hg : g ∈ G) (hk : k ∈ G)
    (a : g x = k x) (b : g z = k z) (c : g w = k w) : g = k := by
  by_contra hn
  have hc : ({x,z,w} : Finset I).card = 3 := by
    rw [card_insert_of_notMem (by simp [hxz,hxw]),card_pair hzw]
  have hs : ({x,z,w} : Finset I) ⊆ univ.filter (fun u => g u = k u) := by
    intro u hu
    simp only [mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl|rfl <;> simp [a,b,c]
  have := (card_le_card hs).trans (hd _ hg _ hk hn)
  omega

theorem at_two (hq : 2 ≤ q) (hi : Fintype.card I = q+1) (hj : Fintype.card J = q+1)
    (hd : ThreeDetermined G) (hs : T ⊆ G) (hxz : x ≠ z) {v : J} (hvy : v ≠ y)
    (ha : ∀ g ∈ T, g x = y) (hb : ∀ g ∈ T, g z = v) :
    T.card ≤ q-1 := by
  have hw : 0 < ((univ : Finset I) \ {x,z}).card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,hi,card_pair hxz]
    omega
  obtain ⟨w,hw⟩ := card_pos.mp hw
  have hxw : x ≠ w := fun he => (mem_sdiff.mp hw).2 (by simp [he])
  have hzw : z ≠ w := fun he => (mem_sdiff.mp hw).2 (by simp [he])
  have hcard : ((univ : Finset J) \ {v,y}).card = q-1 := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,hj,card_pair hvy]
    omega
  rw [← hcard]
  refine card_le_card_of_injOn (fun g : I ≃ J => g w) ?_ ?_
  · intro g hg
    exact mem_sdiff.mpr ⟨mem_univ _,by simp [← ha g hg,← hb g hg,Ne.symm hxw,Ne.symm hzw]⟩
  · intro g hg k hk he
    exact at_three hd hxz hxw hzw (hs hg) (hs hk)
      ((ha g hg).trans (ha k hk).symm) ((hb g hg).trans (hb k hk).symm) he

/-- Only inputs outside the two forced disagreements can give a match. -/
def candidates (f : I ≃ J) (x : I) (y : J) := (univ : Finset I) \ {x,f.symm y}

omit [Fintype J] [DecidableEq J] in
theorem candidates_card (hi : Fintype.card I = q+1) (hy : f x ≠ y) :
    (candidates f x y).card = q-1 := by
  have h : x ≠ f.symm y := by simpa [Equiv.eq_symm_apply] using hy
  rw [candidates,card_sdiff_of_subset (subset_univ _),card_univ,hi,card_pair h]
  omega

omit [Fintype J] in
theorem candidates_filter (hy : f x ≠ y) {g : I ≃ J} (hg : g x = y) :
    ((candidates f x y).filter fun u => g u = f u) = agreement f g := by
  ext u
  simp only [candidates, agreement, mem_filter, mem_sdiff, mem_insert, mem_singleton,
    mem_univ,true_and]
  refine ⟨And.right, fun hu => ⟨?_,hu⟩⟩
  rintro (rfl | he)
  · exact hy (hu.symm.trans hg)
  · have hux : u = x := g.injective (by rw [hu,hg,he,Equiv.apply_symm_apply])
    exact hy (by rw [← hux,he,Equiv.apply_symm_apply])

omit [Fintype J] in
/-- Given the extra pair and a prescribed match, count all further matches. -/
theorem second_moment (hq : 2 ≤ q) (hi : Fintype.card I = q+1)
    (hd : ThreeDetermined G) (hs : T ⊆ G) (hy : f x ≠ y)
    (hz : z ∈ candidates f x y)
    (ha : ∀ g ∈ T, g x = y) (hb : ∀ g ∈ T, g z = f z) :
    ∑ g ∈ T, ((agreement f g).card - 1 : ℤ) ≤ (q : ℤ) - 2 := by
  let U := (candidates f x y).erase z
  have hu : (U.card : ℤ) = (q : ℤ) - 2 := by
    rw [show U = _ from rfl,card_erase_of_mem hz,candidates_card hi hy]
    omega
  let r (g : I ≃ J) (u : I) := g u = f u
  have hr (g) (hg : g ∈ T) : ((agreement f g).card : ℤ) - 1 =
      ((U.bipartiteAbove r g).card : ℤ) := by
    have he : U.bipartiteAbove r g = (agreement f g).erase z := by
      rw [← candidates_filter hy (ha g hg)]
      ext u; simp [bipartiteAbove,U,r,and_assoc]
    rw [he,card_erase_of_mem (by simp [agreement,hb g hg])]
    have : 0 < (agreement f g).card := card_pos.mpr ⟨z,by simp [agreement,hb g hg]⟩
    omega
  have hle (u) (h : u ∈ U) : (T.bipartiteBelow r u).card ≤ 1 := by
    have hxz : x ≠ z := fun he => (mem_sdiff.mp hz).2 (by simp [he])
    have hxu : x ≠ u := fun he => (mem_sdiff.mp (mem_erase.mp h).2).2 (by simp [he])
    apply card_le_one.mpr
    intro g hg k hk
    obtain ⟨hg,hgu⟩ := mem_filter.mp hg
    obtain ⟨hk,hku⟩ := mem_filter.mp hk
    exact at_three hd hxz hxu (mem_erase.mp h).1.symm (hs hg) (hs hk)
      ((ha g hg).trans (ha k hk).symm) ((hb g hg).trans (hb k hk).symm) (hgu.trans hku.symm)
  rw [sum_congr rfl hr,← hu,← Nat.cast_sum,sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
  exact Int.ofNat_le.mpr (by simpa using sum_le_sum hle)

/-- The total weight at a single extra pair. -/
theorem point_bound (hq : 2 ≤ q) (hi : Fintype.card I = q+1) (hj : Fintype.card J = q+1)
    (hd : ThreeDetermined G) (hy : f x ≠ y) :
    ∑ g ∈ G.filter (fun g => g x = y), price q (agreement f g).card ≤
      ((q : ℤ)-1) * ((q : ℤ)^3-q-1) := by
  let T := G.filter (fun g => g x = y)
  let A := candidates f x y
  let r (g : I ≃ J) (u : I) := g u = f u
  have ht : (T.card : ℤ) ≤ (q : ℤ) * (q - 1) := by
    have h : (T.card : ℤ) ≤ ((q * (q-1) : ℕ) : ℤ) :=
      Int.ofNat_le.mpr (through_bound hq hi hj hd x y)
    rwa [Nat.cast_mul,Int.ofNat_sub (by omega : 1 ≤ q),Nat.cast_one] at h
  have ha (z) (hz : z ∈ A) :
      ∑ g ∈ T.bipartiteBelow r z, ((q : ℤ)-1+((agreement f g).card-1 : ℤ)) ≤
      ((q : ℤ)-1)^2 + (q-2) := by
    let V := T.bipartiteBelow r z
    have h₀ : V ⊆ G := fun g hg => (mem_filter.mp (mem_filter.mp hg).1).1
    have h₁ : ∀ g ∈ V, g x = y := fun g hg => (mem_filter.mp (mem_filter.mp hg).1).2
    have h₂ : ∀ g ∈ V, g z = f z := fun g hg => (mem_filter.mp hg).2
    have hxz : x ≠ z := fun he => (mem_sdiff.mp hz).2 (by simp [he])
    have hvy : f z ≠ y := fun he => (mem_sdiff.mp hz).2 (by simp [← he])
    have hn : (V.card : ℤ) ≤ (q : ℤ) - 1 := by
      have := at_two hq hi hj hd h₀ hxz hvy h₁ h₂
      omega
    rw [sum_add_distrib,sum_const,nsmul_eq_mul]
    exact add_le_add (by rw [sq]; exact mul_le_mul_of_nonneg_right hn (by omega))
      (second_moment hq hi hd h₀ hy hz h₁ h₂)
  have hh (g : I ≃ J) (hg : g ∈ T) : price q (agreement f g).card =
      (q : ℤ)*(q-1) + ∑ _ ∈ A.bipartiteAbove r g,
        ((q : ℤ)-1+((agreement f g).card-1 : ℤ)) := by
    have he : A.bipartiteAbove r g = agreement f g := candidates_filter hy (mem_filter.mp hg).2
    rw [he,sum_const,nsmul_eq_mul,price]
    ring
  rw [sum_congr rfl hh,sum_add_distrib,sum_const,nsmul_eq_mul,
    sum_sum_bipartiteAbove_eq_sum_sum_bipartiteBelow r
      (fun g _ => ((q : ℤ)-1+((agreement f g).card-1 : ℤ)))]
  have ha' := sum_le_sum ha
  rw [sum_const,nsmul_eq_mul,show A.card = q-1 from candidates_card hi hy,
    Int.ofNat_sub (by omega : 1 ≤ q), Nat.cast_one] at ha'
  have ht' := mul_le_mul_of_nonneg_right ht
    (mul_nonneg (Int.natCast_nonneg q) (by omega : 0 ≤ (q : ℤ)-1))
  exact le_trans (add_le_add ht' ha') (by apply le_of_eq; ring)
end Incidence

open Incidence Finset

/-- A sharp graph-union bound, with equality for all projectivities
over a finite field, and also for a singleton. -/
theorem sharp_graph {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {G : Finset (I ≃ J)} {q h : ℕ} (hq : 2 ≤ q) (hi : Fintype.card I = q+1)
    (hj : Fintype.card J = q+1) (hne : G.Nonempty) (hd : ThreeDetermined G)
    (hcard : (graphUnion G).card = q + 1 + h) :
    (q : ℤ)*(q+1)*(G.card-1) ≤ ((q : ℤ)^3-q-1)*h := by
  classical
  obtain ⟨f,hf⟩ := hne
  let B := univ.image (fun x => (x,f x))
  have hb : B.card = q+1 :=
    (card_image_of_injective univ fun _ _ e => congrArg Prod.fst e).trans (card_univ.trans hi)
  have hs : B ⊆ graphUnion G := by
    intro p hp
    obtain ⟨x,_,rfl⟩ := mem_image.mp hp
    exact mem_graphUnion.mpr ⟨f,hf,rfl⟩
  let U := graphUnion G \ B
  have hu : U.card = h := by
    rw [show U = _ from rfl,card_sdiff_of_subset hs,hcard,hb]
    omega
  let r (g : I ≃ J) (p : I × J) := g p.1 = p.2
  let w (g : I ≃ J) (_ : I × J) := price q (agreement f g).card
  have right (p) (hp : p ∈ U) :
      ∑ g ∈ (G.erase f).bipartiteBelow r p, w g p ≤ ((q : ℤ)-1) * ((q : ℤ)^3-q-1) := by
    have hne : f p.1 ≠ p.2 := fun he => (mem_sdiff.mp hp).2
      (mem_image.mpr ⟨p.1,mem_univ _,Prod.ext rfl he⟩)
    exact point_bound hq hi hj (G := G.erase f)
      (fun g hg k hk => hd g (mem_erase.mp hg).2 k (mem_erase.mp hk).2) hne
  have left (g) (hg : g ∈ G.erase f) :
      ∑ p ∈ U.bipartiteAbove r g, w g p = (q : ℤ)*(q-1)*(q+1) := by
    have hin : (U.bipartiteAbove r g) =
        (univ.filter (fun x => ¬g x = f x)).image (fun x => (x,g x)) := by
      ext p
      constructor
      · intro hp
        obtain ⟨hu',he⟩ := mem_filter.mp hp
        refine mem_image.mpr ⟨p.1,mem_filter.mpr ⟨mem_univ _,?_⟩,Prod.ext rfl he⟩
        intro he'
        exact (mem_sdiff.mp hu').2 (mem_image.mpr ⟨p.1,mem_univ _,Prod.ext rfl (he'.symm.trans he)⟩)
      · intro hp
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
        refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_graphUnion.mpr
          ⟨g,(mem_erase.mp hg).2,rfl⟩,?_⟩,rfl⟩
        intro hm
        obtain ⟨z,_,he⟩ := mem_image.mp hm
        obtain rfl : z = x := congrArg Prod.fst he
        exact (mem_filter.mp hx).2 (congrArg Prod.snd he.symm)
    have hcnt : ((U.bipartiteAbove r g).card : ℤ) = (q : ℤ)+1-(agreement f g).card := by
      rw [hin,card_image_of_injective _ (fun _ _ he => congrArg Prod.fst he)]
      have ht := card_filter_add_card_filter_not (s := univ) (fun x => g x = f x)
      rw [card_univ,hi] at ht
      unfold agreement
      omega
    unfold w
    rw [sum_const,nsmul_eq_mul,hcnt]
    exact price_identity q _ (hd g (mem_erase.mp hg).2 f hf (mem_erase.mp hg).1)
  have hle := sum_le_sum right
  rw [← sum_sum_bipartiteAbove_eq_sum_sum_bipartiteBelow r w,sum_congr rfl left,
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,card_erase_of_mem hf,hu,
    Int.ofNat_sub (show 1 ≤ G.card from card_pos.mpr ⟨f,hf⟩),Nat.cast_one] at hle
  apply le_of_mul_le_mul_left _ (by omega : 0 < (q : ℤ)-1)
  linarith only [hle]

end FiniteFieldTensorExtrema
