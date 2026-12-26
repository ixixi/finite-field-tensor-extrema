module
public import FiniteFieldTensorExtrema.Boundary

/-! Pairs of projectivities with minimum possible support. -/

@[expose] public section
namespace FiniteFieldTensorExtrema
noncomputable section
open scoped Classical
variable {F : Type} [Field F]

/-- Minimum number of extra cells for at least two labels. -/
def minExtra (q : ℤ) := max 2 (q-1)

/-- The completion size at the first possible pair. -/
def pairTarget (q B E : ℤ) := E - B * minExtra q + (q-1)

def dilation (c : F) (hc : c ≠ 0) : Option F ≃ Option F :=
  (⟨0,-c,1,0⟩ : Block F).project (by simp [Block.det,hc])

theorem dilation_apply (c : F) (hc : c ≠ 0) (x : Option F) :
    dilation c hc x = x.map (fun u => c * u) := by
  unfold dilation
  rw [Block.project_iff]
  cases x <;> simp [Block.cross,PLine.x0,PLine.x1]

variable [Fintype F] [DecidableEq F]

theorem dilation_pair (c : F) (hc : c ≠ 0) (h1 : c ≠ 1) :
    let G := ({dilation (1 : F) one_ne_zero,dilation c hc} : MapSet F)
    Realized G ∧ G.card = 2 ∧ extraPairs G = Fintype.card F - 1 := by
  dsimp only
  have hn : dilation (1 : F) one_ne_zero ≠ dilation c hc := by
    intro he
    have := DFunLike.congr_fun he (some 1)
    simp [dilation_apply,Ne.symm h1] at this
  refine ⟨?_,Finset.card_pair hn,?_⟩
  · intro g hg
    simp only [Finset.mem_insert,Finset.mem_singleton] at hg
    rcases hg with rfl | rfl
    · exact ⟨⟨0,-1,1,0⟩,by simp [Block.det],rfl⟩
    · exact ⟨⟨0,-c,1,0⟩,by simp [Block.det,hc],rfl⟩
  · have he : (Finset.univ.filter fun x => dilation c hc x = dilation 1 one_ne_zero x)
        = {none,some 0} := by
      ext x
      cases x with
      | none => simp [dilation_apply]
      | some x =>
        simp only [Finset.mem_filter,Finset.mem_univ,true_and,dilation_apply,
          Option.map_some,Option.some.injEq,Finset.mem_insert,Finset.mem_singleton]
        constructor
        · intro hh
          right
          by_contra hx
          exact h1 (mul_right_cancel₀ hx hh)
        · rintro (h|rfl)
          · contradiction
          · simp
    have hh := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun x => dilation c hc x = dilation 1 one_ne_zero x)
    rw [he,Finset.card_pair (by simp),Finset.card_univ,Fintype.card_option] at hh
    rw [extraPairs,pair_union,Fintype.card_option]
    simp only [Ne]
    omega

theorem minimum_pair :
    ∃ G : MapSet F, Realized G ∧ G.card = 2 ∧
      (extraPairs G : ℤ) = minExtra (Fintype.card F) := by
  by_cases h : Fintype.card F = 2
  · obtain ⟨hG,ht,hh⟩ := translation_pair (F := F)
    exact ⟨_,hG,ht,by rw [hh,h]; norm_num [minExtra]⟩
  · have hq := Fintype.one_lt_card (α := F)
    obtain ⟨c,hc,h1⟩ : ∃ c : F, c ≠ 0 ∧ c ≠ 1 := by
      by_contra! hn
      have hs : (Finset.univ : Finset F) ⊆ {0,1} := by
        intro c _
        by_cases hc : c = 0
        · simp [hc]
        · simp [hn c hc]
      have hh := Finset.card_le_card hs
      rw [Finset.card_univ,Finset.card_pair zero_ne_one] at hh
      omega
    obtain ⟨hG,ht,hh⟩ := dilation_pair c hc h1
    exact ⟨_,hG,ht,by rw [hh,minExtra]; omega⟩

end
end FiniteFieldTensorExtrema
