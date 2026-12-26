module
public import FiniteFieldTensorExtrema.PairBounds
public import FiniteFieldTensorExtrema.BinaryLine
public import FiniteFieldTensorExtrema.Second

/-! Sharp bound and exact containment threshold outside all one-label completions. -/

@[expose] public section
namespace FiniteFieldTensorExtrema
noncomputable section
open scoped Classical

section Graph
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {G : Finset (I ≃ J)} {q h : ℕ}

theorem multiple_line (hq : 2 ≤ q) (hi : Fintype.card I = q+1) (hj : Fintype.card J = q+1)
    (ht : 2 ≤ G.card) (hd : ThreeDetermined G) (hcard : (graphUnion G).card = q+1+h) :
    let z : ℤ := q
    let L := width z * (G.card-2)
    let H := rise z * (h-minExtra z)
    minExtra z ≤ h ∧ L ≤ H ∧
      (L = H ↔ ((h : ℤ) = minExtra z ∧ G.card = 2) ∨
        ((h : ℤ) = z*(z+1) ∧ (G.card : ℤ) = z^3-z)) := by
  have hne : G.Nonempty := Finset.card_pos.mp (by omega)
  have hh₁ := (graph_bounds hq hi hj hne hd hcard).1 ht
  have hh₂ := two_extra ht
  have hm : minExtra q ≤ h := by rw [minExtra]; omega
  dsimp only
  refine ⟨hm,?_⟩
  by_cases he : q = 2
  · subst q
    obtain ⟨hl,hg⟩ := binary_line hi hj ht hcard
    norm_num [width,rise,minExtra]
    omega
  · have hq3 : 3 ≤ q := by omega
    have hm' : minExtra q = (q : ℤ)-1 := max_eq_right (by omega)
    have hw' : width q = (q : ℤ)^2+1 := by rw [width,hm']; ring
    rw [hw',hm',rise]
    obtain ⟨hl,hg⟩ := second_line hq3 hi hj ht hd hcard
    refine ⟨hl,hg.trans ?_⟩
    have hp : q ≤ q^3 := by simpa using pow_le_pow_right₀ (show 1 ≤ q by omega) (by decide : 1 ≤ 3)
    have he₁ : (h : ℤ) = q-1 ↔ h = q-1 := by omega
    have he₂ : (h : ℤ) = q*((q : ℤ)+1) ↔ h = q*(q+1) := by exact_mod_cast Iff.rfl
    have he₃ : (G.card : ℤ) = (q : ℤ)^3-q ↔ G.card = q^3-q := by
      rw [← Nat.cast_pow, ← Int.ofNat_sub hp]
      exact Int.ofNat_inj
    rw [he₁,he₂,he₃]

end Graph

variable {F R C I : Type} {U : I → Type} [Field F] [Fintype I] [Fintype F] [DecidableEq F]
variable {S : Set (Tensor F R C U)}
variable [Fintype R] [Fintype C] [∀ i,Fintype (U i)]
namespace Chart
variable (A : Chart F R C U) (D : Tensor F R C U)

/-- The two ends are the closest possible pair and the full set of projectivities. -/
theorem multiple_deficit (hf : A.supported D S) (hn : Noncentral S) (hp : CP S)
    (ht : 2 ≤ (labels (A.pull D S)).card) :
    let G := labels (A.pull D S)
    let q : ℤ := Fintype.card F
    let B := excess q U
    let M := pairTarget q B (target F R C U)
    let h : ℤ := extraPairs G
    let L := pairLoss q B * (h-minExtra q)
    let H := width q * (M-S.ncard)
    minExtra q ≤ h ∧ L ≤ H ∧ (L = H ↔ S = A.place D (completion G) ∧
      ((h = minExtra q ∧ G.card = 2) ∨ G = projectivities F)) := by
  let G := labels (A.pull D S)
  let q : ℤ := Fintype.card F
  have hq : 2 ≤ q := by unfold q; exact_mod_cast (Fintype.one_lt_card (α := F))
  have hG : Realized G := labels_realized _
  obtain ⟨hm,h₁,h₂⟩ := multiple_line Fintype.one_lt_card Fintype.card_option
    Fintype.card_option ht hG.three (graph_count (Finset.card_pos.mp (by omega)))
  obtain ⟨h₃,h₄⟩ := A.labels_count D hf hn hp
  obtain ⟨h₅,h₆⟩ := gap_transfer hq h₃ h₁
  have hfull : ((extraPairs G : ℤ) = q*(q+1) ∧ (G.card : ℤ) = q^3-q) ↔ G = projectivities F := by
    obtain ⟨hx,hy,_⟩ := sharp_example (F := F)
    constructor
    · intro h
      exact Finset.eq_of_subset_of_card_le (realized_subset hG)
        (Int.ofNat_le.mp (hx.le.trans h.2.ge))
    · intro h
      rw [h]
      exact ⟨hy,hx⟩
  exact ⟨hm,h₅,h₆.trans (and_congr h₄ (h₂.trans (or_congr Iff.rfl hfull)))⟩

/-- Exact maximum among sets with at least two observed labels. -/
theorem multiple_max (hf : A.supported D S) (hn : Noncentral S) (hp : CP S)
    (hi : ∃ i, Nonempty (U i)) (ht : 2 ≤ (labels (A.pull D S)).card) :
    let G := labels (A.pull D S)
    let q : ℤ := Fintype.card F
    let M := pairTarget q (excess q U) (target F R C U)
    (S.ncard : ℤ) ≤ M ∧ ((S.ncard : ℤ) = M ↔ S = A.place D (completion G) ∧
      (extraPairs G : ℤ) = minExtra q ∧ G.card = 2) := by
  let G := labels (A.pull D S)
  let q : ℤ := Fintype.card F
  have hq : 2 ≤ q := by unfold q; exact_mod_cast (Fintype.one_lt_card (α := F))
  have hw := (width_pos hq).1
  have hl := pairLoss_pos hq ((axis_cases hq).1 hi)
  obtain ⟨hm,h₁,h₂⟩ := A.multiple_deficit D hf hn hp ht
  have hn' := mul_nonneg hl.le (sub_nonneg.mpr hm)
  dsimp only
  refine ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_right (hn'.trans h₁) hw),?_,?_⟩
  · intro he
    have hh : (extraPairs G : ℤ) = minExtra q := by
      rw [he,sub_self,mul_zero] at h₁
      exact sub_eq_zero.mp ((mul_eq_zero.mp (le_antisymm h₁ hn')).resolve_left hl.ne')
    have he' := h₂.mp (le_antisymm h₁ (by rw [he,sub_self,mul_zero]; exact hn'))
    refine ⟨he'.1,hh,?_⟩
    rcases he'.2 with h | h
    · exact h.2
    · change G = projectivities F at h
      rw [h,(sharp_example (F := F)).2.1] at hh
      exact (hw.ne' (sub_eq_zero.mpr hh)).elim
  · rintro ⟨he,hh,hg⟩
    have hb := (A.labels_count D hf hn hp).2.mpr he
    rw [hb,hh,hg,pairTarget]
    push_cast
    ring

/-- The threshold is sharp at every origin, independently of the chart. -/
theorem exact_threshold (hi : ∃ i, Nonempty (U i)) (k : ℤ) :
    let q : ℤ := Fintype.card F
    let M := pairTarget q (excess q U) (target F R C U)
    (∀ S : Set (Tensor F R C U), A.supported D S → Noncentral S → CP S →
      k ≤ (S.ncard : ℤ) → ∃! g : Option F ≃ Option F, g ∈ projectivities F ∧
        S ⊆ A.place D (completion {g})) ↔ M < k := by
  constructor
  · intro h
    obtain ⟨S,hf,hp,hn,_,_,he,hno⟩ := A.pair_example D
    by_contra! hk
    obtain ⟨g,⟨hg,hs⟩,_⟩ := h S hf hn hp (hk.trans he.ge)
    exact hno g hg hs
  · intro hk S hf hn hp hs
    apply (A.unique_iff D hf hn hp).mpr
    have hne := Finset.card_pos.mpr (labels_nonempty ((A.framed_iff D).mpr hf)
      ((A.nc_iff D).mpr hn))
    by_contra he
    have hh := (A.multiple_max D hf hn hp hi (by omega)).1
    exact hk.not_ge (hs.trans hh)

end Chart
end
end FiniteFieldTensorExtrema
