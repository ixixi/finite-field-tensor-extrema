module
public import FiniteFieldTensorExtrema.Sharpness

/-! An affine upper bound for every completion. Both endpoints are attained. -/

@[expose] public section
namespace FiniteFieldTensorExtrema
noncomputable section
open scoped Classical
open Finset

def loss (q B : ℤ) := q*(q+1)*(B-(q-1)^2)+(q-1)

theorem loss_sign {q B : ℤ} (hq : 2 ≤ q) :
    ((q-1)^2 ≤ B → 0 < loss q B) ∧ (B < (q-1)^2 → loss q B < 0) := by
  unfold loss
  constructor
  · intro h
    have := mul_nonneg (show 0 ≤ q*(q+1) by positivity) (sub_nonneg.mpr h)
    linarith
  · intro h
    have := mul_le_mul_of_nonneg_left (show B - (q-1)^2 ≤ -1 by omega)
      (show 0 ≤ q*(q+1) by positivity)
    nlinarith

variable {F R C I : Type} {U : I → Type} [Field F] [Fintype F]
variable [Fintype R] [Fintype C] [Fintype I] [∀ i,Fintype (U i)]
variable {G : MapSet F} {S : Set (Tensor F R C U)}

theorem envelope [DecidableEq F] (hG : Realized G) (hne : G.Nonempty) :
    let q : ℤ := Fintype.card F
    let Q := q*(q+1)
    let D := loss q (excess q U)
    let E := target F R C U
    let n : ℤ := (completion G : Set (Tensor F R C U)).ncard
    D*extraPairs G ≤ Q*(E-n) ∧
    (D*extraPairs G = Q*(E-n) ↔ G.card = 1 ∨ G = projectivities F) := by
  let q : ℤ := Fintype.card F
  have hq : 1 < q := by unfold q; exact_mod_cast (Fintype.one_lt_card (α := F))
  have h := sharp_graph Fintype.one_lt_card Fintype.card_option Fintype.card_option
    hne hG.three (graph_count hne)
  have he := (graph_ceiling Fintype.one_lt_card Fintype.card_option Fintype.card_option
    hne hG.three (graph_count hne)).2.2.1
  have hall : (G.card : ℤ) = q^3-q ↔ G = projectivities F := by
    have hc := (sharp_example (F := F)).1
    constructor
    · intro hh
      apply eq_of_subset_of_card_le (realized_subset hG)
      exact Int.ofNat_le.mp (hc.le.trans hh.ge)
    · rintro rfl; exact hc
  dsimp only
  rw [count_completion hG hne]
  unfold loss
  refine ⟨?_,?_⟩
  · have ht := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hq.le)
    unfold q at ht
    linarith only [ht]
  · rw [← hall,← he]
    constructor
    · intro hx
      apply mul_left_cancel₀ (sub_ne_zero.mpr hq.ne')
      unfold q
      linarith only [hx]
    · intro hx
      have ht := congrArg (fun n : ℤ => (q-1)*n) hx
      dsimp only [q] at ht
      linarith only [ht]

theorem count_all :
    let q : ℤ := Fintype.card F
    ((completion (projectivities F) : Set (Tensor F R C U)).ncard : ℤ) =
      target F R C U - loss q (excess q U) := by
  dsimp only
  rw [count_completion all_realized all_nonempty, (sharp_example (F := F)).1,
    (sharp_example (F := F)).2.1,loss]
  ring

theorem single_optimal (hG : Realized G) (hne : G.Nonempty)
    (hB : ((Fintype.card F : ℤ)-1)^2 ≤ excess (Fintype.card F) U) :
    let n : ℤ := (completion G : Set (Tensor F R C U)).ncard
    n ≤ target F R C U ∧ (n = target F R C U ↔ G.card = 1) := by
  have hq : 2 ≤ (Fintype.card F : ℤ) := by exact_mod_cast (Fintype.one_lt_card (α := F))
  have h := (envelope (R := R) (C := C) (U := U) hG hne).1
  have hl := (loss_sign hq).1 hB
  have hn := mul_nonneg hl.le (Int.natCast_nonneg (extraPairs G))
  have hp : 0 < (Fintype.card F : ℤ)*(Fintype.card F + 1) := by positivity
  dsimp only
  refine ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_right (hn.trans h) hp),fun he => ?_,
    fun h1 => count_one hG h1⟩
  rw [he,sub_self,mul_zero] at h
  have hz : extraPairs G = 0 := by
    by_contra hne'
    exact (mul_pos hl (by omega : (0:ℤ) < extraPairs G)).not_ge h
  exact (graph_bounds Fintype.one_lt_card Fintype.card_option Fintype.card_option
    hne hG.three (graph_count hne)).2.2.mp hz

theorem all_optimal (hG : Realized G) (hne : G.Nonempty)
    (hB : excess (Fintype.card F) U < ((Fintype.card F : ℤ)-1)^2) :
    let n : ℤ := (completion G : Set (Tensor F R C U)).ncard
    let q : ℤ := Fintype.card F
    let A := target F R C U - loss q (excess q U)
    n ≤ A ∧ (n = A ↔ G = projectivities F) := by
  have hq : 2 ≤ (Fintype.card F : ℤ) := by exact_mod_cast (Fintype.one_lt_card (α := F))
  obtain ⟨h,he⟩ := envelope (R := R) (C := C) (U := U) hG hne
  have hl := (loss_sign hq).2 hB
  have hh := (graph_ceiling Fintype.one_lt_card Fintype.card_option Fintype.card_option
    hne hG.three (graph_count hne)).1
  have hn := mul_le_mul_of_nonpos_left hh hl.le
  have hp : 0 < (Fintype.card F : ℤ)*(Fintype.card F + 1) := by positivity
  dsimp only
  refine ⟨?_,fun hx => ?_,?_⟩
  · apply le_of_mul_le_mul_left _ hp
    linarith only [hn,h]
  · rcases he.mp (le_antisymm h (by rw [hx]; linarith only [hn])) with h1 | hall
    · rw [count_one hG h1] at hx
      linarith
    · exact hall
  · rintro rfl; exact count_all

theorem sharp_local (hf : Framed S) (hn : Noncentral S) (hp : CP S)
    (hB : ((Fintype.card F : ℤ)-1)^2 ≤ excess (Fintype.card F) U) :
    (S.ncard : ℤ) ≤ target F R C U ∧
    ((S.ncard : ℤ) = target F R C U ↔
      ∃ M : Block F, ∃ hm : M.det ≠ 0, S = completion {M.project hm}) := by
  obtain ⟨hu,he⟩ := single_optimal (R := R) (C := C) (labels_realized S)
    (labels_nonempty hf hn) hB
  have hs := local_cover hf hn hp
  refine ⟨(Int.ofNat_le.mpr (Set.ncard_le_ncard hs)).trans hu,fun hx => ?_,?_⟩
  · have hfull := Set.eq_of_subset_of_ncard_le hs (Int.ofNat_le.mp (hu.trans hx.ge))
    obtain ⟨g,hg⟩ := card_eq_one.mp (he.mp (by rw [← hfull,hx]))
    obtain ⟨M,hm,rfl⟩ := labels_realized S g (by rw [hg]; simp)
    exact ⟨M,hm,hfull.trans (by rw [hg])⟩
  · rintro ⟨M,hm,rfl⟩
    exact count_one (realized_one hm) (card_singleton _)

theorem full_local (hf : Framed S) (hn : Noncentral S) (hp : CP S)
    (hB : excess (Fintype.card F) U < ((Fintype.card F : ℤ)-1)^2) :
    let q : ℤ := Fintype.card F
    let A := target F R C U - loss q (excess q U)
    (S.ncard : ℤ) ≤ A ∧ ((S.ncard : ℤ) = A ↔ S = completion (projectivities F)) := by
  obtain ⟨hu,he⟩ := all_optimal (R := R) (C := C) (labels_realized S)
    (labels_nonempty hf hn) hB
  have hs := local_cover hf hn hp
  refine ⟨(Int.ofNat_le.mpr (Set.ncard_le_ncard hs)).trans hu,fun hx => ?_,?_⟩
  · have hfull := Set.eq_of_subset_of_ncard_le hs (Int.ofNat_le.mp (hu.trans hx.ge))
    exact hfull.trans (congrArg completion (he.mp (by rw [← hfull,hx])))
  · rintro rfl; exact count_all

end
end FiniteFieldTensorExtrema
