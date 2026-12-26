module
public import FiniteFieldTensorExtrema.Incidence
public import FiniteFieldTensorExtrema.Local

/-! The complete set of projectivities attains the weighted incidence bound. -/

@[expose] public section
namespace FiniteFieldTensorExtrema
noncomputable section
open scoped Classical
open Finset

theorem graph_ceiling {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {G : Finset (I ≃ J)} {q h : ℕ} (hq : 2 ≤ q) (hi : Fintype.card I = q+1)
    (hj : Fintype.card J = q+1) (hne : G.Nonempty) (hd : ThreeDetermined G)
    (hcard : (graphUnion G).card = q+1+h) :
    (h : ℤ) ≤ (q : ℤ)*(q+1) ∧ (G.card : ℤ) ≤ (q : ℤ)^3-q ∧
    ((q : ℤ)*(q+1)*(G.card-1) = ((q : ℤ)^3-q-1)*h ↔
      G.card = 1 ∨ (G.card : ℤ) = (q : ℤ)^3-q) ∧
    ((G.card : ℤ) = (q : ℤ)^3-q → (h : ℤ) = (q : ℤ)*(q+1)) := by
  have hh : (h : ℤ) ≤ (q : ℤ)*(q+1) := by
    have hu := card_le_univ (graphUnion G)
    rw [Fintype.card_prod,hi,hj,hcard] at hu
    have hl : (q : ℤ)+1+h ≤ (q+1 : ℤ)*(q+1) := by exact_mod_cast hu
    linarith
  have hl := sharp_graph hq hi hj hne hd hcard
  have hq' : 2 ≤ (q : ℤ) := by omega
  have hp : 0 < (q : ℤ)*((q : ℤ)+1) := by positivity
  have hc : 0 < (q : ℤ)^3-q-1 := by
    have ht := mul_le_mul_of_nonneg_right (show (4:ℤ) ≤ (q : ℤ)^2 by nlinarith)
      (Int.natCast_nonneg q)
    linarith
  have hu := hl.trans (mul_le_mul_of_nonneg_left hh hc.le)
  have ht : (G.card : ℤ) ≤ (q : ℤ)^3-q := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [hu]
  have hfull (he : (G.card : ℤ) = (q : ℤ)^3-q) : (h : ℤ) = (q : ℤ)*(q+1) := by
    apply le_antisymm hh
    apply le_of_mul_le_mul_left _ hc
    rw [he] at hl
    linarith only [hl]
  refine ⟨hh,ht,⟨fun he => ?_,?_⟩,hfull⟩
  · by_cases hz : h = 0
    · exact .inl ((graph_bounds hq hi hj hne hd hcard).2.2.mp hz)
    right
    let k : ℤ := ((q : ℤ)-1)*h - (G.card - 1)
    have hk : (h : ℤ) = (q : ℤ)*(q+1)*k := by unfold k; linarith only [he]
    have hk1 : 1 ≤ k := by
      by_contra! hneg
      have ht' := mul_nonpos_of_nonneg_of_nonpos hp.le (show k ≤ 0 by omega)
      omega
    have hh' : (h : ℤ) = (q : ℤ)*(q+1) :=
      le_antisymm hh (by simpa only [mul_one,← hk] using mul_le_mul_of_nonneg_left hk1 hp.le)
    apply mul_left_cancel₀ hp.ne'
    rw [hh'] at he
    linarith only [he]
  · rintro (he|he)
    · rw [(graph_bounds hq hi hj hne hd hcard).2.2.mpr he,he]
      simp
    · rw [hfull he,he]; ring

variable {F : Type} [Field F]

/-- The leading entry of the first column is normalized to one. -/
def normal (u : Option F) (s l : F) : Block F :=
  match u with
  | none => ⟨0,-l,1,s⟩
  | some r => ⟨1,s,r,r*s+l⟩

theorem normal_det (u : Option F) (s l : F) : (normal u s l).det = l := by
  cases u <;> simp [normal,Block.det]; ring

def parametrized (p : Option F × F × NZ F) : Option F ≃ Option F :=
  (normal p.1 p.2.1 p.2.2.val).project (by rw [normal_det]; exact p.2.2.property)

theorem parametrized_inj : Function.Injective (parametrized (F := F)) := by
  rintro ⟨u,s,l⟩ ⟨v,t,k⟩ he
  obtain ⟨c,hc⟩ := (Block.project_eq_iff
    (M := normal u s l.1) (N := normal v t k.1)
    (by rw [normal_det]; exact l.2) (by rw [normal_det]; exact k.2)).mp he
  have ha := congrArg Block.a hc
  have hb := congrArg Block.b hc
  have hd := congrArg Block.c hc
  have he' := congrArg Block.d hc
  cases u <;> cases v <;> simp [normal,Block.scale] at ha hb hd he' ⊢
  · have cc : c.1 = 1 := hd.symm
    simp [cc] at hb he'
    exact ⟨he'.symm,Subtype.ext hb.symm⟩
  · exact c.2 ha.symm
  · have cc : c.1 = 1 := ha.symm
    simp [cc] at hb hd he'
    rw [hb,hd] at he'
    exact ⟨hd.symm,hb.symm,Subtype.ext (add_left_cancel he').symm⟩

variable [Fintype F]

def projectivities (F : Type) [Field F] [Fintype F] : MapSet F :=
  univ.filter fun g => ∃ M : Block F, ∃ hm : M.det ≠ 0, M.project hm = g

theorem all_realized : Realized (projectivities F) :=
  fun _ hg => (mem_filter.mp hg).2

theorem realized_subset {G : MapSet F} (hG : Realized G) : G ⊆ projectivities F :=
  fun g hg => mem_filter.mpr ⟨mem_univ _,hG g hg⟩

theorem all_nonempty : (projectivities F).Nonempty := by
  let M : Block F := ⟨1,0,0,1⟩
  have hm : M.det ≠ 0 := by simp [M,Block.det]
  exact ⟨_,mem_filter.mpr ⟨mem_univ _,M,hm,rfl⟩⟩

theorem all_lower :
    (Fintype.card F : ℤ)^3 - Fintype.card F ≤ ((projectivities F).card : ℤ) := by
  have hsub : univ.image (parametrized (F := F)) ⊆ projectivities F := by
    intro g hg
    obtain ⟨p,_,rfl⟩ := mem_image.mp hg
    exact mem_filter.mpr ⟨mem_univ _,_,by rw [normal_det]; exact p.2.2.property,rfl⟩
  have h := card_le_card hsub
  rw [card_image_of_injective _ parametrized_inj,card_univ,
    Fintype.card_prod,Fintype.card_prod,Fintype.card_option] at h
  apply le_trans _ (Int.ofNat_le.mpr h)
  push_cast
  rw [count_nz]
  apply le_of_eq
  ring

theorem sharp_example [DecidableEq F] :
    let q : ℤ := Fintype.card F
    let G := projectivities F
    (G.card : ℤ) = q^3-q ∧ (extraPairs G : ℤ) = q*(q+1) ∧
    q*(q+1)*(G.card-1) = (q^3-q-1)*extraPairs G ∧ graphUnion G = univ := by
  have hn := all_nonempty (F := F)
  obtain ⟨_,ht,he,hh⟩ := graph_ceiling Fintype.one_lt_card Fintype.card_option
    Fintype.card_option hn all_realized.three (graph_count hn)
  have h := le_antisymm ht all_lower
  refine ⟨h,hh h,he.mpr (.inr h),?_⟩
  apply eq_univ_of_card
  rw [graph_count hn,Fintype.card_prod,Fintype.card_option]
  apply Int.ofNat_inj.mp
  push_cast
  rw [hh h]
  ring

end
end FiniteFieldTensorExtrema
