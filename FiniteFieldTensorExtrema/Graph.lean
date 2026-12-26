module

public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! A union bound for graphs of bijections determined by three values. -/

public section

namespace FiniteFieldTensorExtrema

open Finset

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {G : Finset (I ≃ J)} {q h : ℕ}

/-- The forbidden pairs for a family of bijections. -/
@[expose] def graphUnion (G : Finset (I ≃ J)) : Finset (I × J) :=
  univ.filter fun p => ∃ g ∈ G, g p.1 = p.2

/-- Any three distinct inputs and the corresponding images determine a member. -/
@[expose] def ThreeDetermined (G : Finset (I ≃ J)) : Prop :=
  ∀ g ∈ G, ∀ f ∈ G, g ≠ f → (univ.filter fun x => g x = f x).card ≤ 2

omit [DecidableEq I] in
@[simp] theorem mem_graphUnion {p : I × J} :
    p ∈ graphUnion G ↔ ∃ g ∈ G, g p.1 = p.2 := by
  simp [graphUnion]

/-- Fixing one image leaves at most the choices for two further images. -/
theorem through_bound (hq : 2 ≤ q) (hi : Fintype.card I = q + 1)
    (hj : Fintype.card J = q + 1) (hd : ThreeDetermined G) (x : I) (y : J) :
    (G.filter fun g => g x = y).card ≤ q * (q - 1) := by
  have hc : 1 < (univ.erase x).card := by
    rw [card_erase_of_mem (mem_univ _), card_univ, hi]
    omega
  obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp hc
  have hux := (mem_erase.mp hu).1
  have hvx := (mem_erase.mp hv).1
  let S := univ.erase y
  have hs : S.card = q := by simp [S, hj]
  let T := S.sigma fun a => S.erase a
  have ht : T.card = q * (q - 1) := by
    dsimp [T]
    rw [card_sigma]
    have h : ∀ a ∈ S, (S.erase a).card = q - 1 :=
      fun a ha => (card_erase_of_mem ha).trans (by rw [hs])
    rw [sum_congr rfl h, sum_const, Nat.nsmul_eq_mul, hs]
  rw [← ht]
  refine card_le_card_of_injOn (fun g : I ≃ J => (⟨g u, g v⟩ : Σ _ : J, J)) ?_ ?_
  · intro g hg
    have hx := (mem_filter.mp hg).2
    exact mem_sigma.mpr ⟨mem_erase.mpr ⟨hx ▸ g.injective.ne hux, mem_univ _⟩,
      mem_erase.mpr ⟨g.injective.ne huv.symm, mem_erase.mpr ⟨hx ▸ g.injective.ne hvx, mem_univ _⟩⟩⟩
  · intro g hg f hf he
    obtain ⟨hg', hgx⟩ := mem_filter.mp hg
    obtain ⟨hf', hfx⟩ := mem_filter.mp hf
    have hu' : g u = f u := congrArg Sigma.fst he
    have hv' : g v = f v := congrArg (fun z : Σ _ : J, J => z.2) he
    by_contra hne
    have hthree : ({x, u, v} : Finset I).card = 3 := by
      rw [card_insert_of_notMem (by simp [Ne.symm hux, Ne.symm hvx]), card_pair huv]
    have hincl : ({x, u, v} : Finset I) ⊆ univ.filter (fun z => g z = f z) := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> simp [hgx, hfx, hu', hv']
    have := (card_le_card hincl).trans (hd g hg' f hf' hne)
    omega

/-- The excess of the union over one graph is zero exactly for a singleton.
Otherwise it is at least `q - 1`. The total number of extra graphs is at most
`q` times this excess. -/
theorem graph_bounds (hq : 2 ≤ q) (hi : Fintype.card I = q + 1)
    (hj : Fintype.card J = q + 1) (hne : G.Nonempty) (hd : ThreeDetermined G)
    (hcard : (graphUnion G).card = q + 1 + h) :
    (1 < G.card → q - 1 ≤ h) ∧ G.card - 1 ≤ q * h ∧ (h = 0 ↔ G.card = 1) := by
  classical
  obtain ⟨f, hf⟩ := hne
  let S := (univ : Finset I).image fun i => (i, f i)
  have hs : S.card = q + 1 :=
    (card_image_of_injective univ fun _ _ e => congrArg Prod.fst e).trans (card_univ.trans hi)
  have hsub : S ⊆ graphUnion G := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := mem_image.mp hz
    exact mem_graphUnion.mpr ⟨f, hf, rfl⟩
  let U := graphUnion G \ S
  have hu : U.card = h := by
    rw [show U = _ from rfl, card_sdiff_of_subset hsub, hcard, hs]
    omega
  let R : (I ≃ J) → I × J → Prop := fun g p => g p.1 = p.2
  have hdif : ∀ g ∈ G.erase f, q - 1 ≤ (bipartiteAbove R U g).card := by
    intro g hg
    obtain ⟨hgf, hg'⟩ := mem_erase.mp hg
    have hle := hd g hg' f hf hgf
    have hsum := card_filter_add_card_filter_not (s := univ) (fun x => g x = f x)
    rw [card_univ, hi] at hsum
    have hmin : q - 1 ≤ (univ.filter fun x => ¬ g x = f x).card := by omega
    refine hmin.trans (card_le_card_of_injOn (fun i => (i, g i)) ?_
      (fun _ _ _ _ e => congrArg Prod.fst e))
    intro i hit
    have hnot := (mem_filter.mp hit).2
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_graphUnion.mpr ⟨g, hg', rfl⟩, ?_⟩, rfl⟩
    intro hm
    obtain ⟨j, _, heq⟩ := mem_image.mp hm
    have hji : j = i := congrArg Prod.fst heq
    subst j
    exact hnot ((congrArg Prod.snd heq).symm)
  have hlow : 1 < G.card → q - 1 ≤ h := by
    intro hn
    obtain ⟨g, hg⟩ := card_pos.mp (show 0 < (G.erase f).card by
      rw [card_erase_of_mem hf]; omega)
    exact (hdif g hg).trans ((card_filter_le _ _).trans hu.le)
  have hdouble : (G.erase f).card * (q - 1) ≤ U.card * (q * (q - 1)) := by
    refine card_mul_le_card_mul R hdif ?_
    intro p _
    exact through_bound hq hi hj (G := G.erase f)
      (fun g hg k hk => hd g (mem_erase.mp hg).2 k (mem_erase.mp hk).2) p.1 p.2
  rw [card_erase_of_mem hf, hu, ← mul_assoc, mul_comm h q] at hdouble
  refine ⟨hlow, Nat.le_of_mul_le_mul_right hdouble (by omega), ?_⟩
  constructor
  · intro he
    have := card_pos.mpr (show G.Nonempty from ⟨f, hf⟩)
    by_contra hn
    have := hlow (by omega)
    omega
  · intro he
    have hsub' : graphUnion G ⊆ S := by
      intro p hp
      obtain ⟨g, hg, hgp⟩ := mem_graphUnion.mp hp
      have heq : g = f := card_le_one.mp he.le g hg f hf
      subst g
      exact mem_image.mpr ⟨p.1, mem_univ _, Prod.ext rfl hgp⟩
    have := card_le_card hsub'
    omega

/-- Cost of the forbidden pairs versus the reward from additional classes. -/
theorem graph_optimal (hq : 2 ≤ q) (hi : Fintype.card I = q + 1)
    (hj : Fintype.card J = q + 1) (hne : G.Nonempty) (hd : ThreeDetermined G)
    (hcard : (graphUnion G).card = q + 1 + h) (B E : ℤ)
    (hB : (q : ℤ) * (q - 1) ≤ B) :
    E - h * B + ((G.card : ℤ) - 1) * (q - 1) ≤ E - (B - q * (q - 1)) * h ∧
    E - (B - (q : ℤ) * (q - 1)) * h ≤ E ∧
    ((q : ℤ) * (q - 1) < B →
      (E - h * B + ((G.card : ℤ) - 1) * (q - 1) = E ↔ G.card = 1)) := by
  obtain ⟨_, hb, hz⟩ := graph_bounds hq hi hj hne hd hcard
  have hb' : (G.card : ℤ) - 1 ≤ q * (h : ℤ) := by
    have : ((G.card - 1 : ℕ) : ℤ) ≤ q * (h : ℤ) := by exact_mod_cast hb
    rwa [Int.ofNat_sub (show 1 ≤ G.card from card_pos.mpr hne)] at this
  have h1 := mul_le_mul_of_nonneg_right hb' (show (0 : ℤ) ≤ q - 1 by omega)
  have h2 := mul_nonneg (sub_nonneg.mpr hB) (show 0 ≤ (h : ℤ) by omega)
  refine ⟨by linarith, by linarith, fun hlt => ⟨?_, ?_⟩⟩
  · intro he
    apply hz.mp
    by_contra hn
    have := mul_pos (sub_pos.mpr hlt) (show 0 < (h : ℤ) by omega)
    linarith
  · intro he
    simp [he, hz.mpr he]

end FiniteFieldTensorExtrema
