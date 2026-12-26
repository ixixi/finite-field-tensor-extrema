module
public import FiniteFieldTensorExtrema.Completion
public import FiniteFieldTensorExtrema.Comparison

/-! The exact size of a completion and the cost of multiple projective classes. -/

@[expose] public section
namespace FiniteFieldTensorExtrema
noncomputable section
open scoped Classical
variable {F R C I : Type} {U : I → Type} [Field F] {G : MapSet F}

theorem base_leaf_sep (G : MapSet F) :
    Disjoint (base : Set (Tensor F R C U)) (Set.range (leafMap G)) := by
  rw [Set.disjoint_left]
  rintro X hx ⟨⟨⟨⟨u,v⟩,_⟩,⟨i,w⟩⟩,rfl⟩
  exact base_not_off hx (leaf_off u v i w)

theorem shell_core_sep [Fintype I] (G : MapSet F) :
    Disjoint (shell G : Set (Tensor F R C U)) (core G) := by
  rw [Set.disjoint_left]
  rintro X hx ⟨M,hm,_,rfl⟩
  exact embed_nonsimple hm (shell_simple hx)

variable [Fintype F] [DecidableEq F]

def extraPairs (G : MapSet F) : ℕ := (graphUnion G).card - (Fintype.card F + 1)

omit [Field F] in
theorem graph_count (hne : G.Nonempty) :
    (graphUnion G).card = Fintype.card F + 1 + extraPairs G := by
  obtain ⟨g,hg⟩ := hne
  apply (Nat.add_sub_of_le _).symm
  rw [← Fintype.card_option, ← Finset.card_univ]
  refine Finset.card_le_card_of_injOn (fun u => (u,g u)) ?_
    (fun _ _ _ _ he => congrArg Prod.fst he)
  exact fun u _ => mem_graphUnion.mpr ⟨g,hg,rfl⟩

variable [Fintype R] [Fintype C] [Fintype I] [∀ i,Fintype (U i)]

def target (F R C : Type) [Fintype F] {I : Type} [Fintype I]
    (U : I → Type) [∀ i,Fintype (U i)] [Fintype R] [Fintype C] : ℤ :=
  size (Fintype.card F) (Fintype.card R + 2) (Fintype.card C + 2) (excess (Fintype.card F) U)

theorem count_completion (hG : Realized G) (hne : G.Nonempty) :
    ((completion G : Set (Tensor F R C U)).ncard : ℤ) =
    target F R C U - extraPairs G * excess (Fintype.card F) U +
      ((G.card : ℤ)-1) * (Fintype.card F - 1) := by
  rw [completion,Set.ncard_union_eq (shell_core_sep G),shell,
    Set.ncard_union_eq (base_leaf_sep G),Nat.cast_add,Nat.cast_add,
    count_core hG,count_base,count_leaves,graph_count hne]
  unfold target size
  push_cast
  ring

theorem completion_optimal (hG : Realized G) (hne : G.Nonempty)
    (hB : (Fintype.card F : ℤ) * (Fintype.card F - 1) ≤ excess (Fintype.card F) U) :
    let q : ℤ := Fintype.card F
    let E := target F R C U
    let B := excess q U
    let n : ℤ := (completion G : Set (Tensor F R C U)).ncard
    n ≤ E - (B - q*(q-1))*extraPairs G ∧ E - (B - q*(q-1))*extraPairs G ≤ E ∧
    (q*(q-1) < B → (n = E ↔ G.card = 1)) := by
  dsimp only
  rw [count_completion hG hne]
  exact graph_optimal Fintype.one_lt_card Fintype.card_option Fintype.card_option
    hne hG.three (graph_count hne) _ _ hB

theorem count_one (hG : Realized G) (h1 : G.card = 1) :
    ((completion G : Set (Tensor F R C U)).ncard : ℤ) = target F R C U := by
  have hne : G.Nonempty := Finset.card_pos.mp (by omega)
  have hz := (graph_bounds Fintype.one_lt_card Fintype.card_option Fintype.card_option
    hne hG.three (graph_count hne)).2.2.mpr h1
  rw [count_completion hG hne]
  simp [h1,hz]

theorem excess_large {q : ℤ} (hq : 2 ≤ q) (i : I) (hi : 2 ≤ Fintype.card (U i)) :
    q * (q - 1) < excess q U := by
  have hn (j : I) : 0 ≤ q^(Fintype.card (U j)+1) - q :=
    sub_nonneg.mpr (by
      simpa using pow_le_pow_right₀ (by omega : 1 ≤ q)
        (show 1 ≤ Fintype.card (U j)+1 by omega))
  have hp := pow_lt_pow_right₀ (by omega : 1 < q) (show 2 < Fintype.card (U i)+1 by omega)
  exact lt_of_lt_of_le (by linarith)
    (Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i))

omit [DecidableEq F] in
theorem excess_of_large_axis (i : I) (hi : 2 ≤ Fintype.card (U i)) :
    (Fintype.card F : ℤ) * (Fintype.card F - 1) < excess (Fintype.card F) U :=
  excess_large (by exact_mod_cast (Fintype.one_lt_card (α := F))) i hi

end
end FiniteFieldTensorExtrema
