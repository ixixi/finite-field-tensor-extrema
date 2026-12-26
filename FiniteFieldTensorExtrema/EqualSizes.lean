module
public import FiniteFieldTensorExtrema.Linear

/-! Compare the sizes of two explicit constructions in three equal dimensions. -/

@[expose] public section
namespace FiniteFieldTensorExtrema
noncomputable section

def equalSize (q : ℤ) (m : ℕ) := (q+1)*(q+2)*q^m - 2*q^2*(q+1) - 1

theorem equal_two (q : ℤ) :
    equalSize q 2 - q^(2*2) = q^3 - 1 := by
  unfold equalSize
  ring

theorem equal_binary :
    equalSize 2 2 = 23 ∧ (2:ℤ)^(2*2) = 16 ∧
    equalSize 2 3 = 71 ∧ (2:ℤ)^(2*3) = 64 ∧
    equalSize 2 4 = 167 ∧ (2:ℤ)^(2*4) = 256 := by
  norm_num [equalSize]

theorem equal_large {q : ℤ} {m : ℕ} (hq : 2 ≤ q)
    (hm : 4 ≤ m ∨ m = 3 ∧ 3 ≤ q) : equalSize q m < q^(2*m) := by
  have h : (q+1)*(q+2) ≤ q^m := by
    rcases hm with h | ⟨rfl,h⟩
    · have h₂ : 0 ≤ q^2*(q^2-4) := mul_nonneg (sq_nonneg _) (by nlinarith)
      exact le_trans (by nlinarith : (q+1)*(q+2) ≤ q^4)
        (pow_le_pow_right₀ (by omega : 1 ≤ q) h)
    · nlinarith [mul_nonneg (by omega : 0 ≤ q-3) (sq_nonneg q)]
  rw [two_mul,pow_add,equalSize]
  have h₂ : 0 ≤ 2*q^2*(q+1) := by positivity
  linarith only [h₂,mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ q^m)]

theorem three_sign {q : ℤ} {m : ℕ} (hq : 2 ≤ q) (hm : 2 ≤ m) :
    (q^(2*m) < equalSize q m ↔ m = 2 ∨ m = 3 ∧ q = 2) ∧
    (equalSize q m < q^(2*m) ↔ 4 ≤ m ∨ m = 3 ∧ 3 ≤ q) := by
  by_cases h : 4 ≤ m ∨ m = 3 ∧ 3 ≤ q
  · have := equal_large hq h
    omega
  have he : q^(2*m) < equalSize q m := by
    rcases (show m = 2 ∨ m = 3 ∧ q = 2 by omega) with rfl | ⟨rfl,rfl⟩
    · apply sub_pos.mp
      rw [equal_two]
      exact sub_pos.mpr (one_lt_pow₀ (by omega) (by decide))
    · norm_num [equalSize]
  omega

variable {F R C T : Type} [Field F] [Fintype F] [Fintype R] [Fintype C] [Fintype T]

/-- The quantities compared are realized at every origin and in every chart.
Only the singleton completion is required to satisfy the block condition. -/
theorem compare_families {m : ℕ} (hr : Fintype.card R + 2 = m)
    (hc : Fintype.card C + 2 = m) (ht : Fintype.card T + 1 = m)
    (A : Chart F R C (fun _ : Unit => T)) (D : Tensor F R C (fun _ : Unit => T))
    (g : Option F ≃ Option F) (hg : g ∈ projectivities F) :
    let S := A.place D (completion {g})
    let V := columnFamily F R C (fun _ : Unit => T)
    let q : ℤ := Fintype.card F
    A.supported D S ∧ CP S ∧ Noncentral S ∧ CP V ∧ Noncentral V ∧
      (S.ncard : ℤ) = equalSize q m ∧ (V.ncard : ℤ) = q^(2*m) ∧
      (V.ncard < S.ncard ↔ m = 2 ∨ m = 3 ∧ q = 2) ∧
      (S.ncard < V.ncard ↔ 4 ≤ m ∨ m = 3 ∧ 3 ≤ q) := by
  classical
  let q : ℤ := Fintype.card F
  have hq : 2 ≤ q := by unfold q; exact_mod_cast (Fintype.one_lt_card (α := F))
  have hg' : Realized ({g} : MapSet F) := by
    intro f hf
    rw [Finset.mem_singleton.mp hf]
    exact all_realized g hg
  obtain ⟨hs,hp,hn,he⟩ := A.construction D hg' (Finset.singleton_nonempty _)
  refine ⟨hs,hp,hn,columns_cp,columns_nc,?_⟩
  rw [he,← Int.ofNat_lt,← Int.ofNat_lt (n := Set.ncard (completion {g} :
      Set (Tensor F R C (fun _ : Unit => T)))),count_columns,hr,
    count_one hg' (Finset.card_singleton _),target_three_equal hr hc ht]
  exact ⟨rfl,rfl,three_sign hq (by omega)⟩

end
end FiniteFieldTensorExtrema
