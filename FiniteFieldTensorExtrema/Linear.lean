module
public import FiniteFieldTensorExtrema.Transport

/-! A linear family showing why the hypothesis on the common block matters. -/

@[expose] public section
namespace FiniteFieldTensorExtrema
noncomputable section
variable {F R C I : Type} {U : I → Type} [Field F]

/-- The first two columns of the base slice are arbitrary. -/
def columnFamily (F R C : Type) {I : Type} (U : I → Type) [Field F] :
    Set (Tensor F R C U) :=
  Set.range (fun p : (Ax R → F) × (Ax R → F) => columns p.1 p.2)

theorem column_injective :
    Function.Injective (fun p : (Ax R → F) × (Ax R → F) =>
      (columns p.1 p.2 : Tensor F R C U)) := by
  intro a b h
  apply Prod.ext
  · funext x
    simpa [columns,slab] using congrFun (congrFun (congrFun h x) p0) z0
  · funext x
    simpa [columns,slab] using congrFun (congrFun (congrFun h x) p1) z0

theorem count_columns [Fintype F] [Fintype R] :
    ((columnFamily F R C U).ncard : ℤ) =
      (Fintype.card F : ℤ)^(2 * (Fintype.card R + 2)) := by
  classical
  rw [columnFamily,Set.ncard_range_of_injective column_injective,
    Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fun]
  simp only [Ax,Fintype.card_option,Nat.cast_mul,Nat.cast_pow,two_mul,pow_add]
  ring

variable [Fintype I]

theorem columns_cp : CP (columnFamily F R C U) := by
  rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
  exact columns_sub _ _ _ _

/-- The four diagonal corners already rule out every possible center. -/
theorem columns_nc : Noncentral (columnFamily F R C U) := by
  rintro ⟨D,hD⟩
  have h (a b : F) :
      (a-D p0 p0 z0) * (b-D p1 p1 z0) - D p0 p1 z0 * D p1 p0 z0 = 0 := by
    have hs := hD _ ⟨(vec a 0,vec 0 b),rfl⟩
    simpa [columns,slab] using hs.minor p0 p1 p0 p1 z0
  apply one_ne_zero (α := F)
  linear_combination h 1 1 - h 1 0 - h 0 1 + h 0 0

variable [Fintype F] [Fintype R]

theorem linear_example :
    ∃ S : Set (Tensor F R C U), CP S ∧ Noncentral S ∧
      (S.ncard : ℤ) = (Fintype.card F : ℤ)^(2 * (Fintype.card R + 2)) :=
  ⟨columnFamily F R C U,columns_cp,columns_nc,count_columns⟩

omit [Field F] in
/-- For three equal dimensions the one-class count has a simple expression. -/
theorem target_three_equal {T : Type} [Fintype C] [Fintype T] {m : ℕ}
    (hr : Fintype.card R + 2 = m) (hc : Fintype.card C + 2 = m)
    (ht : Fintype.card T + 1 = m) :
    let q : ℤ := Fintype.card F
    target F R C (fun _ : Unit => T) =
      (q+1) * (q+2) * q^m - 2 * q^2 * (q+1) - 1 := by
  simp only [target,size,excess,hr,hc,ht,Fintype.sum_unique]
  ring

/-- With three equal dimensions at least four the linear family exceeds the
    bound for every family supported on a common block. -/
theorem linear_outside {T : Type} [Fintype C] [Fintype T] {m : ℕ}
    (hr : Fintype.card R + 2 = m) (hc : Fintype.card C + 2 = m)
    (ht : Fintype.card T + 1 = m) (hm : 4 ≤ m) :
    let S := columnFamily F R C (fun _ : Unit => T)
    CP S ∧ Noncentral S ∧ (S.ncard : ℤ) = (Fintype.card F : ℤ)^(2*m) ∧
      target F R C (fun _ : Unit => T) < (S.ncard : ℤ) ∧
      ∀ A D, ¬Chart.supported A D S := by
  let q : ℤ := Fintype.card F
  have hq : 2 ≤ q := by unfold q; exact_mod_cast (Fintype.one_lt_card (α := F))
  have h₁ : (q+1) * (q+2) ≤ q^4 := by
    have h₂ : 0 ≤ q^2 * (q^2-4) := mul_nonneg (sq_nonneg _) (by nlinarith)
    nlinarith
  have h₃ := h₁.trans (pow_le_pow_right₀ (by omega : 1 ≤ q) hm)
  have hlt : target F R C (fun _ : Unit => T) <
      ((columnFamily F R C (fun _ : Unit => T)).ncard : ℤ) := by
    rw [count_columns,hr,target_three_equal hr hc ht,two_mul m,pow_add]
    change (q+1) * (q+2) * q^m - 2 * q^2 * (q+1) - 1 < q^m * q^m
    have h₄ : 0 ≤ 2 * q^2 * (q+1) := by positivity
    linarith only [h₄,mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ q^m)]
  refine ⟨columns_cp,columns_nc,by rw [count_columns,hr],hlt,fun A D hs => ?_⟩
  have hT : Nonempty T := Fintype.card_pos_iff.mp (by omega)
  exact hlt.not_ge (A.single_case D hs columns_nc columns_cp ⟨(),hT⟩).1

theorem binary_four (hq : Fintype.card F = 2) :
    let U := fun _ : Unit => Fin 3
    target F (Fin 2) (Fin 2) U = 167 ∧
      ∃ S : Set (Tensor F (Fin 2) (Fin 2) U), CP S ∧ Noncentral S ∧
        S.ncard = 256 ∧ ∀ A D, ¬Chart.supported A D S := by
  have hr : Fintype.card (Fin 2) + 2 = 4 := by simp
  have ht : Fintype.card (Fin 3) + 1 = 4 := by simp
  obtain ⟨hp,hn,hc,_,ho⟩ := linear_outside (F := F) hr hr ht le_rfl
  refine ⟨?_,_,hp,hn,?_,ho⟩
  · norm_num [target_three_equal hr hr ht,hq]
  · norm_num [hq] at hc
    exact_mod_cast hc

end
end FiniteFieldTensorExtrema
