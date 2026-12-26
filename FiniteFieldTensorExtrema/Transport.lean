module
public import FiniteFieldTensorExtrema.SharpLocal
public import FiniteFieldTensorExtrema.Coordinates

/-! Extremizers at any origin and after any choice of bases in the factors. -/

@[expose] public section
namespace FiniteFieldTensorExtrema
noncomputable section
open scoped Classical
variable {F R C I : Type} {U : I → Type} [Field F] [Fintype I]
variable {S : Set (Tensor F R C U)}

/-- The large-excess branch occurs exactly when a remaining factor
has dimension at least two. -/
theorem axis_cases [∀ i,Fintype (U i)] {q : ℤ} (hq : 2 ≤ q) :
    ((∃ i, Nonempty (U i)) → q*(q-1) ≤ excess q U) ∧
    ((¬∃ i, Nonempty (U i)) → excess q U = 0) := by
  constructor
  · rintro ⟨i,hi⟩
    have hn (j : I) : 0 ≤ q^(Fintype.card (U j)+1) - q :=
      sub_nonneg.mpr (by
        simpa using pow_le_pow_right₀ (by omega : 1 ≤ q) (show 1 ≤ Fintype.card (U j)+1 by omega))
    have hp := pow_le_pow_right₀ (by omega : 1 ≤ q)
      (show 2 ≤ Fintype.card (U i) + 1 from Nat.succ_le_succ Fintype.card_pos)
    exact le_trans (by linarith)
      (Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i))
  · intro hn
    apply Finset.sum_eq_zero
    intro i _
    have hc : Fintype.card (U i) = 0 :=
      Nat.eq_zero_of_not_pos (fun h => hn ⟨i,Fintype.card_pos_iff.mp h⟩)
    simp [hc]

namespace Chart

variable (A : Chart F R C U) (D : Tensor F R C U)

theorem sub (X Y : Tensor F R C U) : A.e (X-Y) = A.e X - A.e Y := by
  rw [eq_sub_iff_add_eq,← A.add,sub_add_cancel]

theorem two_iff (X : Tensor F R C U) : Two (A.e X) ↔ Two X := by
  constructor
  · rintro ⟨P,Q,hp,hq,h⟩
    obtain ⟨P,rfl⟩ := A.e.surjective P
    obtain ⟨Q,rfl⟩ := A.e.surjective Q
    have he : X = P + Q := A.e.injective (by rw [A.add]; funext x y z; exact h x y z)
    exact ⟨P,Q,(A.simple _).mp hp,(A.simple _).mp hq,by rw [he]; intros; rfl⟩
  · rintro ⟨P,Q,hp,hq,h⟩
    have he : X = P + Q := funext fun x => funext fun y => funext fun z => h x y z
    exact ⟨_,_,(A.simple _).mpr hp,(A.simple _).mpr hq,by rw [he,A.add]; intros; rfl⟩

def position : Tensor F R C U ≃ Tensor F R C U where
  toFun X := A.e X + D
  invFun X := A.e.symm (X - D)
  left_inv X := by simp
  right_inv X := by simp

def pull (S : Set (Tensor F R C U)) := (A.position D) ⁻¹' S
def place (S : Set (Tensor F R C U)) := (A.position D) '' S

theorem pull_place (S : Set (Tensor F R C U)) : A.pull D (A.place D S) = S :=
  Set.preimage_image_eq _ (A.position D).injective

theorem pull_eq {T : Set (Tensor F R C U)} : A.pull D S = T ↔ S = A.place D T := by
  constructor
  · intro he
    rw [← he,place,pull,Set.image_preimage_eq _ (A.position D).surjective]
  · rintro rfl
    exact A.pull_place _ _

theorem count (S : Set (Tensor F R C U)) : (A.pull D S).ncard = S.ncard := by
  apply Set.ncard_congr (fun X _ => A.position D X) (fun _ h => h)
    (fun _ _ _ _ eq => (A.position D).injective eq)
  intro Y hY
  obtain ⟨X,rfl⟩ := (A.position D).surjective Y
  exact ⟨X,hY,rfl⟩

theorem diff (X Y : Tensor F R C U) :
    A.position D X - A.position D Y = A.e (X-Y) := by
  rw [A.sub]; exact add_sub_add_right_eq_sub _ _ _

theorem cp_iff : CP (A.pull D S) ↔ CP S := by
  constructor
  · intro h X hx Y hy
    obtain ⟨X,rfl⟩ := (A.position D).surjective X
    obtain ⟨Y,rfl⟩ := (A.position D).surjective Y
    rw [A.diff,A.two_iff]
    exact h X hx Y hy
  · intro h X hx Y hy
    exact (A.two_iff _).mp (by rw [← A.diff D]; exact h _ hx _ hy)

theorem nc_iff : Noncentral (A.pull D S) ↔ Noncentral S := by
  constructor
  · rintro h ⟨Z,hz⟩
    obtain ⟨Z,rfl⟩ := (A.position D).surjective Z
    refine h ⟨Z,fun X hx => ?_⟩
    exact (A.simple _).mp (by rw [← A.diff D]; exact hz _ hx)
  · rintro h ⟨Z,hz⟩
    refine h ⟨A.position D Z,fun X hx => ?_⟩
    obtain ⟨X,rfl⟩ := (A.position D).surjective X
    rw [A.diff,A.simple]
    exact hz X hx

def supported (S : Set (Tensor F R C U)) : Prop :=
  ∀ X ∈ S, Simple (X-D) ∨ ∃ M : Block F, X = A.position D (embed M)

theorem framed_iff : Framed (A.pull D S) ↔ A.supported D S := by
  have hs X : Simple (A.position D X - D) ↔ Simple X := by
    change Simple (A.e X + D - D) ↔ _
    rw [add_sub_cancel_right,A.simple]
  constructor
  · intro h X hx
    obtain ⟨X,rfl⟩ := (A.position D).surjective X
    rcases h X hx with h | ⟨M,he⟩
    · exact .inl ((hs X).mpr h)
    · exact .inr ⟨M,congrArg (A.position D) he⟩
  · intro h X hx
    rcases h _ hx with h | ⟨M,he⟩
    · exact .inl ((hs X).mp h)
    · exact .inr ⟨M,(A.position D).injective he⟩

theorem construction {G : MapSet F} (hG : Realized G) (hne : G.Nonempty) :
    A.supported D (A.place D (completion G)) ∧ CP (A.place D (completion G)) ∧
    Noncentral (A.place D (completion G)) ∧
    (A.place D (completion G)).ncard = (completion G : Set (Tensor F R C U)).ncard := by
  rw [← A.framed_iff,← A.cp_iff D,← A.nc_iff D,← A.count D (A.place D _),A.pull_place]
  exact ⟨completion_framed _,completion_cp _,completion_nc hG hne,rfl⟩

variable [Fintype F] [Fintype R] [Fintype C] [∀ i,Fintype (U i)]

theorem single_case (hf : A.supported D S) (hn : Noncentral S) (hp : CP S)
    (hi : ∃ i, Nonempty (U i)) :
    (S.ncard : ℤ) ≤ target F R C U ∧
    ((S.ncard : ℤ) = target F R C U ↔
      ∃ M : Block F, ∃ hm : M.det ≠ 0, S = A.place D (completion {M.project hm})) := by
  have hq : 2 ≤ (Fintype.card F : ℤ) := by exact_mod_cast (Fintype.one_lt_card (α := F))
  have hb := (axis_cases hq).1 hi
  have h := sharp_local ((A.framed_iff D).mpr hf) ((A.nc_iff D).mpr hn)
    ((A.cp_iff D).mpr hp) (by linarith)
  simp only [A.count,A.pull_eq] at h
  exact h

theorem all_case (hf : A.supported D S) (hn : Noncentral S) (hp : CP S)
    (hi : ¬∃ i, Nonempty (U i)) :
    let q : ℤ := Fintype.card F
    let n := target F R C U - loss q 0
    (S.ncard : ℤ) ≤ n ∧ ((S.ncard : ℤ) = n ↔ S = A.place D (completion (projectivities F))) := by
  have hq : 2 ≤ (Fintype.card F : ℤ) := by exact_mod_cast (Fintype.one_lt_card (α := F))
  have hb := (axis_cases hq).2 hi
  have h := full_local ((A.framed_iff D).mpr hf) ((A.nc_iff D).mpr hn)
    ((A.cp_iff D).mpr hp) (by rw [hb]; nlinarith)
  simp only [A.count,A.pull_eq,hb] at h
  exact h

end Chart
end
end FiniteFieldTensorExtrema
