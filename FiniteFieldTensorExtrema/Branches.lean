module
public import FiniteFieldTensorExtrema.Base

/-! The extra-axis strata of the completion associated with forbidden graphs. -/

@[expose] public section
namespace FiniteFieldTensorExtrema
noncomputable section
open scoped Classical
variable {F R C I : Type} {U : I → Type} [Field F]

abbrev MapSet (F : Type) := Finset (Option F ≃ Option F)
def Allowed (G : MapSet F) (p : Option F × Option F) : Prop :=
  ∀ g ∈ G, g p.1 ≠ p.2

abbrev Move (F T : Type) [Field F] := {v : Option T → F // ¬∀ t, v (some t) = 0}
abbrev Extra (F : Type) [Field F] {I : Type} (U : I → Type) := Σ i, Move F (U i)

def leafMap (G : MapSet F) (d : {p // Allowed G p} × Extra F U) : Tensor F R C U :=
  leaf (ray d.1.1.1) (ray d.1.1.2) d.2.1 d.2.2.1

theorem leaf_off (u v : Option F) (i : I) (w : Move F (U i)) :
    Off (leaf (ray u) (ray v) i w.1 : Tensor F R C U) := by
  obtain ⟨t, ht⟩ := not_forall.mp w.property
  exact ⟨pick u,pick v,_,pin_off i t,by simp [leaf,ht]⟩

theorem leaf_inj (G : MapSet F) :
    Function.Injective (leafMap G : _ → Tensor F R C U) := by
  rintro ⟨⟨⟨u,v⟩,h⟩,⟨i,⟨w,hw⟩⟩⟩ ⟨⟨⟨u',v'⟩,h'⟩,⟨j,⟨w',hw'⟩⟩⟩ he
  obtain ⟨t, ht⟩ := not_forall.mp hw
  have eq (x : Ax R) (y : Ax C) z : ray u x * ray v y * wire i w z =
      ray u' x * ray v' y * wire j w' z :=
    congrFun (congrFun (congrFun he x) y) z
  have hij : i = j := by
    by_contra hn
    exact ht (by simpa [wire_other hn] using eq (pick u) (pick v) (pin i (some t)))
  subst j
  have hh (x : Ax R) (y : Ax C) : ray u x * ray v y * w (some t) =
      ray u' x * ray v' y * w' (some t) :=
    by simpa using eq x y (pin i (some t))
  have hu : u = u' := by
    refine ray_unique (R := R) (v := u') (b := ray v' (pick v : Ax C) * w' (some t)) ht ?_
    intro x
    simpa [mul_comm,mul_left_comm,mul_assoc] using hh x (pick v)
  subst u'
  have hv : v = v' := by
    refine ray_unique (R := C) (v := v') (b := w' (some t)) ht ?_
    intro y
    simpa [mul_comm] using hh (pick u) y
  subst v'
  have hew : w = w' := funext fun a => by simpa using eq (pick u) (pick v) (pin i a)
  subst w'; rfl

theorem off_normal {X : Tensor F R C U} {M : Block F} [Fintype I] (hs : Simple X)
    (hm : M.det ≠ 0) (ht : Two (embed M - X)) (ho : Off X) :
    ∃ (u v : Option F) (i : I) (w : Move F (U i)), X = leaf (ray u) (ray v) i w.1 := by
  obtain ⟨a,b,i,w,h,ha,hb⟩ := leaf_form hs hm ht ho
  subst X
  obtain ⟨x,y,z,hzz0,hx⟩ := ho
  have h₁ : a ≠ 0 := by rintro rfl; simp [leaf] at hx
  have h₂ : b ≠ 0 := by rintro rfl; simp [leaf] at hx
  obtain ⟨u,l,hl,he⟩ := normalize_ray ha h₁
  obtain ⟨v,k,hk,hf⟩ := normalize_ray hb h₂
  have heq : (leaf a b i w : Tensor F R C U) =
      leaf (ray u) (ray v) i (fun t => l*k*w t) := by
    funext s t r
    simp only [leaf,wire,he,hf]
    split <;> ring
  refine ⟨u,v,i,⟨_,?_⟩,heq⟩
  intro hz'
  have hw : ∀ t, w (some t) = 0 := fun t =>
    (mul_eq_zero.mp (hz' t)).resolve_left (mul_ne_zero hl hk)
  apply hx
  unfold leaf wire
  split
  · rename_i hz
    cases ht' : z i with
    | none =>
      have hzz : z = z0 := hz.trans (by rw [ht',pin_none])
      subst z
      exact (hzz0 rfl).elim
    | some t => simp [hw]
  · ring

theorem count_move {T : Type} [Fintype F] [DecidableEq F] [Fintype T] :
    (Fintype.card (Move F T) : ℤ) =
      (Fintype.card F : ℤ)^(Fintype.card T + 1) - Fintype.card F := by
  let e : {w : Option T → F // ∀ t, w (some t) = 0} ≃ F := {
    toFun := fun w => w.1 none
    invFun := fun c => ⟨fun t => match t with | none => c | some _ => 0, fun _ => rfl⟩
    left_inv := fun w => Subtype.ext (funext (fun t => by cases t; rfl; exact (w.property _).symm))
    right_inv := fun _ => rfl }
  rw [count_compl (fun w : Option T → F => ∀ t, w (some t) = 0), Fintype.card_congr e,
    Fintype.card_fun,Fintype.card_option,Nat.cast_pow]

def excess (q : ℤ) [Fintype I] (U : I → Type) [∀ i, Fintype (U i)] : ℤ :=
  ∑ i, (q^(Fintype.card (U i) + 1) - q)

theorem count_extra [Fintype F] [DecidableEq F] [Fintype I] [∀ i, Fintype (U i)] :
    (Fintype.card (Extra F U) : ℤ) = excess (Fintype.card F) U := by
  rw [Fintype.card_sigma,Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ => count_move

omit [Field F] in
theorem count_allowed [Fintype F] [DecidableEq F] (G : MapSet F) :
    (Fintype.card {p // Allowed G p} : ℤ) =
      (Fintype.card F + 1 : ℤ)^2 - (graphUnion G).card := by
  have h : Allowed G = fun p => p ∉ graphUnion G := by
    ext p; simp [Allowed]
  let e : {p // Allowed G p} ≃ {p // p ∉ graphUnion G} := Equiv.subtypeEquivRight
    (fun p => by rw [h])
  rw [Fintype.card_congr e, count_compl (fun p => p ∈ graphUnion G),
    Fintype.card_coe, Fintype.card_prod, Fintype.card_option]
  push_cast
  ring

theorem count_leaves [Fintype F] [DecidableEq F] [Fintype I] [∀ i, Fintype (U i)]
    (G : MapSet F) :
    ((Set.range (leafMap G : _ → Tensor F R C U)).ncard : ℤ) =
      ((Fintype.card F + 1 : ℤ)^2 - (graphUnion G).card) * excess (Fintype.card F) U := by
  rw [Set.ncard_range_of_injective (leaf_inj G), Nat.card_eq_fintype_card,
    Fintype.card_prod, Nat.cast_mul, count_allowed, count_extra]

end
end FiniteFieldTensorExtrema
