module
public import FiniteFieldTensorExtrema.Branches

/-! All invertible points with prescribed forbidden graphs. -/

@[expose] public section
namespace FiniteFieldTensorExtrema
noncomputable section
open scoped Classical
variable {F R C I : Type} {U : I → Type} [Field F]

def Block.project (M : Block F) (h : M.det ≠ 0) : Option F ≃ Option F :=
  PLine.proj M.a M.b M.c M.d h

theorem Block.project_iff {M : Block F} (h : M.det ≠ 0) (u v : Option F) :
    M.project h u = v ↔
    M.cross (PLine.x0 u) (PLine.x1 u) (PLine.x0 v) (PLine.x1 v) = 0 :=
  PLine.proj_iff _ _ _ _ h u v

theorem Block.project_eq_iff {M N : Block F} (h : M.det ≠ 0) (k : N.det ≠ 0) :
    M.project h = N.project k ↔ ∃ t : NZ F, N = M.scale t.val := by
  refine (PLine.proj_eq_iff M.a M.b M.c M.d N.a N.b N.c N.d h k).trans ?_
  constructor
  · rintro ⟨t,ht,ha,hb,hc,hd⟩
    exact ⟨⟨t,ht⟩,Block.ext ha hb hc hd⟩
  · rintro ⟨t,rfl⟩
    exact ⟨t.1,t.2,rfl,rfl,rfl,rfl⟩

theorem Block.scale_injective {M : Block F} (hm : M.det ≠ 0) :
    Function.Injective (fun t : NZ F => M.scale t.1) := by
  intro t u he
  apply Subtype.ext
  apply mul_right_cancel₀ hm
  have ha : t.1 * M.a = u.1 * M.a := congrArg Block.a he
  have hb : t.1 * M.b = u.1 * M.b := congrArg Block.b he
  unfold det
  linear_combination M.d * ha - M.c * hb

theorem Block.scale_det_ne {M : Block F} (hm : M.det ≠ 0) (t : NZ F) :
    (M.scale t.val).det ≠ 0 := by
  rw [det_scale]
  exact mul_ne_zero (pow_ne_zero _ t.2) hm

theorem Block.project_scale {M : Block F} (hm : M.det ≠ 0) (t : NZ F) :
    (M.scale t.val).project (scale_det_ne hm t) = M.project hm :=
  ((project_eq_iff hm _).mpr ⟨t,rfl⟩).symm

/-- Every label in the set comes from an invertible block. -/
def Realized (G : MapSet F) : Prop :=
  ∀ g ∈ G, ∃ M : Block F, ∃ hm : M.det ≠ 0, M.project hm = g

variable {G : MapSet F}

theorem Realized.three [Fintype F] [DecidableEq F] (hG : Realized G) :
    ThreeDetermined G := by
  apply PLine.threeDetermined
  intro g hg
  obtain ⟨M,hm,he⟩ := hG g hg
  exact ⟨_,_,_,_,hm,he.symm⟩

def Realized.rep (hG : Realized G) (g : ↥G) : Block F := (hG g.val g.property).choose

theorem Realized.unit (hG : Realized G) (g : ↥G) : (hG.rep g).det ≠ 0 :=
  (hG g.val g.property).choose_spec.choose

theorem Realized.label (hG : Realized G) (g : ↥G) :
    (hG.rep g).project (hG.unit g) = g.val :=
  (hG g.val g.property).choose_spec.choose_spec

def core (G : MapSet F) : Set (Tensor F R C U) :=
  {X | ∃ M : Block F, ∃ hm : M.det ≠ 0, M.project hm ∈ G ∧ X = embed M}

def coreMap (hG : Realized G) (p : ↥G × NZ F) : Tensor F R C U :=
  embed ((hG.rep p.1).scale p.2.val)

theorem core_inj (hG : Realized G) :
    Function.Injective (coreMap hG : _ → Tensor F R C U) := by
  rintro ⟨g,t⟩ ⟨f,s⟩ he
  have he' : (hG.rep g).scale t.1 = (hG.rep f).scale s.1 := embed_injective he
  have hg : g = f := by
    apply Subtype.ext
    rw [← hG.label g, ← hG.label f, ← Block.project_scale (hG.unit g) t,
      ← Block.project_scale (hG.unit f) s]
    exact (Block.project_eq_iff _ _).mpr
      ⟨⟨1,one_ne_zero⟩,by rw [he']; ext <;> simp [Block.scale]⟩
  subst f
  rw [Block.scale_injective (hG.unit g) (a₁ := t) (a₂ := s) he']

theorem core_range (hG : Realized G) :
    (core G : Set (Tensor F R C U)) = Set.range (coreMap hG) := by
  ext X
  constructor
  · rintro ⟨M,hm,hg,rfl⟩
    let g : ↥G := ⟨M.project hm,hg⟩
    obtain ⟨t,he⟩ := (Block.project_eq_iff (hG.unit g) hm).mp (hG.label g)
    exact ⟨(g,t),congrArg embed he.symm⟩
  · rintro ⟨⟨g,t⟩,rfl⟩
    exact ⟨_,Block.scale_det_ne (hG.unit g) t,
      by rw [Block.project_scale (hG.unit g) t,hG.label]; exact g.property,rfl⟩

theorem count_core [Fintype F] (hG : Realized G) :
    ((core G : Set (Tensor F R C U)).ncard : ℤ) =
    G.card * ((Fintype.card F : ℤ) - 1) := by
  rw [core_range hG,Set.ncard_range_of_injective (core_inj hG),
    Nat.card_eq_fintype_card,Fintype.card_prod,Nat.cast_mul,Fintype.card_coe,count_nz]

end
end FiniteFieldTensorExtrema
