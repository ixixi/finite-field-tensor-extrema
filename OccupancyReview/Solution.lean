module

public import FiniteFieldTensorExtrema

/-! Proofs in the published library supply the comparison results. The statements
and definitions here are independent of the Challenge module. -/

@[expose] public section
namespace OccupancyReview
noncomputable section
open scoped Classical
open Finset

section Arrays
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- The cells covered by at least one graph. -/
def cells (G : Finset (A ≃ B)) : Finset (A × B) :=
  univ.filter fun p => ∃ g ∈ G, g p.1 = p.2

/-- Distinct permutations agree on at most two inputs. -/
def FewAgreements (G : Finset (A ≃ B)) : Prop :=
  ∀ g ∈ G, ∀ f ∈ G, g ≠ f → (univ.filter fun x => g x = f x).card ≤ 2

variable {G : Finset (A ≃ B)} {q h : ℕ} (hq : 2 ≤ q)
  (ha : Fintype.card A = q+1) (hb : Fintype.card B = q+1)
  (hd : FewAgreements G) (hc : (cells G).card = q+1+h)
include hq ha hb hd hc

/-- Theorem 1.1. The sharp line for arrays of at least two permutations. -/
theorem multiple (ht : 2 ≤ G.card) :
    let z : ℤ := q
    let μ := max 2 (z-1)
    let L := (z*(z+1)-μ) * (G.card-2)
    let H := (z^3-z-2) * (h-μ)
    μ ≤ h ∧ L ≤ H ∧
      (L = H ↔ ((h : ℤ) = μ ∧ G.card = 2) ∨
        ((h : ℤ) = z*(z+1) ∧ (G.card : ℤ) = z^3-z)) := by
  exact FiniteFieldTensorExtrema.multiple_line hq ha hb ht hd hc

/-- Corollary 1.2. Allowing a singleton changes the optimal line. -/
theorem nonempty (ht : G.Nonempty) :
    let z : ℤ := q
    let L := z*(z+1)*(G.card-1)
    let H := (z^3-z-1)*h
    L ≤ H ∧ (L = H ↔ (h = 0 ∧ G.card = 1) ∨
      ((h : ℤ) = z*(z+1) ∧ (G.card : ℤ) = z^3-z)) := by
  obtain ⟨_, _, he, hmax⟩ := FiniteFieldTensorExtrema.graph_ceiling hq ha hb ht hd hc
  have h1 := (FiniteFieldTensorExtrema.graph_bounds hq ha hb ht hd hc).2.2
  refine ⟨FiniteFieldTensorExtrema.sharp_graph hq ha hb ht hd hc, he.trans ?_⟩
  exact ⟨fun h => h.imp (fun e => ⟨h1.mpr e,e⟩) (fun e => ⟨hmax e,e⟩),
    fun h => h.imp And.right And.right⟩
end Arrays

variable {F R C I : Type} {U : I → Type} [Field F]

/-- A permutation of the projective line, with none denoting infinity. -/
abbrev Perm (F : Type) := Option F ≃ Option F

/-- First coordinate of the representative (1,t) or (0,1). -/
def x (u : Option F) : F := match u with | none => 0 | some _ => 1

/-- Second coordinate of the representative (1,t) or (0,1). -/
def y (u : Option F) : F := match u with | none => 1 | some t => t

/-- The graph is the zero set of vᵀ adj(M) u for the invertible matrix
with rows (a,b) and (c,d), using homogeneous representatives. -/
def Label (a b c d : F) (g : Perm F) : Prop :=
  a*d-b*c ≠ 0 ∧ ∀ u v, g u = v ↔
    d*x u*x v - b*y u*x v - c*x u*y v + a*y u*y v = 0

/-- All projectivities of the line. -/
def projective (F : Type) [Field F] [Fintype F] : Finset (Perm F) :=
  univ.filter fun g => ∃ a b c d, Label a b c d g

/-- Cells beyond one graph, used only on nonempty arrays. -/
def extra [Fintype F] [DecidableEq F] (G : Finset (Perm F)) :=
  (cells G).card - (Fintype.card F + 1)

private theorem label_iff (M : FiniteFieldTensorExtrema.Block F) (g : Perm F) :
    Label M.a M.b M.c M.d g ↔ ∃ h : M.det ≠ 0, M.project h = g := by
  constructor
  · rintro ⟨h, hg⟩
    refine ⟨h, Equiv.ext fun u => ?_⟩
    exact (M.project_iff h u (g u)).mpr ((hg u (g u)).mp rfl)
  · rintro ⟨h, rfl⟩
    exact ⟨h, M.project_iff h⟩

private theorem all_labels [Fintype F] :
    projective F = FiniteFieldTensorExtrema.projectivities F := by
  ext g
  simp only [projective, FiniteFieldTensorExtrema.projectivities, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨a,b,c,d,h⟩
    exact ⟨⟨a,b,c,d⟩, (label_iff _ g).mp h⟩
  · rintro ⟨M,h⟩
    exact ⟨M.a,M.b,M.c,M.d,(label_iff M g).mpr h⟩

private theorem realized [Fintype F] {G : Finset (Perm F)} (hG : G ⊆ projective F) :
    FiniteFieldTensorExtrema.Realized G := by
  rw [all_labels] at hG
  exact fun g hg => FiniteFieldTensorExtrema.all_realized g (hG hg)

omit [Field F] in
/-- For a pair the extra cells count exactly the inputs where the maps differ. -/
theorem pair_cells [Fintype F] [DecidableEq F] (f g : Perm F) :
    extra {f,g} = (univ.filter fun u => g u ≠ f u).card := by
  change (FiniteFieldTensorExtrema.graphUnion {f,g}).card - (Fintype.card F + 1) = _
  rw [FiniteFieldTensorExtrema.pair_union, Fintype.card_option, Nat.add_sub_cancel_left]

/-- Theorem 1.1. Projectivities realize the pair and full-array endpoints. -/
theorem endpoints [Fintype F] [DecidableEq F] :
    let q : ℤ := Fintype.card F
    let P := projective F
    FewAgreements P ∧ (P.card : ℤ) = q^3-q ∧ (extra P : ℤ) = q*(q+1) ∧
      ∃ G ⊆ P, G.card = 2 ∧ (extra G : ℤ) = max 2 (q-1) := by
  rw [all_labels]
  obtain ⟨G,hG,ht,hh⟩ := FiniteFieldTensorExtrema.minimum_pair (F := F)
  obtain ⟨hc,he,_⟩ := FiniteFieldTensorExtrema.sharp_example (F := F)
  exact ⟨FiniteFieldTensorExtrema.all_realized.three,hc,he,G,FiniteFieldTensorExtrema.realized_subset hG,ht,hh⟩

/-- Two distinguished coordinates followed by the remaining ones. -/
abbrev Axis (R : Type) := Option (Option R)

/-- Tensors with first two dimensions |R|+2 and |C|+2, then |U i|+1
on each remaining axis. The index type I may be empty. -/
abbrev Space (F R C : Type) {I : Type} (U : I → Type) :=
  Axis R → Axis C → (∀ i, Option (U i)) → F

/-- Column supported on the first two coordinates. -/
def vec (s t : F) : Axis R → F
  | none => s
  | some none => t
  | some (some _) => 0

/-- Two arbitrary columns in the slice with every remaining index fixed to none. -/
def cols (f g : Axis R → F) : Space F R C U :=
  (fun i j z => f i * vec 1 0 j * (if z = fun _ => none then 1 else 0)) +
  (fun i j z => g i * vec 0 1 j * (if z = fun _ => none then 1 else 0))

/-- The distinguished 2 × 2 matrix in that same slice. -/
def block (a b c d : F) : Space F R C U :=
  fun i j z => (vec a c i * vec 1 0 j + vec b d i * vec 0 1 j) *
    (if z = fun _ => none then 1 else 0)

variable [Fintype I]

/-- Ordinary tensor rank at most one, including zero. -/
def Simple (X : Space F R C U) : Prop :=
  ∃ (f : Axis R → F) (g : Axis C → F) (w : (∀ i, Option (U i)) → F),
    (∃ a : ∀ i, Option (U i) → F, ∀ z, w z = ∏ i, a i (z i)) ∧
    ∀ i j z, X i j z = f i * g j * w z

/-- Ordinary tensor rank at most two. -/
def Two (X : Space F R C U) : Prop :=
  ∃ P Q, Simple P ∧ Simple Q ∧ ∀ i j z, X i j z = P i j z + Q i j z

/-- Rank diameter at most two and no containment in a translate of the simple cone. -/
def Admissible (S : Set (Space F R C U)) : Prop :=
  (∀ X ∈ S, ∀ Y ∈ S, Two (X-Y)) ∧ ¬∃ D, ∀ X ∈ S, Simple (X-D)

/-- Coordinates may be changed by any additive bijection preserving the simple cone both ways. -/
def Coordinates (e : Space F R C U ≃ Space F R C U) : Prop :=
  (∀ X Y, e (X+Y) = e X + e Y) ∧ ∀ X, Simple (e X) ↔ Simple X

/-- Every nonsimple point relative to D is in the designated block. -/
def Supported (e : Space F R C U ≃ Space F R C U) (D : Space F R C U)
    (S : Set (Space F R C U)) : Prop :=
  ∀ X ∈ S, Simple (X-D) ∨ ∃ a b c d, X = e (block a b c d) + D

/-- Invertible blocks carrying labels from G, in the initial coordinates. -/
def blocks (G : Finset (Perm F)) : Set (Space F R C U) :=
  {X | ∃ a b c d, ∃ g ∈ G, Label a b c d g ∧ X = block a b c d}

/-- Completion at origin D. Before moving to the chosen coordinates, add
every simple point at rank distance at most two from all selected blocks. -/
def completed (e : Space F R C U ≃ Space F R C U) (D : Space F R C U)
    (G : Finset (Perm F)) : Set (Space F R C U) :=
  (fun X => e X + D) '' ({X | Simple X ∧ ∀ Y ∈ blocks G, Two (Y-X)} ∪ blocks G)

private def chart {e : Space F R C U ≃ Space F R C U} (he : Coordinates e) :
    FiniteFieldTensorExtrema.Chart F R C U := ⟨e,he.1,he.2⟩

private theorem support_iff {e : Space F R C U ≃ Space F R C U} (he : Coordinates e)
    {D : Space F R C U} {S : Set (Space F R C U)} :
    Supported e D S ↔ (chart he).supported D S := by
  constructor
  · intro h X hX
    rcases h X hX with hs | ⟨a,b,c,d,hb⟩
    · exact .inl hs
    · exact .inr ⟨⟨a,b,c,d⟩,hb⟩
  · intro h X hX
    rcases h X hX with hs | ⟨M,hb⟩
    · exact .inl hs
    · exact .inr ⟨M.a,M.b,M.c,M.d,hb⟩

omit [Fintype I] in
private theorem core_eq (G : Finset (Perm F)) :
    (blocks G : Set (Space F R C U)) = FiniteFieldTensorExtrema.core G := by
  ext X
  constructor
  · rintro ⟨a,b,c,d,g,hg,hl,hX⟩
    let M : FiniteFieldTensorExtrema.Block F := ⟨a,b,c,d⟩
    obtain ⟨h,rfl⟩ := (label_iff M g).mp hl
    exact ⟨M,h,hg,hX⟩
  · rintro ⟨M,h,hg,hX⟩
    exact ⟨M.a,M.b,M.c,M.d,_,hg,(label_iff M _).mpr ⟨h,rfl⟩,hX⟩

private theorem completion_eq {e : Space F R C U ≃ Space F R C U} (he : Coordinates e)
    (D : Space F R C U) {G : Finset (Perm F)}
    (hG : FiniteFieldTensorExtrema.Realized G) (hne : G.Nonempty) :
    completed e D G = (chart he).place D (FiniteFieldTensorExtrema.completion G) := by
  have h : {X : Space F R C U | Simple X ∧ ∀ Y ∈ blocks G, Two (Y-X)} =
      FiniteFieldTensorExtrema.shell G := by
    rw [core_eq]
    exact Set.ext fun _ => (FiniteFieldTensorExtrema.compatible_iff hG hne).symm
  rw [completed,h,core_eq]
  rfl

private theorem realized_single [Fintype F] {g : Perm F}
    (hg : g ∈ FiniteFieldTensorExtrema.projectivities F) :
    FiniteFieldTensorExtrema.Realized {g} := by
  intro f hf
  rw [mem_singleton.mp hf]
  exact FiniteFieldTensorExtrema.all_realized g hg

private theorem fixed_iff [Fintype F] {e : Space F R C U ≃ Space F R C U} (he : Coordinates e)
    {D : Space F R C U} {S : Set (Space F R C U)} {g : Perm F} :
    (g ∈ projective F ∧ S ⊆ completed e D {g}) ↔
    (g ∈ FiniteFieldTensorExtrema.projectivities F ∧
      S ⊆ (chart he).place D (FiniteFieldTensorExtrema.completion {g})) := by
  rw [all_labels]
  exact and_congr_right fun hg => by rw [completion_eq he D (realized_single hg) (singleton_nonempty g)]

private theorem outside_iff [Fintype F] {e : Space F R C U ≃ Space F R C U} (he : Coordinates e)
    {D : Space F R C U} {S : Set (Space F R C U)} :
    (∀ g ∈ projective F, ¬S ⊆ completed e D {g}) ↔
    (∀ g ∈ FiniteFieldTensorExtrema.projectivities F,
      ¬S ⊆ (chart he).place D (FiniteFieldTensorExtrema.completion {g})) := by
  rw [all_labels]
  exact forall_congr' fun g => forall_congr' fun hg =>
    by rw [completion_eq he D (realized_single hg) (singleton_nonempty g)]

variable [Fintype F] [Fintype R] [Fintype C] [∀ i, Fintype (U i)]

/-- Total number of remaining vectors outside their distinguished lines. -/
def excess (q : ℤ) (U : I → Type) [∀ i, Fintype (U i)] :=
  ∑ i, (q^(Fintype.card (U i)+1) - q)

/-- Size E of a singleton completion. -/
def size (F R C : Type) [Fintype F] [Fintype R] [Fintype C]
    (U : I → Type) [∀ i, Fintype (U i)] : ℤ :=
  let q : ℤ := Fintype.card F
  (q+1)*(q^(Fintype.card R+2) + q^(Fintype.card C+2)) - q^2*(q+1) - 1 + q*(q+1)*excess q U

section Block
variable (e : Space F R C U ≃ Space F R C U) (he : Coordinates e) (D : Space F R C U)
  {S : Set (Space F R C U)}
include he

/-- Theorems 1.3 and 5.5. All completions are admissible. Each extra
cell costs B simple points, and each new label gives q−1 invertible blocks. -/
theorem completion_size [DecidableEq F] {G : Finset (Perm F)}
    (hG : G ⊆ projective F) (hne : G.Nonempty) :
    let q : ℤ := Fintype.card F
    let T := completed e D G
    Supported e D T ∧ Admissible T ∧
      (T.ncard : ℤ) = size F R C U - extra G * excess q U + ((G.card : ℤ)-1)*(q-1) := by
  have hr := realized hG
  dsimp only
  rw [completion_eq he D hr hne]
  obtain ⟨hs,hp,hn,hc⟩ := (chart he).construction D hr hne
  exact ⟨(support_iff he).mpr hs, ⟨hp,hn⟩, (congrArg Nat.cast hc).trans (FiniteFieldTensorExtrema.count_completion hr hne)⟩

/-- Theorem 1.3. With a nontrivial remaining factor the extremizers are
exactly the singleton completions. All are attained. -/
theorem maximum (hi : ∃ i, Nonempty (U i)) :
    (∀ S, Supported e D S → Admissible S → (S.ncard : ℤ) ≤ size F R C U ∧
      ((S.ncard : ℤ) = size F R C U ↔ ∃ g ∈ projective F, S = completed e D {g})) ∧
    ∀ g ∈ projective F,
      let T := completed e D {g}
      Supported e D T ∧ Admissible T ∧ (T.ncard : ℤ) = size F R C U := by
  rw [all_labels]
  constructor
  · intro S hs ha
    obtain ⟨hl,heq⟩ := (chart he).single_case D ((support_iff he).mp hs) ha.2 ha.1 hi
    refine ⟨hl,heq.trans ?_⟩
    constructor
    · rintro ⟨M,hm,hs'⟩
      have hg := FiniteFieldTensorExtrema.realized_one hm
      refine ⟨_,FiniteFieldTensorExtrema.realized_subset hg (mem_singleton_self _),?_⟩
      rw [completion_eq he D hg (singleton_nonempty _)]
      exact hs'
    · rintro ⟨g,hg,h⟩
      rw [completion_eq he D (realized_single hg) (singleton_nonempty _)] at h
      obtain ⟨M,hm,rfl⟩ := FiniteFieldTensorExtrema.all_realized g hg
      exact ⟨M,hm,h⟩
  · intro g hg
    have hr := realized_single hg
    dsimp only
    rw [completion_eq he D hr (singleton_nonempty g)]
    obtain ⟨hs,hp,hn,hc⟩ := (chart he).construction D hr (singleton_nonempty g)
    exact ⟨(support_iff he).mpr hs, ⟨hp,hn⟩, (congrArg Nat.cast hc).trans
      (FiniteFieldTensorExtrema.count_one hr (card_singleton _))⟩

/-- Theorem 1.4. The first cardinality forcing unique containment, expressed
as an equivalence for every integer threshold k. -/
theorem threshold [DecidableEq F] (hi : ∃ i, Nonempty (U i)) (k : ℤ) :
    let q : ℤ := Fintype.card F
    let M := size F R C U - excess q U * max 2 (q-1) + (q-1)
    (∀ S, Supported e D S → Admissible S → k ≤ (S.ncard : ℤ) →
      ∃! g, g ∈ projective F ∧ S ⊆ completed e D {g}) ↔ M < k := by
  refine Iff.trans ?_ ((chart he).exact_threshold D hi k)
  constructor
  · intro h S hs hn hp hk
    exact (existsUnique_congr fun _ => fixed_iff he).mp
      (h S ((support_iff he).mpr hs) ⟨hp,hn⟩ hk)
  · intro h S hs ha hk
    exact (existsUnique_congr fun _ => fixed_iff he).mpr
      (h S ((support_iff he).mp hs) ha.2 ha.1 hk)

/-- Theorem 1.4. Outside all maximizers the sharp bound is attained exactly
by pair completions with minimum extra cells, the number of differing inputs. -/
theorem exceptions [DecidableEq F] (hi : ∃ i, Nonempty (U i))
    (hs : Supported e D S) (ha : Admissible S)
    (hout : ∀ g ∈ projective F, ¬S ⊆ completed e D {g}) :
    let q : ℤ := Fintype.card F
    let M := size F R C U - excess q U * max 2 (q-1) + (q-1)
    (S.ncard : ℤ) ≤ M ∧ ((S.ncard : ℤ) = M ↔
      ∃ G ⊆ projective F, G.card = 2 ∧ (extra G : ℤ) = max 2 (q-1) ∧ S = completed e D G) := by
  have hs' := (support_iff he).mp hs
  have hm := ((chart he).multiple_iff D hs' ha.2 ha.1).mp ((outside_iff he).mp hout)
  obtain ⟨hle,hr⟩ := (chart he).multiple_max D hs' ha.2 ha.1 hi hm
  refine ⟨hle,?_⟩
  constructor
  · intro h
    obtain ⟨heq,hx,ht⟩ := hr.mp h
    have hG := FiniteFieldTensorExtrema.labels_realized ((chart he).pull D S)
    refine ⟨_, ?_,ht,hx,?_⟩
    · rw [all_labels]
      exact FiniteFieldTensorExtrema.realized_subset hG
    · rw [completion_eq he D hG (card_pos.mp (by omega))]
      exact heq
  · rintro ⟨G,hG,ht,hx,rfl⟩
    have hcount := (completion_size e he D hG (card_pos.mp (by omega))).2.2
    rw [hcount,ht,hx]
    push_cast
    ring

/-- Theorem 1.4. Every closest pair escapes all singleton completions. -/
theorem pair_outside [DecidableEq F] {G : Finset (Perm F)}
    (hG : G ⊆ projective F) (ht : G.card = 2)
    (hx : (extra G : ℤ) = max 2 ((Fintype.card F : ℤ)-1)) :
    let T := completed e D G
    Supported e D T ∧ Admissible T ∧ (∀ g ∈ projective F, ¬T ⊆ completed e D {g}) ∧
      (T.ncard : ℤ) = size F R C U - excess (Fintype.card F) U * max 2 ((Fintype.card F : ℤ)-1)
        + (Fintype.card F - 1) := by
  have hn : G.Nonempty := card_pos.mp (by omega)
  obtain ⟨hs,ha,hcount⟩ := completion_size e he D hG hn
  refine ⟨hs,ha,?_,?_⟩
  · apply (outside_iff he).mpr
    apply ((chart he).multiple_iff D ((support_iff he).mp hs) ha.2 ha.1).mpr
    rw [completion_eq he D (realized hG) hn,FiniteFieldTensorExtrema.Chart.pull_place,FiniteFieldTensorExtrema.completion_labels (realized hG),ht]
  · rw [hcount,ht,hx]
    push_cast
    ring

/-- Theorem 1.5. All remaining dimensions are one, including the empty list. -/
theorem full (hi : ¬∃ i, Nonempty (U i)) :
    let q : ℤ := Fintype.card F
    let n := size F R C U - (q*(q+1)*(0-(q-1)^2)+(q-1))
    let T := completed e D (projective F)
    excess q U = 0 ∧
      (∀ S, Supported e D S → Admissible S → (S.ncard : ℤ) ≤ n ∧ ((S.ncard : ℤ) = n ↔ S = T)) ∧
      Supported e D T ∧ Admissible T ∧ (T.ncard : ℤ) = n := by
  dsimp only
  have hq : 2 ≤ (Fintype.card F : ℤ) := by exact_mod_cast Fintype.one_lt_card
  have hz := (FiniteFieldTensorExtrema.axis_cases (U := U) hq).2 hi
  rw [all_labels,completion_eq he D FiniteFieldTensorExtrema.all_realized FiniteFieldTensorExtrema.all_nonempty]
  obtain ⟨hs,hp,hn,hc⟩ := (chart he).construction D FiniteFieldTensorExtrema.all_realized FiniteFieldTensorExtrema.all_nonempty
  refine ⟨hz,?_,(support_iff he).mpr hs,⟨hp,hn⟩,?_⟩
  · intro S hs' ha
    exact (chart he).all_case D ((support_iff he).mp hs') ha.2 ha.1 hi
  · rw [hc,FiniteFieldTensorExtrema.count_all,hz]
    rfl
end Block

/-- Linear space obtained by varying two columns freely. -/
def columns (F R C : Type) {I : Type} (U : I → Type) [Field F] : Set (Space F R C U) :=
  Set.range (fun p : (Axis R → F) × (Axis R → F) => cols p.1 p.2)

/-- Theorem 7.4. Actual nonlinear and linear constructions at equal dimensions. -/
theorem comparison {T : Type} [Fintype T] {m : ℕ} (hr : Fintype.card R + 2 = m)
    (hc : Fintype.card C + 2 = m) (ht : Fintype.card T + 1 = m)
    (e : Space F R C (fun _ : Unit => T) ≃ Space F R C (fun _ : Unit => T))
    (he : Coordinates e) (D : Space F R C (fun _ : Unit => T))
    (g : Perm F) (hg : g ∈ projective F) :
    let S := completed e D {g}
    let V := columns F R C (fun _ : Unit => T)
    let q : ℤ := Fintype.card F
    Supported e D S ∧ Admissible S ∧ Admissible V ∧
      (∃ X ∈ S, ∃ Y ∈ S, ∃ Z ∈ S, X + Y - Z ∉ S) ∧
      (S.ncard : ℤ) = (q+1)*(q+2)*q^m - 2*q^2*(q+1) - 1 ∧ (V.ncard : ℤ) = q^(2*m) ∧
      (V.ncard < S.ncard ↔ m = 2 ∨ m = 3 ∧ q = 2) ∧
      (S.ncard < V.ncard ↔ 4 ≤ m ∨ m = 3 ∧ 3 ≤ q) := by
  rw [all_labels] at hg
  dsimp only
  rw [completion_eq he D (realized_single hg) (singleton_nonempty g)]
  obtain ⟨hs,hp,hn,hv,hc',h⟩ := FiniteFieldTensorExtrema.compare_families hr hc ht (chart he) D g hg
  exact ⟨(support_iff he).mpr hs,⟨hp,hn⟩,⟨hv,hc'⟩,(chart he).single_not_affine D g,h⟩

/-- Theorem 7.5. The origin and coordinates may both vary. -/
theorem column_support :
    (∃ (e : Space F R C U ≃ Space F R C U) (D : Space F R C U),
      Coordinates e ∧ Supported e D (columns F R C U)) ↔ Fintype.card R + 2 = 2 := by
  refine Iff.trans ?_ (FiniteFieldTensorExtrema.column_support_iff (F := F) (R := R) (C := C) (U := U))
  constructor
  · rintro ⟨e,D,he,hs⟩
    exact ⟨chart he,D,(support_iff he).mp hs⟩
  · rintro ⟨A,D,hs⟩
    have he : Coordinates A.e := ⟨A.add,A.simple⟩
    exact ⟨A.e,D,he,(support_iff he).mpr hs⟩

end
end OccupancyReview
