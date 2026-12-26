module

public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Set.Card

/-! # Sharp occupancy bounds and tensor families with a common block

The first two results concern arbitrary arrays of permutations. For the
application, each invertible block determines a permutation of a projective
line. A completion contains all blocks with the chosen labels and all simple
points compatible with those blocks. The origin and coordinates stay fixed
when comparing tensor families for containment.
-/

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
  sorry

/-- Corollary 1.2. Allowing a singleton changes the optimal line. -/
theorem nonempty (ht : G.Nonempty) :
    let z : ℤ := q
    let L := z*(z+1)*(G.card-1)
    let H := (z^3-z-1)*h
    L ≤ H ∧ (L = H ↔ (h = 0 ∧ G.card = 1) ∨
      ((h : ℤ) = z*(z+1) ∧ (G.card : ℤ) = z^3-z)) := by
  sorry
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

omit [Field F] in
/-- For a pair the extra cells count exactly the inputs where the maps differ. -/
theorem pair_cells [Fintype F] [DecidableEq F] (f g : Perm F) :
    extra {f,g} = (univ.filter fun u => g u ≠ f u).card := by
  sorry

/-- Theorem 1.1. Projectivities realize the pair and full-array endpoints. -/
theorem endpoints [Fintype F] [DecidableEq F] :
    let q : ℤ := Fintype.card F
    let P := projective F
    FewAgreements P ∧ (P.card : ℤ) = q^3-q ∧ (extra P : ℤ) = q*(q+1) ∧
      ∃ G ⊆ P, G.card = 2 ∧ (extra G : ℤ) = max 2 (q-1) := by
  sorry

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
  sorry

/-- Theorem 1.3. With a nontrivial remaining factor the extremizers are
exactly the singleton completions. All are attained. -/
theorem maximum (hi : ∃ i, Nonempty (U i)) :
    (∀ S, Supported e D S → Admissible S → (S.ncard : ℤ) ≤ size F R C U ∧
      ((S.ncard : ℤ) = size F R C U ↔ ∃ g ∈ projective F, S = completed e D {g})) ∧
    ∀ g ∈ projective F,
      let T := completed e D {g}
      Supported e D T ∧ Admissible T ∧ (T.ncard : ℤ) = size F R C U := by
  sorry

/-- Theorem 1.4. The first cardinality forcing unique containment, expressed
as an equivalence for every integer threshold k. -/
theorem threshold [DecidableEq F] (hi : ∃ i, Nonempty (U i)) (k : ℤ) :
    let q : ℤ := Fintype.card F
    let M := size F R C U - excess q U * max 2 (q-1) + (q-1)
    (∀ S, Supported e D S → Admissible S → k ≤ (S.ncard : ℤ) →
      ∃! g, g ∈ projective F ∧ S ⊆ completed e D {g}) ↔ M < k := by
  sorry

/-- Theorem 1.4. Outside all maximizers the sharp bound is attained exactly
by pair completions with minimum extra cells, the number of differing inputs. -/
theorem exceptions [DecidableEq F] (hi : ∃ i, Nonempty (U i))
    (hs : Supported e D S) (ha : Admissible S)
    (hout : ∀ g ∈ projective F, ¬S ⊆ completed e D {g}) :
    let q : ℤ := Fintype.card F
    let M := size F R C U - excess q U * max 2 (q-1) + (q-1)
    (S.ncard : ℤ) ≤ M ∧ ((S.ncard : ℤ) = M ↔
      ∃ G ⊆ projective F, G.card = 2 ∧ (extra G : ℤ) = max 2 (q-1) ∧ S = completed e D G) := by
  sorry

/-- Theorem 1.4. Every closest pair escapes all singleton completions. -/
theorem pair_outside [DecidableEq F] {G : Finset (Perm F)}
    (hG : G ⊆ projective F) (ht : G.card = 2)
    (hx : (extra G : ℤ) = max 2 ((Fintype.card F : ℤ)-1)) :
    let T := completed e D G
    Supported e D T ∧ Admissible T ∧ (∀ g ∈ projective F, ¬T ⊆ completed e D {g}) ∧
      (T.ncard : ℤ) = size F R C U - excess (Fintype.card F) U * max 2 ((Fintype.card F : ℤ)-1)
        + (Fintype.card F - 1) := by
  sorry

/-- Theorem 1.5. All remaining dimensions are one, including the empty list. -/
theorem full (hi : ¬∃ i, Nonempty (U i)) :
    let q : ℤ := Fintype.card F
    let n := size F R C U - (q*(q+1)*(0-(q-1)^2)+(q-1))
    let T := completed e D (projective F)
    excess q U = 0 ∧
      (∀ S, Supported e D S → Admissible S → (S.ncard : ℤ) ≤ n ∧ ((S.ncard : ℤ) = n ↔ S = T)) ∧
      Supported e D T ∧ Admissible T ∧ (T.ncard : ℤ) = n := by
  sorry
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
  sorry

/-- Theorem 7.5. The origin and coordinates may both vary. -/
theorem column_support :
    (∃ (e : Space F R C U ≃ Space F R C U) (D : Space F R C U),
      Coordinates e ∧ Supported e D (columns F R C U)) ↔ Fintype.card R + 2 = 2 := by
  sorry

end
end OccupancyReview
