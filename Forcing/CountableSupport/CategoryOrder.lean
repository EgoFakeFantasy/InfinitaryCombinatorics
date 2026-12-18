import CategoryUnion
import CategoryAvoidBox
import RelationalMinima
import WidthMaps

/-! The internal comparison (ω^ω, ≤*) ≤ₜ (ℳ, ⊆) and its dual. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace BaireCategory
variable {w θ U Q O I N z d l h g c κ A C L B S D V T X Y R E J F K H G i j k m n a b s x y p q r u v f e t P W γ δ α : M.Domain}

open InternalRelation WidthCoding

/-- Ordered by inclusion, with all meager sets on both sides. -/
def inclusion (M : Structure.{u}) (w S N : M.Domain) : InternalRelation M :=
  ⟨Member_d M w S N,Member_d M w S N,M.MemberSubset⟩

def membership (M : Structure.{u}) (w S N : M.Domain) : InternalRelation M :=
  ⟨fun x => M.mem x N,Member_d M w S N,M.mem⟩

section
variable (M : Structure.{u})

set_predicate Base_d / base_m (w S N A) in M :=
  ⟪(∀ X ∈ A, member_sat_l(w,S,N,X)) ∧
    ∀ Y, member_sat_l(w,S,N,Y) → ∃ X ∈ A, Y ⊆ X⟫

set_predicate Unbounded_d / unbounded_m (w S N A) in M :=
  ⟪(∀ X ∈ A, member_sat_l(w,S,N,X)) ∧
    ∀ Y, member_sat_l(w,S,N,Y) → ∃ X ∈ A, ¬ (X ⊆ Y)⟫

set_predicate Bounds_d / bounds_m (w N Y g) in M :=
  ⟪∀ f ∈ N, ∀ X, box_sat_l(N,f,X) → X ⊆ Y → Values.eventually_sat_l(w,f,g)⟫
end

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate Add_d / add_m (w S N c) in M using I :=
  ⟪Formula.satisfies_isCardinal_iff(c) ∧
    (∃ A, Formula.satisfies_cardinalLessOrEqual_iff(A,c) ∧ unbounded_sat_l(w,S,N,A)) ∧
    ∀ k ∈ c, ∀ A, Formula.satisfies_cardinalLessOrEqual_iff(A,k) → ¬ unbounded_sat_l(w,S,N,A)⟫

set_predicate Cof_d / cof_m (w S N c) in M using I :=
  ⟪Formula.satisfies_isCardinal_iff(c) ∧
    (∃ A, Formula.satisfies_cardinalLessOrEqual_iff(A,c) ∧ base_sat_l(w,S,N,A)) ∧
    ∀ k ∈ c, ∀ A, Formula.satisfies_cardinalLessOrEqual_iff(A,k) → ¬ base_sat_l(w,S,N,A)⟫

end

include Z in
theoremₛ ideal (w S N : M.Domain) : ∃ D, ∀ X, M.mem X D ↔ Member_d M w S N X := by
  obtainₛ P,py := ⟪𝒫(N)⟫
  obtainₛ D,mem := ⟪X ∈ P | meager_sat_l(w,S,X)⟫
  exact ⟨D,fun X => (mem X).trans (and_congr (py X) Iff.rfl)⟩

/-- An unbounded family of meager sets is exactly one with nonmeager
union. This also identifies the dual covering number with additivity. -/
theorem union_test (sub : ∀ X, M.mem X A → Member_d M w S N X) (un : M.IsUnionOf U A) :
    Unbounded_d M w S N A ↔ ¬ Meager_d M w S U := by
  constructor
  · intro h small
    have mem : Member_d M w S N U := by
      refine ⟨?_,small⟩
      intro x hx
      obtain ⟨X,hX,inX⟩ := (un x).mp hx
      exact (sub X hX).1 x inX
    obtain ⟨X,hX,bad⟩ := h.2 U mem
    exact bad (fun x hx => (un x).mpr ⟨X,hX,hx⟩)
  intro no
  refine ⟨sub,fun Y hy => ?_⟩
  apply Classical.byContradiction
  intro none
  obtain ⟨R,dense,miss⟩ := hy.2
  apply no
  refine ⟨R,dense,fun x hx => ?_⟩
  obtain ⟨X,hX,inX⟩ := (un x).mp hx
  exact miss x (Classical.byContradiction fun bad => none ⟨X,hX,fun le => bad (le x inX)⟩)

/-- The two Tukey maps send functions to nowhere dense boxes and
meager sets to common eventual bounds for their boxes. -/
theoremₛ box_reduction (hw : M.IsOmega w) (space : Space_d pairs w S N) :
    (functions pairs w (LeStar M w)).Reduces (inclusion M w S N) pairs := by
  obtain_dep ⟨D,mem⟩ := ideal Z w S N
  have fns : M.IsFunctionSpace pairs N w w := space.2
  let ρ := (Definable.nilEnv w).push N
  let φ : BinarySchema 1 := {
    code := closedₛ box_m (.bound 2) (.bound 1) .newest }
  have rel f X : φ.denote ρ f X ↔ Box_d M N f X :=
    readₛ box_sat_l M Z.1 ((ρ.push f).push X)
      (.bound 2) (.bound 1) .newest
  obtain_dep ⟨a,fa,encode⟩ := select_map Z φ ρ fns mem rel (by
    intro f ff
    obtainₛ X,box := ⟪x ∈ N | inside_sat_l(f,x)⟫
    exact ⟨X,box_member Z hw space.1 ff box,box⟩)
  let ρ := ((Definable.nilEnv w).push w).push N
  let φ : BinarySchema 2 := {
    code := closedₛ bounds_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel Y g : φ.denote ρ Y g ↔ Bounds_d M w N Y g :=
    readₛ bounds_sat_l M Z.1 ((ρ.push Y).push g)
      (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨b,fb,decode⟩ := select_map Z φ ρ mem fns rel (by
    intro Y hy
    obtain_dep ⟨g,hg,cost⟩ := bound_boxes Z hw space hy.2
    exact ⟨g,(fns g).mp hg,cost⟩)
  exact ⟨a,b,fa,fb,fun f X Y g ff _ fx yg sub =>
    decode Y g yg f ((fns f).mpr ff) X (encode f X fx) sub⟩

theoremₛ add_le_b (hw : M.IsOmega w) (space : Space_d pairs w S N)
    (ha : Add_d pairs w S N a) (hb : Values.UnbLeast_d pairs w b) : a = b ∨ M.mem a b :=
  (box_reduction Z hw space).dual.le Z (minimum_iff.mpr ha) (minimum_iff.mpr hb)

theoremₛ d_le_cof (hw : M.IsOmega w) (space : Space_d pairs w S N)
    (hd : Values.DomLeast_d pairs w d) (hc : Cof_d pairs w S N c) : d = c ∨ M.mem d c :=
  (box_reduction Z hw space).le Z (minimum_iff.mpr hd) (minimum_iff.mpr hc)

end BaireCategory

end InfinitaryCombinatorics.CountableSupport
