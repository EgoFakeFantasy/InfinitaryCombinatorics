import RandomReply

/-! Directed requests, exceptional profiles and their least measurable upper labels. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace RandomGame
open CantorMass
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M

section
variable (M : Structure.{u})

/-- A request is a set of admissible replies. Two requests at the
same position can always be strengthened simultaneously. -/
set_predicate Board_d / board_m (w D G) in M :=
  ⟪∀ p ∈ D, (∃ C, entry_sat_l(p,C,G)) ∧
    (∀ C, entry_sat_l(p,C,G) → (∃ f, f ∈ C) ∧ ∀ f ∈ C, reply_sat_l(w,D,f)) ∧
    ∀ C T, entry_sat_l(p,C,G) → entry_sat_l(p,T,G) →
      ∃ R, entry_sat_l(p,R,G) ∧ R ⊆ C ∧ R ⊆ T⟫

set_predicate Fibre_d / fibre_m (H p I) in M :=
  ⟪∀ X, X ∈ I ↔ entry_sat_l(p,X,H)⟫

end

section
variable (J : kpair_convention_l.Interpretation M)

/-- Every finite union of charges at a position is small. Bounds
on the individual entries would not suffice for the game. -/
set_predicate Cap_d / cap_m (w P k D H) in M using J :=
  ⟪∀ p ∈ D, ∀ L, finite_sat_l(w,L) → (∀ X ∈ L, entry_sat_l(p,X,H)) →
    ∀ Y, Formula.satisfies_isUnion_iff(Y,L) → bound_sat_l(w,P,k,Y)⟫

set_predicate Label_d / label_m (w P H p X) in M using J :=
  ⟪∃ I, fibre_sat_l(H,p,I) ∧ sup_sat_l(w,P,I,X)⟫

set_predicate Upper_d / upper_m (w P D B H b) in M using J :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(b,D,B) ∧
    ∀ p X Y, entry_sat_l(p,X,H) → entry_sat_l(p,Y,b) → almost_sat_l(w,P,X,Y)⟫

set_predicate Blocked_d / blocked_m (w P b X C) in M using J :=
  ⟪∀ f ∈ C, ∀ A, risk_sat_l(w,P,b,f,A) → almost_sat_l(w,P,X,A)⟫

/-- Quantifying over upper labels makes the obstruction persistent
under enlarging the profile. -/
set_predicate Supported_d / supported_m (w P D B G H p X) in M using J :=
  ⟪∃ C, entry_sat_l(p,C,G) ∧ ∀ b, Upper_d(w,P,D,B,H,b) → Blocked_d(w,P,b,X,C)⟫

set_predicate Post_d / post_m (w P D B G H) in M using J :=
  ⟪∀ p X, entry_sat_l(p,X,H) → Supported_d(w,P,D,B,G,H,p,X)⟫

set_predicate Valid_d / valid_m (w P k D B G W S H) in M using J :=
  ⟪S ⊆ H ∧ H ⊆ W ∧ Cap_d(w,P,k,D,H) ∧ Post_d(w,P,D,B,G,H)⟫

end

theorem project (rect : prod W D B) (sub : M.MemberSubset H W)
    (px : ent p X H) : M.mem p D ∧ M.mem X B := by
  obtain_dep ⟨a,code,ha⟩ := px
  obtain_dep ⟨q,hq,Y,hy,tag⟩ := (rect a).mp (sub a ha)
  obtain ⟨rfl,rfl⟩ := pairs.injective code tag
  exact ⟨hq,hy⟩

theorem weaken (sub : M.MemberSubset H K) (px : ent p X H) : ent p X K := by
  obtain_dep ⟨a,code,ha⟩ := px
  exact ⟨a,code,sub a ha⟩

theorem extend (sub : M.MemberSubset H K)
    (post : Supported_d pairs w P D B G H p X) : Supported_d pairs w P D B G K p X := by
  obtain_dep ⟨C,pc,h⟩ := post
  exact ⟨C,pc,fun b u => h b ⟨u.1,fun p Y A py => u.2 p Y A (weaken sub py)⟩⟩

theoremₛ labels (hw : M.IsOmega w) (py : pow P w) (alg : Algebra_d pairs w P B)
    (rect : prod W D B) (sub : M.MemberSubset H W) (cap : Cap_d pairs w P k D H) :
    ∃ b, Upper_d pairs w P D B H b ∧ (∀ p X, ent p X b → Bound_d pairs w P k X) ∧
      ∀ g, Upper_d pairs w P D B H g →
        ∀ p X Y, ent p X b → ent p Y g → Almost_d pairs w P X Y := by
  let ρ := (((Definable.nilEnv w).push w).push P).push H
  let φ : BinarySchema 3 := {
    code := closedₛ label_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel p X : φ.denote ρ p X ↔ Label_d pairs w P H p X :=
    readₛ label_sat_l pairs Z.1 ((ρ.push p).push X)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨b,fn,pick⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := D) (Y := B) (by
    intro p _
    obtainₛ I,cut := ⟪X ∈ B | entry_sat_l(p,X,H)⟫
    obtain_dep ⟨X,sup⟩ := supremum Z hw py (I := I) fun Y hy => (alg Y).mp ((cut Y).mp hy).1
    refine ⟨X,(alg X).mpr sup.1,(rel p X).mpr ⟨I,?_,sup⟩⟩
    exact fun Y => (cut Y).trans ⟨And.right,fun h => ⟨(project Z rect sub h).2,h⟩⟩)
  have meas p I (cut : Fibre_d M H p I) Y (hy : M.mem Y I) :=
    (alg Y).mp (project Z rect sub ((cut Y).mp hy)).2
  refine ⟨b,⟨fn,?_⟩,?_,?_⟩
  · intro p X Y px py'
    obtain_dep ⟨I,cut,sup⟩ := (rel p Y).mp (pick p Y py')
    exact sup.2.1 X ((cut X).mpr px)
  · intro p X px
    obtain_dep ⟨I,cut,sup⟩ := (rel p X).mp (pick p X px)
    exact sup_bound Z hw py (meas p I cut) sup (fun L fl li =>
      cap p (fn.input_mem_of_pairMember px) L fl fun Y h => (cut Y).mp (li Y h))
  intro g ug p X Y px py'
  obtain_dep ⟨I,cut,sup⟩ := (rel p X).mp (pick p X px)
  exact sup_le Z hw py (fun T ht => (meas p I cut T ht).1) sup
    (fun T ht => ug.2 p T Y ((cut T).mp ht) py')

end RandomGame
end InfinitaryCombinatorics.CountableSupport
