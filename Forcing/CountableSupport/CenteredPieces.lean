import FrechetPreservation
import CantorSplitting

/-! Internal σ-centeredness and possible readings of a bounded name. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Centered
open Bounding
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j o α β δ γ κ τ σ θ ν ρ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M

section
variable (J : kpair_convention_l.Interpretation M)

set_predicate Piece_d / piece_m (w D V A) in M using J :=
  ⟪A ⊆ D ∧ ∀ F, F ⊆ A → finite_sat_l(w,F) → ∃ q ∈ D, ∀ p ∈ F, entry_sat_l(q,p,V)⟫

/-- Allow a dense union of centered pieces. Finite intersections are
computed internally, including nonstandard finite families. -/
set_predicate Sigma_d / sigma_m (w D V) in M using J :=
  ⟪∃ S, Formula.satisfies_cardinalLessOrEqual_iff(S,w) ∧
    (∀ p ∈ D, ∃ q ∈ D, entry_sat_l(q,p,V) ∧ ∃ A ∈ S, q ∈ A) ∧
    ∀ A ∈ S, Piece_d(w,D,V,A)⟫
end

variable (M : Structure.{u}) in
private set_predicate Meet_d / meet_m (A V F) in M :=
  ⟪F ⊆ A → ∃ q ∈ A, ∀ p ∈ F, entry_sat_l(q,p,V)⟫

theoremₛ piece_of_directed (hw : M.IsOmega w) (order : Cond_order_d M D V D)
    (sub : M.MemberSubset A D) (ha : M.mem b A)
    (join : ∀ p, M.mem p A → ∀ q, M.mem q A → ∃ r, M.mem r A ∧ ent r p V ∧ ent r q V) :
    Piece_d pairs w D V A := by
  refine ⟨sub,?_⟩
  intro F fa small
  let ρ := ((Definable.nilEnv w).push A).push V
  let φ : UnarySchema 2 := {
    code := closedₛ meet_m (.bound 2) (.bound 1) .newest }
  have rel X : φ.denote ρ X ↔ Meet_d M A V X :=
    readₛ meet_sat_l M Z.1 (ρ.push X) (.bound 2) (.bound 1) .newest
  suffices h : φ.denote ρ F by
    obtain_dep ⟨q,hq,law⟩ := (rel F).mp h fa
    exact ⟨q,sub q hq,law⟩
  refine ZF.finite_ind_l pairs zf hw φ ρ ?_ ?_ F small
  · exact fun X e => (rel X).mpr fun _ => ⟨b,ha,fun p h => (e p h).elim⟩
  intro X p Y _ ih ins
  apply (rel Y).mpr
  intro ya
  have pa := ya p ((ins p).mpr (.inr rfl))
  have xa : M.MemberSubset X A := fun a h => ya a ((ins a).mpr (.inl h))
  obtain_dep ⟨q,hq,lower⟩ := (rel X).mp ih xa
  obtain_dep ⟨r,hr,rp,rq⟩ := join p pa q hq
  refine ⟨r,hr,?_⟩
  intro x hx
  rcases (ins x).mp hx with old | rfl
  · exact order.trans r q x (sub r hr) (sub q hq) (sub x (xa x old)) rq (lower x old)
  exact rp

section
variable (M : Structure.{u})

/-- A mark outside the alphabet is harmless. In a generic where the
name is bounded, such a mark cannot be read. -/
set_predicate Option_d / option_m (D V H i b y p) in M :=
  ⟪∃ q ∈ D, entry_sat_l(q,p,V) ∧ ∃ x, mark_sat_l(H,i,x,q) ∧
    (x ∉ b ∨ Formula.satisfies_extensionalEq_iff_eq(x,y))⟫
end

/-- A centered piece has a common possible letter at every finite
alphabet. No single condition need decide the letter for the piece. -/
theoremₛ option (hw : M.IsOmega w) (T : Table M w D V H)
    (piece : Piece_d pairs w D V A) (hi : M.mem i w)
    (hb : M.mem b w) (hz : M.mem z b) :
    ∃ y, M.mem y b ∧ ∀ p, M.mem p A → Option_d M D V H i b y p := by
  apply Classical.byContradiction
  intro none
  let ρ := (((((Definable.nilEnv w).push D).push V).push H).push i).push b
  let φ : BinarySchema 5 := {
    code := closedₛ .neg (option_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest) }
  have rel y p : φ.denote ρ y p ↔ ¬ Option_d M D V H i b y p :=
    not_congr (readₛ option_sat_l M Z.1 ((ρ.push y).push p)
      (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)
  obtain_dep ⟨f,fn,read⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := b) (Y := A) (by
    intro y hy
    apply Classical.byContradiction
    intro no
    exact none ⟨y,hy,fun p hp => Classical.byContradiction fun h => no ⟨p,hp,(rel y p).mpr h⟩⟩)
  obtainₛ F,ran := ⟪ranₛ(f)⟫
  have sub : M.MemberSubset F A := fun p h =>
    ((ran p).mp h).elim fun _ e => fn.output_mem_of_pairMember e
  have small : fin F := ⟨b,hb,small_range Z ((hw.isOrdinal kp).mem hb)
    (CantorMass.refl Z b) fn.1 fn.2.1 ran⟩
  obtain_dep ⟨q,hq,all⟩ := piece.2 F sub small
  obtain_dep ⟨r,hr,rq,x,_,hit⟩ := T.total q hq i hi
  have impossible y (hy : M.mem y b) (ok : ¬ M.mem x b ∨ x = y) : False := by
    obtain_dep ⟨p,hp,yp⟩ := fn.2.2 y hy
    exact (rel y p).mp (read y p yp) ⟨r,hr,T.trans r q p hr hq (piece.1 p hp) rq
      (all p ((ran p).mpr ⟨y,yp⟩)),x,hit,ok⟩
  by_cases xb : M.mem x b
  · exact impossible x xb (.inr rfl)
  exact impossible z hz (.inl xb)

end Centered
end InfinitaryCombinatorics.CountableSupport
