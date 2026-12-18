import RandomProfile

/-! How to keep the measure bound through both successor and limit steps. -/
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

variable (J : kpair_convention_l.Interpretation M) in
set_predicate Batch_d / batch_m (w P G b p L T) in M using J :=
  ⟪T ⊆ L → ∃ C, entry_sat_l(p,C,G) ∧ ∀ X ∈ T, blocked_sat_l(w,P,b,X,C)⟫

/-- Strengthen requests inside the model, including for nonstandard
finite batches of charges. No uniform external enumeration is used. -/
theoremₛ batch (hw : M.IsOmega w) (board : Board_d M w D G) (hp : M.mem p D)
    (fl : fin L) (one : ∀ X, M.mem X L → ∃ C, ent p C G ∧ Blocked_d pairs w P b X C) :
    ∃ C, ent p C G ∧ ∀ X, M.mem X L → Blocked_d pairs w P b X C := by
  let ρ := ((((((Definable.nilEnv w).push w).push P).push G).push b).push p).push L
  let φ : UnarySchema 6 := {
    code := closedₛ batch_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel T : φ.denote ρ T ↔ Batch_d pairs w P G b p L T :=
    readₛ batch_sat_l pairs Z.1 (ρ.push T) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  suffices h : φ.denote ρ L from (rel L).mp h fun _ h => h
  refine ZF.finite_ind_l pairs zf hw φ ρ ?_ ?_ L fl
  · intro T empty
    obtain_dep ⟨C,pc⟩ := (board p hp).1
    exact (rel T).mpr fun _ => ⟨C,pc,fun X h => (empty X h).elim⟩
  intro T X V _ ih ins
  apply (rel V).mpr
  intro vl
  obtain_dep ⟨C,pc,old⟩ := (rel T).mp ih (fun Y h => vl Y ((ins Y).mpr (.inl h)))
  obtain_dep ⟨E,pe,new⟩ := one X (vl X ((ins X).mpr (.inr rfl)))
  obtain_dep ⟨R,pr,rc,re⟩ := (board p hp).2.2 C E pc pe
  refine ⟨R,pr,?_⟩
  intro Y hy f hf
  rcases (ins Y).mp hy with t | rfl
  · exact old Y t f (rc f hf)
  exact new f (re f hf)

/-- Any collection of obstructions witnessed against the same small
labels still obeys the cap. A single reply works for a finite batch,
so its one risk set bounds the entire union. -/
theoremₛ budget (hw : M.IsOmega w) (py : pow P w) (alg : Algebra_d pairs w P B)
    (board : Board_d M w D G) (rect : prod W D B) (sub : M.MemberSubset K W)
    (fn : M.IsSetFunctionFromTo pairs b D B) (bd : ∀ p X, ent p X b → Bound_d pairs w P k X)
    (block : ∀ p X, ent p X K → ∃ C, ent p C G ∧ Blocked_d pairs w P b X C) :
    Cap_d pairs w P k D K := by
  intro p hp L fl row Y un
  obtain_dep ⟨C,pc,all⟩ := batch Z hw board hp fl (fun X h => block p X (row X h))
  obtain_dep ⟨f,hf⟩ := ((board p hp).2.1 C pc).1
  obtain_dep ⟨A,ha,_,cost⟩ := risk Z hw py alg fn (((board p hp).2.1 C pc).2 f hf)
  apply bound_down Z hw py _ (cost k bd)
  exact almost_union Z hw py (ZF.finite_countable_l pairs zf hw fl)
    (fun X h => ((alg X).mp (project Z rect sub (row X h)).2).1)
    un (fun X h => all X h f hf A ha)

theoremₛ cap_at_limit (hw : M.IsOmega w) (close :
    ∀ T, M.MemberSubset T H → fin T → (∃ t, M.mem t T) →
      ∃ K, M.MemberSubset T K ∧ Cap_d pairs w P k D K) :
    Cap_d pairs w P k D H := by
  intro p hp L fl row A un
  by_cases some : ∃ X, M.mem X L
  · obtain_dep ⟨U,sing⟩ := KP.exists_singleton kp p
    obtain_dep ⟨o,empty,_⟩ := hw.1.1
    have fu := ZF.finite_insert_l pairs zf hw (ZF.finite_empty_l pairs zf hw empty)
      (a := p) (Y := U) (fun y => (sing y).trans ⟨Or.inr,fun h => h.resolve_left (empty y)⟩)
    obtainₛ T,rect := ⟪U × L⟫ using pairs
    have sub : M.MemberSubset T H := by
      intro t ht
      obtain_dep ⟨q,hq,X,hx,code⟩ := (rect t).mp ht
      have eq := (sing q).mp hq
      subst q
      obtain_dep ⟨s,tag,hs⟩ := row X hx
      exact pairs.unique tag code ▸ hs
    obtain_dep ⟨X,hx⟩ := some
    obtain_dep ⟨t,code⟩ := pairs.total p X
    obtain_dep ⟨K,tk,cap⟩ := close T sub (ZF.finite_product_l pairs zf hw fu fl rect)
      ⟨t,(rect t).mpr ⟨p,(sing p).mpr rfl,X,hx,code⟩⟩
    apply cap p hp L fl _ A un
    intro Y hy
    obtain_dep ⟨s,c⟩ := pairs.total p Y
    exact ⟨s,c,tk s ((rect s).mpr ⟨p,(sing p).mpr rfl,Y,hy,c⟩)⟩
  intro i _
  obtain_dep ⟨U,u,_⟩ := empty_error Z hw P i
  obtain_dep ⟨V,v,_⟩ := empty_error Z hw P k
  refine ⟨U,V,u,v,?_⟩
  intro x hx
  obtain_dep ⟨X,h,_⟩ := (un x).mp hx
  exact (some ⟨X,h⟩).elim

end RandomGame
end InfinitaryCombinatorics.CountableSupport
