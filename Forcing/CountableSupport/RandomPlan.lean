import RandomSelection

/-! Transporting a quotient approximation to a ground decision table. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace RandomIteration
open RandomPreservation RandomCode RandomTree CantorMass RowQuotient RandomGame YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs

local_alias "mark" => Bounding.Mark_d M
local_alias "tagged" => RandomTree.Tag_d M
variable (hE : Extensional M) (φ : UnarySchema 3) in
set_predicate Pledge_d / pledge_m (ρ:assign[0] b B R m a K t) in M using hE, φ :=
  ⟪name_sat_l(B,t) ∧ ∃ u g v, check_sat_l(b,a,u) ∧ gname_sat_l(B,b,g) ∧ check_sat_l(b,K,v) ∧
    force_at_sat_l[φ.code.erase] (consₛ(t,consₛ(v,consₛ(g,consₛ(u,ρ)))),B,R,B,m)⟫

/-- A single old table K on the small forcing approximates H on the
big forcing. The accompanying name t makes *all* finite realizations
available in each prefix extension through the projection of p. -/
theoremₛ pledge (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega w) (hi : M.mem i w) (hl : M.mem l w)
    (row : Row_stage_d M α B R b) (O : Cond_order_d M D V D)
    (link : Row_link_d pairs α B R D V) (dec : Decisions_d M w D V H)
    (denseY : Dense_set_d M D V D Y) (hp : M.mem p D) (hm : M.mem m B)
    (rest : M.IsRestrictionOf pairs m p α)
    (data : Context_d M a w B D V H p l i Y) :
    ∃ K t, Decisions_d M w B R K ∧ Pledge_d (M := M) aPlan (Definable.nilEnv b) b B R m a K t := by
  obtain_dep ⟨u,ca,na,_⟩ := zf_check_l M zf row.base a
  obtain_dep ⟨g,gn⟩ := gname_exists_l zf row.base
  let ρ := ((Definable.nilEnv b).push u).push g
  have names : ∀ j, Name_d M B (ρ.bound j) :=
    Fin.cases gn.1 (Fin.cases na (fun j => Fin.elim0 j))
  obtain_dep ⟨σ,ns,real⟩ := select_at Z enum onto row hm aReal ρ names (by
    intro U gen gm η val
    have gb := gen.upward m b gm row.base (row.top m hm)
    obtain_dep ⟨e,chk,all,inj⟩ := check_map_l row.order zf gen gb
    have ea : η.bound 1 = e a := qval_unique_l (val 1) (chk a u ca)
    have ez := preserves_zfc_l row.order Z gen
    have filter := gname_value_l zf row.order gen gn (val 0) e chk
    have active := (active_iff Z link gen hp hm rest).mpr gm
    obtain_dep ⟨f,plan,batch⟩ := live_batch Z hw hi hl row O link dec denseY gen active
      ez e chk all inj filter
    exact ⟨f,(real_iff ez η (ea.symm ▸ image_context e all data) f).mpr ⟨plan,batch⟩⟩)
  obtain_dep ⟨K,clean,sound⟩ := name_decisions Z hw row.order b σ
  obtain_dep ⟨v,ck,nk,_⟩ := zf_check_l M zf row.base K
  obtain_dep ⟨t,nt,promise⟩ := select_at Z enum onto row hm aPlan (ρ.push v)
    (Fin.cases nk names) (by
    intro U gen gm η val
    have gb := gen.upward m b gm row.base (row.top m hm)
    obtain_dep ⟨e,chk,all,inj⟩ := check_map_l row.order zf gen gb
    have ez := preserves_zfc_l row.order Z gen
    have ea : η.bound 2 = e a := qval_unique_l (val 2) (chk a u ca)
    have ek : η.bound 0 = e K := qval_unique_l (val 0) (chk K v ck)
    have filter := gname_value_l zf row.order gen gn (val 1) e chk
    obtain_dep ⟨f,vf⟩ := name_value_l (R := R) (z := B) (U := U) ns
    let ξ := ((Definable.nilEnv (e a)).push (e a)).push (η.bound 1)
    have sat := read_at Z row aReal real gen gm ξ
      (Fin.cases (val 1) (Fin.cases (chk a u ca) (fun j => Fin.elim0 j))) vf
    obtain_dep ⟨F,batch⟩ := (real_iff ez ξ (image_context e all data) f).mp sat
    refine ⟨F,(plan_iff ez η (ea.symm ▸ image_context e all data) F).mpr ⟨f,batch,?_⟩⟩
    rw [ek]
    intro y hy j x hit
    obtain ⟨q,uq,rfl⟩ := (filter y).mp hy
    obtain_dep ⟨k,d,markQ,rfl,rfl⟩ := Bounding.mark_pull Z ez e inj all hit
    exact sound U gen gb ez e chk all inj f vf batch.1 q uq k d markQ)
  refine ⟨K,t,clean,nt,u,g,v,ca,gn,ck,?_⟩
  exact (forces_env_l Z.1 _ aPlan.code.closed _ _
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j)))))
    m).mp promise

end RandomIteration
end InfinitaryCombinatorics.CountableSupport
