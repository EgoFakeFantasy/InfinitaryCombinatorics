import RandomSuccess

/-! A mixed name for the projected sequence in the first quotient. -/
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
variable {Ω : M.Domain → Prop}
local_alias "later" => extension_l M zf B R B Ω
variable (I : kpair_convention_l.Interpretation M) in
set_predicate Push_d / push_m (w f L X Y) in M using I :=
  ⟪Y ∈ L ∧ reindex_sat_l(w,f,X,Y)⟫

noncomputable def pushList : UnarySchema 4 :=
  { code := closedₛ push_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }

theoremₛ push_law (η : Env M 4) (Y : M.Domain) :
    pushList.denote η Y ↔ Push_d pairs (η.bound 3) (η.bound 2) (η.bound 1) (η.bound 0) Y := by
  unfold pushList
  exact readₛ push_sat_l pairs Z.1 (η.push Y) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest

def Reindexed (w b B R N f m θ ψ : M.Domain) : Prop :=
  Name_d M B ψ ∧ ∀ Ω, Generic_d M B R B Ω → Ω m →
    let L := extension_l M zf B R B Ω
    ∀ (ez : L.Models ZFC) (e : M.Domain → L.Domain),
      (∀ a c, Check_d M b a c → Qval_d M B R B Ω c (e a)) →
      ∀ X Y, Qval_d M B R B Ω θ X → Qval_d M B R B Ω ψ Y →
        Ng_mem_d M B R B Ω N Y ∧ Reindex_d (pairing ez) (e w) (e f) X Y

/-- Choose a prefix name for the pointwise reindexing. It is forced
to be in the lifted hull but can mix different names of that hull. -/
theoremₛ reindex_name (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (row : Row_stage_d M α B R b) (link : Row_link_d pairs α B R D V)
    (master : Mstr_d M B R B N m)
    (quot : Row_quot_d pairs α B b D N K) (name : Name_d M B τ)
    (hit : Mem_force_d M B R B m τ K) (valid : Valid Z w b B R D V Q N m τ θ)
    (can : CanShift Z w b B R D Q N f) : ∃ ψ, Reindexed Z w b B R N f m θ ψ := by
  obtain_dep ⟨u,cw,nu,_⟩ := zf_check_l M zf row.base w
  obtain_dep ⟨v,cf,nv,_⟩ := zf_check_l M zf row.base f
  obtain_dep ⟨μ,ng⟩ := ng_name_exists_l M zf B N
  let ρ := ((((Definable.nilEnv b).push u).push v).push μ).push θ
  have names : ∀ i, Name_d M B (ρ.bound i) :=
    Fin.cases valid.1 (Fin.cases ng.1 (Fin.cases nv (Fin.cases nu (fun i => Fin.elim0 i))))
  obtain_dep ⟨ψ,np,forced⟩ := select_at Z enum onto row master.1 pushList ρ names (by
    intro U gen gm η val
    obtain_dep ⟨e,chk,all,inj⟩ := check_map_l row.order zf gen
      (gen.upward m b gm row.base (row.top m master.1))
    obtain_dep ⟨r,_,_,vr⟩ := read_quotient Z row link quot name hit gen gm e chk
    have ez := preserves_zfc_l row.order Z gen
    obtain_dep ⟨xn,seq,inputs⟩ := valid.2 U gen gm ez e chk r vr _ (val 0)
    obtain_dep ⟨Y,yn,move⟩ := can m master U gen gm ez e chk all inj _ xn seq (by
      intro n hn
      obtain_dep ⟨p,H,l,hp,_,_,hq,_,hl,t⟩ := inputs n hn
      exact ⟨p,H,l,hp.1,hq,hl,t⟩)
    have ew : η.bound 3 = e w := qval_unique_l (val 3) (chk w u cw)
    have ef : η.bound 2 = e f := qval_unique_l (val 2) (chk f v cf)
    refine ⟨Y,(push_law ez η Y).mpr ?_⟩
    rw [ew,ef]
    exact ⟨(ng_value_l row.order zf gen ng (val 1) Y).mpr yn,move⟩)
  refine ⟨ψ,np,?_⟩
  intro U gen gm L ez e chk X Y vx vy
  obtain_dep ⟨A,va⟩ := name_value_l (R := R) (z := B) (U := U) ng.1
  let η := ((((Definable.nilEnv A).push (e w)).push (e f)).push A).push X
  have sat := read_at Z row pushList forced gen gm η
    (Fin.cases vx (Fin.cases va (Fin.cases (chk f v cf) (Fin.cases (chk w u cw)
      (fun i => Fin.elim0 i))))) vy
  obtain ⟨yn,move⟩ := (push_law ez η Y).mp sat
  exact ⟨(ng_value_l row.order zf gen ng va Y).mp yn,move⟩

end RandomIteration
end InfinitaryCombinatorics.CountableSupport
