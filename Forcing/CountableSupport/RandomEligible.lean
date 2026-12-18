import RandomInput

/-! An internal predicate for valid mixed trial names. -/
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
variable (hE : Extensional M) (φ : UnarySchema 4) in
set_predicate Eligible_d / eligible_m (ρ:assign[0] w b B R D V Q N m τ θ) in M using hE, φ :=
  ⟪name_sat_l(B,θ) ∧ ∃ a u g μ, six_sat_l(a,w,B,D,V,Q,N) ∧ check_sat_l(b,a,u) ∧
    gname_sat_l(B,b,g) ∧ ng_name_sat_l(B,N,μ) ∧
    force_at_sat_l[φ.code.erase] (consₛ(θ,consₛ(τ,consₛ(μ,consₛ(g,consₛ(u,ρ))))),B,R,B,m)⟫

/-- The upper bound is itself a name, so in the forward direction
one first reads it from the quotient. No fixed ground representative
is required to work across all generics. -/
theoremₛ eligible_iff (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (row : Row_stage_d M α B R b) (link : Row_link_d pairs α B R D V)
    (quot : Row_quot_d pairs α B b D N K) (name : Name_d M B τ)
    (hit : Mem_force_d M B R B m τ K) (env : Env M 0) :
    Eligible_d (M := M) inList env w b B R D V Q N m τ θ ↔ Valid Z w b B R D V Q N m τ θ := by
  constructor
  · rintro ⟨nt,a,u,g,μ,key,ca,gn,ng,forced⟩
    refine ⟨nt,?_⟩
    intro U gen gm L ez e chk r vr F vf
    obtain ⟨all,inj⟩ := check_info Z row gen (gen.upward m b gm row.base (row.top m hit.1)) e chk
    obtain_dep ⟨G,vg⟩ := name_value_l (R := R) (z := B) (U := U) gn.1
    obtain_dep ⟨Y,vy⟩ := name_value_l (R := R) (z := B) (U := U) ng.1
    let ρ := (((env.push u).push g).push μ).push τ
    let η := ((((Definable.nilEnv G).push (e a)).push G).push Y).push (e r)
    have law : Forces_d M B R B inList.code.erase (ρ.push θ) m :=
      (forces_env_l Z.1 _ inList.code.closed _ _
        (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
          (Fin.cases rfl (fun j => Fin.elim0 j)))))) m).mp forced
    have sat := read_at Z row inList law gen gm η
      (Fin.cases vr (Fin.cases vy (Fin.cases vg (Fin.cases (chk a u ca)
        (fun j => Fin.elim0 j))))) vf
    exact (options_iff Z ez e all inj (gname_value_l zf row.order gen gn vg e chk)
      (ng_value_l row.order zf gen ng vy) F).mp ((options_law ez η (image_six e all key) F).mp sat)
  rintro ⟨nt,ok⟩
  obtain_dep ⟨a,key⟩ := six Z w B D V Q N
  obtain_dep ⟨u,ca,nu,_⟩ := zf_check_l M zf row.base a
  obtain_dep ⟨g,gn⟩ := gname_exists_l zf row.base
  obtain_dep ⟨μ,ng⟩ := ng_name_exists_l M zf B N
  refine ⟨nt,a,u,g,μ,key,ca,gn,ng,?_⟩
  apply forces_countable_l row.order zf enum onto inList.code.erase inList.code.closed _
    (Fin.cases nt (Fin.cases name (Fin.cases ng.1 (Fin.cases gn.1
      (Fin.cases nu (fun j => Fin.elim0 j)))))) hit.1 (fun h => KP.mem_irrefl_d kp B (h ▸ hit.1))
  intro U gen gm ξ val
  obtain_dep ⟨e,chk,all,inj⟩ := check_map_l row.order zf gen (gen.upward m b gm row.base (row.top m hit.1))
  obtain_dep ⟨r,_,_,vr⟩ := read_quotient Z row link quot name hit gen gm e chk
  have ez := preserves_zfc_l row.order Z gen
  have ea : ξ.bound 4 = e a := qval_unique_l (val 4) (chk a u ca)
  have er : ξ.bound 1 = e r := qval_unique_l (val 1) vr
  have opts := (options_iff Z ez e all inj (gname_value_l zf row.order gen gn (val 3) e chk)
    (ng_value_l row.order zf gen ng (val 2)) (ξ.bound 0)).mpr (ok U gen gm ez e chk r vr _ (val 0))
  apply (optionsKey_sat_l (pairing ez) ez.1 ξ (.bound 4) (.bound 3) (.bound 2)
    (.bound 1) .newest).mpr
  change OptionsKey_d (pairing ez) (ξ.bound 4) (ξ.bound 3) (ξ.bound 2) (ξ.bound 1) (ξ.bound 0)
  rw [ea,er]
  exact ⟨_,_,_,_,_,_,image_six e all key,opts⟩

end RandomIteration
end InfinitaryCombinatorics.CountableSupport
