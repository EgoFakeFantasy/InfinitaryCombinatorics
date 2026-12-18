import RandomPivot

/-! One name for the distinguished trial across all prefix generics. -/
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
variable (hE : Extensional M) (φ : UnarySchema 3) in
set_predicate Pivot_d / pivot_m (ρ:assign[0] b B R m i τ θ σ) in M using hE, φ :=
  ⟪name_sat_l(B,σ) ∧ ∃ c, check_sat_l(b,i,c) ∧
    force_at_sat_l[φ.code.erase] (consₛ(σ,consₛ(θ,consₛ(τ,consₛ(c,ρ)))),B,R,B,m)⟫

theoremₛ choose_pivot (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (row : Row_stage_d M α B R b) (link : Row_link_d pairs α B R D V)
    (quot : Row_quot_d pairs α B b D N K) (name : Name_d M B τ)
    (hit : Mem_force_d M B R B m τ K) (nt : Name_d M B θ)
    (prepared : PreparedList Z w b B R D V Q N i Y m τ θ) (env : Env M 0) :
    ∃ σ, Pivot_d (M := M) lead env b B R m i τ θ σ := by
  obtain_dep ⟨c,ci,nc,_⟩ := zf_check_l M zf row.base i
  let ρ := ((env.push c).push τ).push θ
  have names : ∀ j, Name_d M B (ρ.bound j) :=
    Fin.cases nt (Fin.cases name (Fin.cases nc (fun i => Fin.elim0 i)))
  have ex : ∃ σ, Name_d M B σ ∧ Forces_d M B R B lead.code.erase (ρ.push σ) m := by
    apply select_at Z enum onto row hit.1 lead ρ names
    intro G gen gm η val
    have ez := preserves_zfc_l row.order Z gen
    obtain_dep ⟨e,chk,_,_⟩ := check_map_l row.order zf gen (gen.upward m b gm row.base (row.top m hit.1))
    obtain_dep ⟨t,_,_,vt⟩ := read_quotient Z row link quot name hit gen gm e chk
    obtain_dep ⟨r,_,_,_,_,pivot,_⟩ := prepared G gen gm ez e chk t vt _ (val 0)
    refine ⟨e r,(lead_iff ez η _).mpr ?_⟩
    rw [qval_unique_l (val 2) (chk i c ci),qval_unique_l (val 1) vt]
    exact pivot
  obtain_dep ⟨σ,ns,law⟩ := ex
  exact ⟨σ,ns,c,ci,(forces_env_l Z.1 _ lead.code.closed _ _
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j))))) m).mpr law⟩

theoremₛ read_pivot (row : Row_stage_d M α B R b) (env : Env M 0)
    (pivot : Pivot_d (M := M) lead env b B R m i τ θ σ)
    (gen : Generic_d M B R B Ω) (gm : Ω m)
    (ez : (later).Models ZFC) (e : M.Domain → (later).Domain)
    (chk : ∀ a c, Check_d M b a c → Qval_d M B R B Ω c (e a))
    {t F p : (later).Domain} (vt : Qval_d M B R B Ω τ t)
    (vf : Qval_d M B R B Ω θ F) (vp : Qval_d M B R B Ω σ p) :
    Lead_d (later) (e i) t F p := by
  obtain_dep ⟨_,c,ci,force⟩ := pivot
  let ρ := ((env.push c).push τ).push θ
  let η := (((Definable.nilEnv (e i)).push (e i)).push t).push F
  have law : Forces_d M B R B lead.code.erase (ρ.push σ) m :=
    (forces_env_l Z.1 _ lead.code.closed _ _
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j))))) m).mp force
  exact (lead_iff ez η p).mp (read_at Z row lead law gen gm η
    (Fin.cases vf (Fin.cases vt (Fin.cases (chk i c ci) (fun i => Fin.elim0 i)))) vp)

theoremₛ pivot_value (row : Row_stage_d M α B R b) (env : Env M 0)
    (pivot : Pivot_d (M := M) lead env b B R m i τ θ σ)
    (prepared : PreparedList Z w b B R D V Q N i Y m τ θ)
    (gen : Generic_d M B R B Ω) (gm : Ω m)
    (ez : (later).Models ZFC) (e : M.Domain → (later).Domain)
    (chk : ∀ a c, Check_d M b a c → Qval_d M B R B Ω c (e a))
    (vt : Qval_d M B R B Ω τ (e t))
    {F p : (later).Domain} (vf : Qval_d M B R B Ω θ F) (vp : Qval_d M B R B Ω σ p) :
    ∃ r, M.mem r N ∧ Active M B D V Ω r ∧ ent r t V ∧ M.mem r Y ∧
      p = e r ∧ ListAt Z w B R D V Q N r Ω ez e F := by
  obtain_dep ⟨r,rn,act,rt,ry,lead',list⟩ := prepared Ω gen gm ez e chk t vt F vf
  obtain_dep ⟨_,seq⟩ := list.2.1
  exact ⟨r,rn,act,rt,ry,lead_unique ez seq.1 (read_pivot Z row env pivot gen gm ez e chk vt vf vp)
    lead',list⟩

end RandomIteration
end InfinitaryCombinatorics.CountableSupport
