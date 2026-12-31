import RandomFactorLaw
import RandomSuccess

/-! A uniform prefix name for the factor club and the two maps. -/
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
variable {π : M.Domain}

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Kit_d / kit_m (a π A T z) in M using I :=
  ⟪∃ w D V Q E J, Six_d(a,w,D,V,Q,E,J) ∧ Tools_d(w,D,Q,E,J,π,A,T,z)⟫

noncomputable def kit : UnarySchema 4 :=
  { code := closedₛ kit_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }

theoremₛ kit_law (η : Env M 4) (z : M.Domain) :
    kit.denote η z ↔ Kit_d pairs (η.bound 3) (η.bound 2) (η.bound 1) (η.bound 0) z := by
  unfold kit
  exact readₛ kit_sat_l pairs Z.1 (η.push z) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest

variable (hE : Extensional M) (φ : UnarySchema 4) in
set_predicate Issued_d / issued_m (ρ:assign[0] w b α B R t D V A T E J Q π h) in M using hE, φ :=
  ⟪Wire_d(α,B,b,t,D,π) ∧ name_sat_l(B,h) ∧ ∃ a c,
    Six_d(a,w,D,V,Q,E,J) ∧ check_sat_l(b,a,c) ∧
    force_at_sat_l[φ.code.erase] (consₛ(h,consₛ(T,consₛ(A,consₛ(π,consₛ(c,ρ))))),B,R,B,b)⟫

theoremₛ issue {φ : UnarySchema 2} {ρ : Env M 0}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega w) (alpha : Alphabet_d pairs w E) (part : Partition_d pairs w J)
    (row : Row_stage_d M α B R b)
    (two : Two_step_d M B R B b A T L C S) (repr : Row_repr_d M α t C S D V)
    (link : Row_link_d pairs α B R D V) (O : Cond_order_d M D V D)
    (factor : Factor.{u} φ) (raw : names (Definable.nameSchema φ) ρ B R b A T t)
    (bank : Stock_d M w D V Q) (env : Env M 0) :
    ∃ π h, Issued_d (M := M) kit env w b α B R t D V A T E J Q π h := by
  obtain_dep ⟨π,wire⟩ := wire Z row two repr
  obtain_dep ⟨a,key⟩ := six Z w D V Q E J
  obtain_dep ⟨c,ca,nc,_⟩ := zf_check_l M zf row.base a
  have nt := ((Definable.decode Z φ ρ B R b A T t).mp raw).1
  have na : Name_d M B A := ⟨L,two.root,two.closed⟩
  have np : Name_d M B π := by
    obtain_dep ⟨_,chart,_⟩ := id wire
    exact chart.1
  let η := (((env.push c).push π).push A).push T
  have slots : ∀ i, Name_d M B (η.bound i) :=
    Fin.cases nt (Fin.cases na (Fin.cases np (Fin.cases nc (fun i => Fin.elim0 i))))
  obtain_dep ⟨h,nh,force⟩ := select_at Z enum onto row row.base kit η slots (by
    intro G gen gb ξ val
    obtain_dep ⟨e,chk,all,inj⟩ := check_map_l row.order zf gen gb
    have ez := preserves_zfc_l row.order Z gen
    have nat := ext_omega Z row gen ez e all inj hw
    have va : Qval_d M B R B G A (ξ.bound 1) := val 1
    have vt : Qval_d M B R B G T (ξ.bound 0) := val 0
    have vp : Qval_d M B R B G π (ξ.bound 2) := val 2
    have graph := wire_value Z row two repr wire gen e chk all inj va vp
    obtain ⟨order,step⟩ := factor_law Z factor row gen gb raw va vt nat
    obtain_dep ⟨z,data⟩ := tools (D := e D) (Q := e Q) (π := ξ.bound 2) ez step
      (image_alphabet Z ez e inj all hw nat alpha) (image_partition Z ez e inj all part) (by
        intro y hy
        obtain ⟨H,hq,rfl⟩ := (all Q y).mp hy
        exact send_table Z row two repr link O gen gb e chk all inj va vt order graph ((bank H).mp hq))
    refine ⟨z,(kit_law ez ξ z).mpr ?_⟩
    rw [qval_unique_l (val 3) (chk a c ca)]
    exact ⟨_,_,_,_,_,_,image_six e all key,data⟩)
  exact ⟨π,h,wire,nh,a,c,key,ca,(forces_env_l Z.1 _ kit.code.closed _ _
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (fun i => Fin.elim0 i)))))) b).mpr force⟩

theoremₛ read_tools (row : Row_stage_d M α B R b)
    (env : Env M 0) (data : Issued_d (M := M) kit env w b α B R t D V A T E J Q π h)
    (gen : Generic_d M B R B Ω) (gb : Ω b)
    (ez : (later).Models ZFC) (e : M.Domain → (later).Domain)
    (chk : ∀ a c, Check_d M b a c → Qval_d M B R B Ω c (e a))
    (all : ∀ a y, y ∈ e a ↔ ∃ u, M.mem u a ∧ e u = y)
    {P S f z : (later).Domain} (va : Qval_d M B R B Ω A P) (vt : Qval_d M B R B Ω T S)
    (vf : Qval_d M B R B Ω π f) (vz : Qval_d M B R B Ω h z) :
    Tools_d (pairing ez) (e w) (e D) (e Q) (e E) (e J) f P S z := by
  obtain_dep ⟨_,_,a,c,key,ca,force⟩ := data
  let η := (((env.push c).push π).push A).push T
  let ξ := ((((Definable.nilEnv P).push (e a)).push f).push P).push S
  have law : Forces_d M B R B kit.code.erase (η.push h) b :=
    (forces_env_l Z.1 _ kit.code.closed _ _
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
        (Fin.cases rfl (fun i => Fin.elim0 i)))))) b).mp force
  have sat := read_at Z row kit law gen gb ξ (Fin.cases vt (Fin.cases va
    (Fin.cases vf (Fin.cases (chk a c ca) (fun j => Fin.elim0 j))))) vz
  obtain_dep ⟨_,_,_,_,_,_,key',ok⟩ := (kit_law ez ξ z).mp sat
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := six_eq (image_six e all key) key'
  exact ok

end RandomIteration
end InfinitaryCombinatorics.CountableSupport
