import RandomTrialTrace

/-! The formula stored by the internal fusion thread at an advance. -/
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
set_predicate Carry_d / carry_m (a c G L r X F) in M using I :=
  ⟪∃ w B D V Q N E J x i Y U, six_sat_l(a,w,B,D,V,Q,N) ∧ six_sat_l(c,E,J,x,i,Y,U) ∧
    options_sat_l(w,B,D,V,Q,N,G,L,r,F) ∧ relayBody_sat_l(w,D,V,Q,E,J,x,i,Y,U,X,F)⟫

noncomputable def carry : UnarySchema 6 :=
  { code := closedₛ carry_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }

theoremₛ carry_law (η : Env M 6) (F : M.Domain) :
    carry.denote η F ↔ Carry_d pairs (η.bound 5) (η.bound 4) (η.bound 3) (η.bound 2)
      (η.bound 1) (η.bound 0) F := by
  unfold carry
  exact readₛ carry_sat_l pairs Z.1 (η.push F)
    (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest

theoremₛ carry_iff (hw : M.IsOmega w) (alpha : Alphabet_d pairs w E)
    (ka : Six_d M a w B D V Q N) (kc : Six_d M c E J x i Y U)
    (row : Row_stage_d M α B R b) (gen : Generic_d M B R B Ω)
    (ez : (later).Models ZFC) (e : M.Domain → (later).Domain)
    (all : ∀ a y, y ∈ e a ↔ ∃ u, M.mem u a ∧ e u = y) (inj : Function.Injective e)
    {G L : (later).Domain} (filter : ∀ y, y ∈ G ↔ ∃ u, Ω u ∧ e u = y)
    (ng : ∀ y, y ∈ L ↔ Ng_mem_d M B R B Ω N y) (X F : (later).Domain) :
    Carry_d (pairing ez) (e a) (e c) G L (e r) X F ↔
      ListAt Z w B R D V Q N r Ω ez e F ∧ Relay Z e w D V Q E J x i Y U X F := by
  have nat := ext_omega Z row gen ez e all inj hw
  rw [← options_iff Z ez e all inj filter ng,← relay_iff Z ez e inj all hw nat alpha]
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,_,_,_,_,h,k,ok⟩
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := six_eq (image_six e all ka) h
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := six_eq (image_six e all kc) k
    exact ok
  exact fun h => ⟨_,_,_,_,_,_,_,_,_,_,_,_,image_six e all ka,image_six e all kc,h⟩

variable (hE : Extensional M) (φ : UnarySchema 6) in
set_predicate Record_d / record_m (ρ:assign[0] w b B R D V Q N E J x i Y U m τ θ ψ) in M using hE, φ :=
  ⟪name_sat_l(B,ψ) ∧ ∃ a c u v g μ, six_sat_l(a,w,B,D,V,Q,N) ∧ six_sat_l(c,E,J,x,i,Y,U) ∧
    check_sat_l(b,a,u) ∧ check_sat_l(b,c,v) ∧ gname_sat_l(B,b,g) ∧ ng_name_sat_l(B,N,μ) ∧
    force_at_sat_l[φ.code.erase]
      (consₛ(ψ,consₛ(θ,consₛ(τ,consₛ(μ,consₛ(g,consₛ(v,consₛ(u,ρ))))))),B,R,B,m)⟫

def Transit (w b B R D V Q E J x i Y U m θ ψ : M.Domain) : Prop :=
  ∀ Ω, Generic_d M B R B Ω → Ω m →
    let L := extension_l M zf B R B Ω
    ∀ e : M.Domain → L.Domain, (∀ a c, Check_d M b a c → Qval_d M B R B Ω c (e a)) →
      ∀ X F, Qval_d M B R B Ω θ X → Qval_d M B R B Ω ψ F →
        Relay Z e w D V Q E J x i Y U X F

/-- A record can be stored in an internal sequence. Reading it
recovers the continuation and its uniform window guarantee. -/
theoremₛ read_record (hw : M.IsOmega w) (alpha : Alphabet_d pairs w E)
    (row : Row_stage_d M α B R b) (link : Row_link_d pairs α B R D V)
    (quot : Row_quot_d pairs α B b D N K) (name : Name_d M B τ)
    (hit : Mem_force_d M B R B m τ K) (nt : Name_d M B θ)
    (env : Env M 0)
    (rec' : Record_d (M := M) carry env w b B R D V Q N E J x i Y U m τ θ ψ) :
    Valid Z w b B R D V Q N m τ ψ ∧ Transit Z w b B R D V Q E J x i Y U m θ ψ := by
  obtain_dep ⟨np,a,c,u,v,g,μ,ka,kc,ca,cc,gn,ng,forced⟩ := rec'
  let ρ := (((((env.push u).push v).push g).push μ).push τ).push θ
  have law : Forces_d M B R B carry.code.erase (ρ.push ψ) m :=
    (forces_env_l Z.1 _ carry.code.closed _ _
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
        (Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j)))))))) m).mp forced
  have both {A} (gen : Generic_d M B R B A) (gm : A m)
      (ez : (extension_l M zf B R B A).Models ZFC)
      (e : M.Domain → (extension_l M zf B R B A).Domain)
      (chk : ∀ a c, Check_d M b a c → Qval_d M B R B A c (e a))
      {r} (vr : Qval_d M B R B A τ (e r)) {X F}
      (vx : Qval_d M B R B A θ X) (vf : Qval_d M B R B A ψ F) :
      ListAt Z w B R D V Q N r A ez e F ∧ Relay Z e w D V Q E J x i Y U X F := by
    obtain ⟨all,inj⟩ := check_info Z row gen (gen.upward m b gm row.base (row.top m hit.1)) e chk
    obtain_dep ⟨G,vg⟩ := name_value_l (R := R) (z := B) (U := A) gn.1
    obtain_dep ⟨L,vl⟩ := name_value_l (R := R) (z := B) (U := A) ng.1
    let η := ((((((Definable.nilEnv G).push (e a)).push (e c)).push G).push L).push (e r)).push X
    have sat := read_at Z row carry law gen gm η
      (Fin.cases vx (Fin.cases vr (Fin.cases vl (Fin.cases vg
        (Fin.cases (chk c v cc) (Fin.cases (chk a u ca) (fun j => Fin.elim0 j))))))) vf
    exact (carry_iff Z hw alpha ka kc row gen ez e all inj (gname_value_l zf row.order gen gn vg e chk)
      (ng_value_l row.order zf gen ng vl) X F).mp ((carry_law ez η F).mp sat)
  refine ⟨⟨np,?_⟩,?_⟩
  · intro A gen gm L ez e chk r vr F vf
    obtain_dep ⟨X,vx⟩ := name_value_l (R := R) (z := B) (U := A) nt
    exact (both gen gm ez e chk vr vx vf).1
  intro A gen gm L e chk X F vx vf
  obtain_dep ⟨r,_,_,vr⟩ := read_quotient Z row link quot name hit gen gm e chk
  exact (both gen gm (preserves_zfc_l row.order Z gen) e chk vr vx vf).2

end RandomIteration
end InfinitaryCombinatorics.CountableSupport
