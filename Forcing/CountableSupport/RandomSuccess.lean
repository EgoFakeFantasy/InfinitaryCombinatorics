import RandomEligible

/-! A forcing test for success both below an internal cutoff and on the full tail. -/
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
section
variable (I : kpair_convention_l.Interpretation M)

set_predicate Winning_d / winning_m (w Q E J x k G F) in M using I :=
  ⟪∃ n ∈ w, ∃ p ∈ G, ∃ H ∈ Q, ∃ l ∈ w, at_sat_l(F,n,p,H,l) ∧
    ∀ q ∈ G, window_sat_l(E,J,x,n,k,l,H,q)⟫

set_predicate WinKey_d / winKey_m (a G F) in M using I :=
  ⟪∃ w Q E J x k, six_sat_l(a,w,Q,E,J,x,k) ∧ Winning_d(w,Q,E,J,x,k,G,F)⟫
end

noncomputable def win : UnarySchema 2 :=
  { code := closedₛ winKey_m (.bound 2) (.bound 1) .newest }

variable (hE : Extensional M) (φ : UnarySchema 2) in
set_predicate Success_d / success_m (ρ:assign[0] w b D V Q E J x k s θ) in M using hE, φ :=
  ⟪∃ a u g, six_sat_l(a,w,Q,E,J,x,k) ∧ check_sat_l(b,a,u) ∧ gname_sat_l(D,b,g) ∧
    force_at_sat_l[φ.code.erase] (consₛ(θ,consₛ(g,consₛ(u,ρ))),D,V,D,s)⟫

theoremₛ ext_omega (row : Row_stage_d M α B R b) (gen : Generic_d M B R B Ω)
    (ez : (later).Models ZFC) (e : M.Domain → (later).Domain)
    (all : ∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) (inj : Function.Injective e)
    (hw : M.IsOmega w) : (later).IsOmega (e w) :=
  image_omega_l (hEN := ez.1) e inj all zf (internal_foundation_l row.order zf gen) hw
    (fun A => KP.difference_exists_d (ZF.modelsKP (ZFC.models_zf_l ez)) A (e w))

/-- Both finite success and success with cutoff ω are internal
forcing properties. A witness n must work for the entire generic
filter and the whole interval from n up to the chosen cutoff. -/
theoremₛ success_iff (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega w) (alpha : Alphabet_d pairs w E) (kw : M.MemberSubset k w)
    (row : Row_stage_d M γ D V b) (hs : M.mem s D) (name : Name_d M D θ) (env : Env M 0) :
    Success_d (M := M) win env w b D V Q E J x k s θ ↔ Succeeds Z w b D V Q E J x k s θ := by
  constructor
  · rintro ⟨a,u,g,key,ca,gn,forced⟩ U gen gs
    intro L e chk F vf
    have ez := preserves_zfc_l row.order Z gen
    obtain ⟨all,inj⟩ := check_info Z row gen (gen.upward s b gs row.base (row.top s hs)) e chk
    have nat := ext_omega Z row gen ez e all inj hw
    obtain_dep ⟨G,vg⟩ := name_value_l (R := V) (z := D) (U := U) gn.1
    have filter := gname_value_l zf row.order gen gn vg e chk
    let ρ := (env.push u).push g
    let η := (((Definable.nilEnv G).push (e a)).push G).push F
    have law : Forces_d M D V D win.code.erase (ρ.push θ) s :=
      (forces_env_l Z.1 _ win.code.closed _ _
        (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j)))) s).mp forced
    have sat := (forcing_closed_truth_l zf row.order gen win.code.erase win.code.closed
      (ρ.push θ) η (Fin.cases vf (Fin.cases vg (Fin.cases (chk a u ca)
        (fun j => Fin.elim0 j))))).mp ⟨s,gs,law⟩
    have outcome : WinKey_d (pairing ez) (e a) G F :=
      (winKey_sat_l (pairing ez) ez.1 η (.bound 2) (.bound 1) .newest).mp sat
    obtain_dep ⟨_,_,_,_,_,_,key',y,hy,c,hc,d,hd,r,hr,tag,safe⟩ := outcome
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := six_eq (image_six e all key) key'
    obtain ⟨n,hn,rfl⟩ := (all w y).mp hy
    obtain ⟨p,gp,rfl⟩ := (filter c).mp hc
    obtain ⟨H,hq,rfl⟩ := (all Q d).mp hd
    obtain ⟨l,hl,rfl⟩ := (all w r).mp hr
    exact ⟨n,p,H,l,hn,gp,hq,hl,(at_iff Z ez e all F n p H l).mp tag,
      fun q gq => (window_iff Z ez e inj all hw nat alpha kw).mp
        (safe _ ((filter _).mpr ⟨q,gq,rfl⟩))⟩
  intro good
  obtain_dep ⟨a,key⟩ := six Z w Q E J x k
  obtain_dep ⟨u,ca,nu,_⟩ := zf_check_l M zf row.base a
  obtain_dep ⟨g,gn⟩ := gname_exists_l zf row.base
  refine ⟨a,u,g,key,ca,gn,?_⟩
  apply forces_countable_l row.order zf enum onto win.code.erase win.code.closed _
    (Fin.cases name (Fin.cases gn.1 (Fin.cases nu (fun i => Fin.elim0 i))))
    hs (fun h => KP.mem_irrefl_d kp D (h ▸ hs))
  intro U gen gs η val
  have ez := preserves_zfc_l row.order Z gen
  obtain_dep ⟨e,chk,all,inj⟩ := check_map_l row.order zf gen (gen.upward s b gs row.base (row.top s hs))
  have ea : η.bound 2 = e a := qval_unique_l (val 2) (chk a u ca)
  have filter := gname_value_l zf row.order gen gn (val 1) e chk
  have nat := ext_omega Z row gen ez e all inj hw
  obtain_dep ⟨n,p,H,l,hn,gp,hq,hl,trial,safe⟩ := good U gen gs e chk _ (val 0)
  apply (winKey_sat_l (pairing ez) ez.1 η (.bound 2) (.bound 1) .newest).mpr
  change WinKey_d (pairing ez) (η.bound 2) (η.bound 1) (η.bound 0)
  rw [ea]
  have mem {a b} : e a ∈ e b ↔ M.mem a b := image_member_l e inj all
  refine ⟨_,_,_,_,_,_,image_six e all key,e n,mem.mpr hn,e p,(filter _).mpr ⟨p,gp,rfl⟩,
    e H,mem.mpr hq,e l,mem.mpr hl,(at_iff Z ez e all _ n p H l).mpr trial,?_⟩
  intro y hy
  obtain ⟨q,gq,rfl⟩ := (filter y).mp hy
  exact (window_iff Z ez e inj all hw nat alpha kw).mpr (safe q gq)

end RandomIteration
end InfinitaryCombinatorics.CountableSupport
