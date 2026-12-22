import Formalizations.UniversalNull.RandomTraceFamily

/-! The closure of a uniformly continuous graph on a dense set is a function.
All moduli and prefix lengths live in the model. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}

variable {A B C E F G H I J K L S U W Y v u z : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs

open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
variable {N O e o : M.Domain}

open InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
open Guardrail.Prediction
open YesMetaZFC.SetTheory.Internal

section
variable (M : Structure.{u})
set_predicate Modulus_d / modulus_m (f m n) in M :=
  ⟪∀ x y u v, entry_sat_l(x,y,f) → entry_sat_l(u,v,f) →
    CantorMass.agree_sat_l(m,x,u) → CantorMass.agree_sat_l(n,y,v)⟫

set_predicate Uniform_d / uniform_m (w f) in M :=
  ⟪∀ n ∈ w, ∃ m ∈ w, Modulus_d(f,m,n)⟫

set_predicate GraphClosure_d / graphClosure_m (w f x y) in M :=
  ⟪∀ m ∈ w, ∀ n ∈ w, ∃ u v, entry_sat_l(u,v,f) ∧
    CantorMass.agree_sat_l(m,x,u) ∧ CantorMass.agree_sat_l(n,y,v)⟫

set_predicate Extends_d / extends_m (w P f g) in M :=
  ⟪∀ x y, entry_sat_l(x,y,g) ↔ x ∈ P ∧ y ∈ P ∧ GraphClosure_d(w,f,x,y)⟫
end

theoremₛ limit_modulus (hm : M.mem m w) (hn : M.mem n w) (mod : Modulus_d M f m n)
    (ext : Extends_d M w P f g) : Modulus_d M g m n := by
  intro x y u v xy uv xu
  obtain_dep ⟨a,b,ab,xa,yb⟩ := ((ext x y).mp xy).2.2 m hm n hn
  obtain_dep ⟨c,d,cd,uc,vd⟩ := ((ext u v).mp uv).2.2 m hm n hn
  exact link yb (link (mod a b c d ab cd (link (flip xa) (link xu uc))) (flip vd))

theoremₛ limit_exists (hw : M.IsOmega w) (power : pow P w) (dense : DenseReals_d M w P Q)
    (fn : M.IsSetFunctionFromTo pairs f Q Q) (unif : Uniform_d M w f)
    (hx : M.mem x P) : ∃ y, M.mem y P ∧ GraphClosure_d M w f x y := by
  obtainₛ y,cut := ⟪i ∈ w | ∃ j ∈ w, ∀ u v, entry_sat_l(u,v,f) →
    CantorMass.agree_sat_l(j,x,u) → i ∈ v⟫
  refine ⟨y,(power y).mpr (fun i h => ((cut i).mp h).1),?_⟩
  intro m hm n hn
  obtain_dep ⟨k,hk,mod⟩ := unif n hn
  obtain_dep ⟨l,hl,ml,kl⟩ := join_nat Z hw hm hk
  obtain_dep ⟨u,hu,xu⟩ := dense.2 x hx l hl
  obtain_dep ⟨v,_,uv⟩ := fn.2.2 u hu
  have xu' : CantorMass.Agree_d M k x u := fun i hi => xu i (kl i hi)
  refine ⟨u,v,uv,fun i hi => xu i (ml i hi),?_⟩
  intro i hi
  constructor
  · intro iy
    obtain_dep ⟨_,j,hj,all⟩ := (cut i).mp iy
    obtain_dep ⟨r,hr,jr,kr⟩ := join_nat Z hw hj hk
    obtain_dep ⟨a,ha,xa⟩ := dense.2 x hx r hr
    obtain_dep ⟨b,_,ab⟩ := fn.2.2 a ha
    exact (mod a b u v ab uv (link (flip (fun s h => xa s (kr s h))) xu') i hi).mp
      (all a b ab (fun s h => xa s (jr s h)))
  intro iv
  refine (cut i).mpr ⟨(hw.isOrdinal kp).transitive n hn i hi,k,hk,?_⟩
  intro a b ab xa
  exact (mod u v a b uv ab (link (flip xu') xa) i hi).mp iv

include Z in
theoremₛ all_bits (hw : M.IsOmega w) (power : pow P w) (hx : M.mem x P) (hy : M.mem y P)
    (eq : ∀ n, M.mem n w → CantorMass.Agree_d M n x y) : x = y := by
  apply Z.1.eq_of_same_members
  intro i
  by_cases hi : M.mem i w
  · obtain_dep ⟨s,si,hs⟩ := hw.1.2 i hi
    exact eq s hs i si.predecessor_mem
  exact ⟨fun ix => (hi ((power x).mp hx i ix)).elim,fun iy => (hi ((power y).mp hy i iy)).elim⟩

theoremₛ extend_map (hw : M.IsOmega w) (power : pow P w) (dense : DenseReals_d M w P Q)
    (fn : M.IsSetFunctionFromTo pairs f Q Q) (unif : Uniform_d M w f) :
    ∃ g, M.IsSetFunctionFromTo pairs g P P ∧ Extends_d M w P f g ∧ Uniform_d M w g := by
  obtainₛ g,gn,read := ⟪x ∈ P ↦ y ∈ P | y ∈ P ∧ graphClosure_sat_l(w,f,x,y)⟫ using pairs
  case total => exact fun x hx => limit_exists Z hw power dense fn unif hx
  case unique =>
    intro x _ y v hy hv
    apply all_bits Z hw power hy.1 hv.1
    intro n hn
    obtain_dep ⟨m,hm,mod⟩ := unif n hn
    obtain_dep ⟨a,b,ab,xa,yb⟩ := hy.2 m hm n hn
    obtain_dep ⟨c,d,cd,xc,vd⟩ := hv.2 m hm n hn
    exact link yb (link (mod a b c d ab cd (link (flip xa) xc)) (flip vd))
  refine ⟨g,gn,read,?_⟩
  intro n hn
  obtain_dep ⟨m,hm,mod⟩ := unif n hn
  exact ⟨m,hm,limit_modulus hm hn mod read⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
