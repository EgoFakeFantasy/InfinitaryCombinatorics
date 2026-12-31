import Formalizations.UniversalNull.RowFront
import Formalizations.UniversalNull.ExtendedCylinder
import Formalizations.UniversalNull.TapeSeparation

/-! A tuple separated at depth m selects distinct forest slots at
every depth n at least m. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
variable {N O C e o u v : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
variable {α β γ δ : M.Domain}
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open InfinitaryCombinatorics.Formalizations.UniversalNull.Support
open RandomInput Insertion
variable {f₁ f₂ f₃ g₁ g₂ g₃ H₁ H₂ H₃ h₁ h₂ h₃ u₁ u₂ u₃ π ψ : M.Domain}
variable {a₀ a₁ c₀ c₁ k₀ k₁ i₀ i₁ n₀ n₁ x₀ x₁ y₀ y₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w) (fe : Finite_d pairs w E)
    (index : TapeIndex_d M w E J)
variable (hm : M.mem m w) (hn : M.mem n w) (mn : M.MemberSubset m n)
    (pn : pow U n) (slots : prod I n U) {σ : M.Domain}

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate SelectsSlot_d / selectsSlot_m (w P J m n u c i) in M using I₀ :=
  ⟪∃ y ∈ P, tape_sat_l(w,J,c,w,u,y) ∧ ∃ k ∈ m, ∃ x ∈ P,
    unary_sat_l(w,k,x,y) ∧ Forest.slot_sat_l(n,i,k,x)⟫

include Z hw py index hm in
theoremₛ decoded_tape (sep : SeparatedTapes_d M w E J m u) (hc : M.mem c E) :
    ∃ y, M.mem y P ∧ Tape_d M w J c w u y ∧ ∃ k, M.mem k m ∧
      ∃ x, M.mem x P ∧ Unary_d pairs w k x y := by
  obtain_dep ⟨y,hy,ty⟩ := read_track Z py index c u
  refine ⟨y,hy,ty,unary_find Z hw py hm ?_⟩
  intro full
  apply sep c hc c hc
  intro i hi k l ik _
  exact iff_of_true ((ty i ((hw.isOrdinal kp).transitive m hm i hi) k ik).mpr (full i hi)) (.inl rfl)

include Z hw py index hm mn pn slots in
theoremₛ select_slots (sep : SeparatedTapes_d M w E J m u) :
    ∃ σ, M.IsSetInjectionFromTo pairs σ E I ∧
      ∀ c i, ent c i σ → SelectsSlot_d pairs w P J m n u c i := by
  have mw := (hw.isOrdinal kp).transitive.memberSubset hm
  obtainₛ σ,fn,read := ⟪c ∈ E ↦ i ∈ I | selectsSlot_sat_l(w,P,J,m,n,u,c,i)⟫ using pairs
  case total =>
    intro c hc
    obtain_dep ⟨y,hy,ty,k,hk,x,hx,xy⟩ := decoded_tape Z hw py index hm sep hc
    obtain_dep ⟨i,_,ix⟩ := slot_exists Z pn slots (mn k hk) x
    exact ⟨i,y,hy,ty,k,hk,x,hx,xy,ix⟩
  case unique =>
    rintro c hc i j ⟨y,hy,ty,k,hk,x,hx,xy,ix⟩ ⟨b,hb,tb,l,hl,a,ha,ab,ja⟩
    have eq := track_eq Z hw py index hc hy hb ty tb
    subst b
    obtain ⟨rfl,rfl⟩ := unary_decode Z hw py (mw k hk) (mw l hl) hx ha xy ab
    exact Forest.slot_unique Z ix ja
  case bound =>
    rintro c i _ ⟨_,_,_,k,hk,_,_,_,y,ky,yn,_⟩
    exact (slots i).mpr ⟨k,mn k hk,y,(pn y).mpr yn,ky⟩
  refine ⟨σ,⟨fn,?_⟩,fun c i ci => ((read c i).mp ci).2⟩
  intro c d i ci di
  obtain_dep ⟨hc,y,_,ty,k,_,x,_,⟨j,hj,sj,xy⟩,v,kv,_,xv⟩ := (read c i).mp ci
  obtain_dep ⟨hd,b,_,tb,l,_,a,_,⟨r,_,sr,ab⟩,z,lz,_,az⟩ := (read d i).mp di
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M kv lz
  have eq := sr.eq Z.1 sj
  subst r
  have yb := attach_agree Z hw hj hm xy ab (trim mn (link xv (flip az)))
  apply Classical.byContradiction
  intro ne
  apply sep c hc d hd
  intro t ht p q tp tq
  rw [ty t (mw _ ht) p tp,tb t (mw _ ht) q tq,yb t ht]
  exact ⟨Or.inr,fun h => h.resolve_left ne⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
