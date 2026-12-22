import Formalizations.UniversalNull.KeyTube

/-! Splicing along a clopen subset of one payload. A replacement row
may have a different default label, since it is used only at one key. -/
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
variable (hw : M.IsOmega w) (py : pow P w) (sys : System_d pairs w P X K L a B R)
    (labels : Cond_order_d M K L K) (great : ∀ t, M.mem t K → ent t a L)
local_alias "lab" => Forest.Label_d M
include hw sys

theoremₛ splice_key (hk : M.mem k w) (hp : M.mem p B) (cl : Clopen_d M w P U)
    (fq : fn q X K) (hm : M.mem m w) (lev : Level_d M w P t q m) :
    ∃ r, M.mem r B ∧ (∀ x, M.mem x U → ∀ y, lab q k x y → lab r k x y) ∧
      ∀ j x, (j = k → ¬ M.mem x U) → ∀ y, lab p j x y → lab r j x y := by
  obtain_dep ⟨fp,i,hi,lp⟩ := (sys.2.1 p).mp hp
  obtain_dep ⟨n,hn,dec⟩ := cl.2
  obtain_dep ⟨l,sl,hl⟩ := hw.1.2 k hk
  obtain_dep ⟨d,hd,ld,nd⟩ := join_nat Z hw hl hn
  obtain_dep ⟨e,he,ie,me⟩ := join_nat Z hw hi hm
  obtain_dep ⟨o,ho,do',eo⟩ := join_nat Z hw hd he
  have ko := do' k (ld k sl.predecessor_mem)
  have l₁ := level_mono lp (fun x h => eo x (ie x h))
  have l₂ := level_mono lev (fun x h => eo x (me x h))
  have no : M.MemberSubset n o := fun x h => do' x (nd x h)
  obtainₛ r,fr,read := ⟪u ∈ X ↦ y ∈ K | ∃ j x, kpair_sat_l(u,j,x) ∧
    ((j = k ∧ x ∈ U ∧ entry_sat_l(u,y,q)) ∨ ((j = k → x ∉ U) ∧ entry_sat_l(u,y,p)))⟫ using pairs
  case total =>
    intro u hu
    obtain_dep ⟨j,_,x,_,key⟩ := (sys.1 u).mp hu
    by_cases h : j = k ∧ M.mem x U
    · obtain_dep ⟨y,_,uy⟩ := fq.2.2 u hu
      exact ⟨y,j,x,key,.inl ⟨h.1,h.2,uy⟩⟩
    obtain_dep ⟨y,_,uy⟩ := fp.2.2 u hu
    exact ⟨y,j,x,key,.inr ⟨fun e h' => h ⟨e,h'⟩,uy⟩⟩
  case unique =>
    rintro u _ y z ⟨j,x,ka,ha⟩ ⟨l,v,kb,hb⟩
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M ka kb
    rcases ha with ⟨e,h,f⟩|⟨n,f⟩ <;> rcases hb with ⟨e',h',g⟩|⟨n',g⟩
    · exact fq.1.2 u y z f g
    · exact (n' e h).elim
    · exact (n e' h').elim
    exact fp.1.2 u y z f g
  case bound =>
    rintro _ _ _ ⟨_,_,_,(⟨_,_,e⟩|⟨_,e⟩)⟩
    · exact fq.output_mem_of_pairMember e
    exact fp.output_mem_of_pairMember e
  have takeQ x (hx : M.mem x U) y (xy : lab q k x y) : lab r k x y := by
    obtain_dep ⟨u,key,uy⟩ := xy
    exact ⟨u,key,(read u y).mpr ⟨fq.input_mem_of_pairMember uy,k,x,key,.inl ⟨rfl,hx,uy⟩⟩⟩
  have takeP j x (out : j = k → ¬ M.mem x U) y (xy : lab p j x y) : lab r j x y := by
    obtain_dep ⟨u,key,uy⟩ := xy
    exact ⟨u,key,(read u y).mpr ⟨fp.input_mem_of_pairMember uy,j,x,key,.inr ⟨out,uy⟩⟩⟩
  refine ⟨r,(sys.2.1 r).mpr ⟨fr,o,ho,?_,?_⟩,takeQ,takeP⟩
  · intro j hj out x hx
    exact takeP j x (fun e _ => out (e.symm ▸ ko)) a (l₁.1 j hj out x hx)
  rintro j hj x hx y hy ag z ⟨u,key,uz⟩
  obtain_dep ⟨_,l,v,kv,h⟩ := (read u z).mp uz
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M key kv
  rcases h with ⟨rfl,hx',uq⟩ | ⟨out,up⟩
  · exact takeQ y (dec x hx' y hy (trim no ag)) z (l₂.2 _ hk x hx y hy ag z ⟨u,key,uq⟩)
  exact takeP j y (fun e h => out e (dec y h x hx (flip (trim no ag)))) z
    (l₁.2 j hj x hx y hy ag z ⟨u,key,up⟩)

theoremₛ paint_cell (hk : M.mem k w) (hn : M.mem n w) (hp : M.mem p B) (ht : M.mem t K)
    (d : M.Domain) :
    ∃ r, M.mem r B ∧ ConstantOn_d M P k n d r t ∧
      ∀ j x, M.mem x P → (j = k → ¬ Agree_d M n d x) → ∀ y, lab p j x y → lab r j x y := by
  obtainₛ q,fq,read := ⟪i ∈ X ↦ y ∈ K | y = t⟫ using pairs
  have all j (hj : M.mem j w) x (hx : M.mem x P) : lab q j x t := by
    obtain_dep ⟨u,key⟩ := (pairs).total j x
    exact ⟨u,key,(read u t).mpr ⟨(sys.1 u).mpr ⟨j,hj,x,hx,key⟩,rfl⟩⟩
  have lev : Level_d M w P t q n := by
    refine ⟨fun j hj _ => all j hj,?_⟩
    intro j hj x hx y hy _ z xz
    exact (Forest.unique Z fq (all j hj x hx) xz) ▸ all j hj y hy
  obtain_dep ⟨U,cyl⟩ := tube Z P n d
  obtain_dep ⟨r,hr,put,keep⟩ := splice_key Z hw sys hk hp (clopen_tube hn cyl) fq hn lev
  exact ⟨r,hr,fun x hx ag => put x ((cyl x).mpr ⟨hx,ag⟩) t (all k hk x hx),
    fun j x _ out => keep j x fun e h => out e ((cyl x).mp h).2⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
