import Formalizations.UniversalNull.TrackBox
import Formalizations.UniversalNull.OpposeAll

/-! Subdivide one cell at an arbitrarily deep payload level while leaving
all other tracks alone. Both the graph and the partition are internal. -/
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

include Z in
theoremₛ region_graph (w P J c U k m I : M.Domain) :
    ∃ H f, fn f I H ∧ (∀ A, M.mem A H ↔ ∃ d, ent d A f) ∧
      ∀ d T, ent d T f → ∃ A, KeyTube_d pairs w P k m d A ∧ Subregion_d M w P J c U A T := by
  obtainₛ D',pd := ⟪𝒫(U)⟫
  obtainₛ f,ff,read := ⟪d ∈ I ↦ T ∈ D' | ∃ A, keyTube_sat_l(w,P,k,m,d,A) ∧
    subregion_sat_l(w,P,J,c,U,A,T)⟫ using pairs
  case total =>
    intro d _
    obtain_dep ⟨A,ca⟩ := key_tube Z w P k m d
    obtain_dep ⟨T,r⟩ := subregion Z w P J c U A
    exact ⟨T,A,ca,r⟩
  case unique =>
    rintro d _ S T ⟨A,ca,sa⟩ ⟨B,cb,tb⟩
    have eq := Z.1.eq_of_same_members A B fun x => (ca x).trans (cb x).symm
    subst B
    exact Z.1.eq_of_same_members S T fun x => (sa x).trans (tb x).symm
  case bound =>
    rintro d T _ ⟨A,_,r⟩
    exact (pd T).mpr fun x hx => ((r x).mp hx).1
  obtainₛ H,ran := ⟪ranₛ(f)⟫
  refine ⟨H,f,⟨ff.1,ff.2.1,?_⟩,ran,fun d T e => ((read d T).mp e).2⟩
  intro d hd
  obtain_dep ⟨T,_,e⟩ := ff.2.2 d hd
  exact ⟨T,(ran T).mpr ⟨d,e⟩,e⟩

include hw py fe index in
theoremₛ track_partition (hc : M.mem c E) (hk : M.mem k w) (hm : M.mem m w)
    (nm : M.MemberSubset n m) (cell : KeyTube_d pairs w P k n d A)
    (inside : ∀ u, M.mem u U → TrackIn_d M w P J c u A)
    (cu : Clopen_d M w P U) (words : pow T m)
    (cut : ∀ x, M.mem x I ↔ M.mem x T ∧ Agree_d M n d x) :
    ∃ H f, fn f I H ∧ (∀ X, M.mem X H ↔ ∃ v, ent v X f) ∧
      (∀ v X, ent v X f → ∃ A', KeyTube_d pairs w P k m v A' ∧ Subregion_d M w P J c U A' X) ∧
      fin H ∧ (∀ X, M.mem X H → Clopen_d M w P X) ∧
      (∀ X Y x, M.mem X H → M.mem Y H → M.mem x X → M.mem x Y → X = Y) ∧
      M.IsUnionOf U H ∧ ∃ X, M.mem X H := by
  obtain_dep ⟨H,f,ff,ran,read⟩ := region_graph Z w P J c U k m I
  have fi := ZF.finite_subset_l pairs zf (small_words Z hw hm words) (fun x h => ((cut x).mp h).1)
  have fh := ZF.finite_image_l pairs zf hw fi ff (by
    intro X h
    obtain_dep ⟨v,vx⟩ := (ran X).mp h
    exact ⟨v,ff.input_mem_of_pairMember vx,vx⟩)
  have init x (ag : Agree_d M n d x) : ∃ v, M.mem v I ∧ Agree_d M m v x := by
    obtain_dep ⟨v,_,vm,_,_,patch⟩ := decompose Z m x
    have vx := patch_on patch
    exact ⟨v,(cut v).mpr ⟨(words v).mpr vm,link ag (flip (trim nm vx))⟩,vx⟩
  refine ⟨H,f,ff,ran,read,fh,?_,?_,?_,?_⟩
  · intro X h
    obtain_dep ⟨v,vx⟩ := (ran X).mp h
    obtain_dep ⟨A',ca,r⟩ := read v X vx
    exact subregion_clopen Z hw py fe index hc cu (cell_clopen Z hw py hk hm ca) r
  · intro X Y x hx hy xx xy
    obtain_dep ⟨v,vx⟩ := (ran X).mp hx
    obtain_dep ⟨u,uy⟩ := (ran Y).mp hy
    obtain_dep ⟨A',ca,r⟩ := read v X vx
    obtain_dep ⟨B',cb,s⟩ := read u Y uy
    obtain_dep ⟨y,hp,ty⟩ := read_track Z py index c x
    obtain_dep ⟨_,t,ht,ut,vt⟩ := (ca y).mp (((r x).mp xx).2 y hp ty)
    have tu := (cell_iff Z hw py hk cb hk ht hp ut).mp (((s x).mp xy).2 y hp ty)
    have eq := word_eq Z words ((cut v).mp (ff.input_mem_of_pairMember vx)).1
      ((cut u).mp (ff.input_mem_of_pairMember uy)).1 vt tu.2
    exact ff.1.2 v X Y vx (eq.symm ▸ uy)
  · intro x
    constructor
    · intro hx
      obtain_dep ⟨y,hp,ty⟩ := read_track Z py index c x
      obtain_dep ⟨_,t,ht,ut,dt⟩ := (cell y).mp (inside x hx y hp ty)
      obtain_dep ⟨v,hv,vt⟩ := init t dt
      obtain_dep ⟨X,hX,vx⟩ := ff.2.2 v hv
      obtain_dep ⟨A',ca,r⟩ := read v X vx
      exact ⟨X,hX,(r x).mpr ⟨hx,(track_in Z hw py index hc hp ty).mpr
        ((ca y).mpr ⟨hp,t,ht,ut,vt⟩)⟩⟩
    rintro ⟨X,hX,xx⟩
    obtain_dep ⟨v,vx⟩ := (ran X).mp hX
    obtain_dep ⟨_,_,r⟩ := read v X vx
    exact ((r x).mp xx).1
  obtain_dep ⟨v,hv,_⟩ := init d (agree_self n d)
  obtain_dep ⟨X,hX,_⟩ := ff.2.2 v hv
  exact ⟨X,hX⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
