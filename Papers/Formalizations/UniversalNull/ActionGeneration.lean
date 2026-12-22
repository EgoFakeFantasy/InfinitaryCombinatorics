import Formalizations.UniversalNull.ActionNeighborhood

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P Q f g h x y u v a b i j m n r s t X Y A B V T : M.Domain}
variable {R D k l p q c d A₀ N O C E F G H I J K L S U W z o : M.Domain}
variable {X₀ X₁ Y₀ Y₁ E₀ E₁ W₀ W₁ V₀ V₁ T₀ T₁ u₀ u₁ a₀ a₁ b₀ b₁ c₀ c₁ n₀ n₁ : M.Domain}
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "fn" => M.IsSetFunctionFromTo pairs
open YesMetaZFC.SetTheory.Internal
variable {μ ν ξ η α β γ δ ρ σ τ E₂ X₂ Y₂ K₀ K₁ K₂ A₁ A₂ : M.Domain}
variable {e e₀ e₁ d₀ d₁ t₀ t₁ s₀ s₁ p₀ p₁ q₀ q₁ r₀ r₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w)
open Forest Insertion
open Support
local_alias "autoD" => Aut_d M A R A

section
variable (M : Structure.{u})
set_predicate Keeps_d / keeps_m (A S g) in M :=
  ⟪∀ x ∈ A, (∀ s ∈ S, entry_sat_l(x,x,s)) → entry_sat_l(x,x,g)⟫
set_predicate AutGroup_d / autGroup_m (A R G) in M :=
  ⟪(∀ g ∈ G, aut_sat_l(A,R,A,g)) ∧
    (∃ i ∈ G, ∀ x ∈ A, entry_sat_l(x,x,i)) ∧
    (∀ g ∈ G, ∃ f ∈ G, ∀ x y, entry_sat_l(x,y,f) ↔ entry_sat_l(y,x,g)) ∧
      ∀ f ∈ G, ∀ g ∈ G, ∃ h ∈ G, composite_sat_l(f,g,h)⟫
end

include hw in
theoremₛ countable_group (small : card S w) (gens : ∀ s, M.mem s S → autoD s) :
    ∃ G, card G w ∧ M.MemberSubset S G ∧ AutGroup_d M A R G ∧ ∀ g, M.mem g G → Keeps_d M A S g := by
  obtain_dep ⟨i,ai,defi⟩ := aut_id_l zf A R A
  obtain_dep ⟨N,ni,cnt,act,closed⟩ := countable_neighborhood Z hw small gens ai
  obtainₛ G,cut := ⟪g ∈ N | stabilizes_sat_l(N,g) ∧ keeps_sat_l(A,S,g)⟫
  have get (h : M.Domain) (ah : autoD h) (st : Stabilizes_d M N h)
      (keeps : Keeps_d M A S h) : M.mem h G := by
    obtain_dep ⟨k,hk,c⟩ := (st i ni).1
    have eq := aut_same Z (act k hk) ah (by
      intro x y
      refine (c x y).trans ⟨?_,fun xy => ⟨x,(defi x x).mpr ⟨(ah.domain x y xy).1,rfl⟩,xy⟩⟩
      rintro ⟨u,xu,uy⟩
      exact ((defi x u).mp xu).2 ▸ uy)
    exact (cut h).mpr ⟨eq ▸ hk,st,keeps⟩
  refine ⟨G,CantorMass.trans Z (CantorMass.inc Z (fun g hg => ((cut g).mp hg).1)) cnt,?_,
    ⟨fun g hg => act g ((cut g).mp hg).1,?_,?_,?_⟩,fun g hg => ((cut g).mp hg).2.2⟩
  · intro s hs
    have ag := gens s hs
    apply get s ag _ (fun x _ fix => fix s hs)
    intro h hh
    obtain_dep ⟨k,ak,c⟩ := aut_comp_l zf (act h hh) ag
    obtain_dep ⟨t,autoT,inv⟩ := aut_inverse_l zf ag
    obtain_dep ⟨l,al,m⟩ := aut_comp_l zf (act h hh) autoT
    have back := reverse_action (act h hh) autoT (f := s) (fun x y => (inv y x).symm) m
    exact ⟨⟨k,closed h hh k ak ⟨s,hs,.inl c⟩,c⟩,l,closed h hh l al ⟨s,hs,.inr back⟩,back⟩
  · have id x (hx : M.mem x A) := (defi x x).mpr ⟨hx,rfl⟩
    refine ⟨i,get i ai ?_ (fun x hx _ => id x hx),id⟩
    intro h hh
    have c : Composite_d M h i h := by
      intro x y
      refine ⟨fun xy => ⟨y,xy,id y ((act h hh).domain x y xy).2⟩,?_⟩
      rintro ⟨t,xt,ty⟩
      exact ((defi t y).mp ty).2.symm ▸ xt
    exact ⟨⟨h,hh,c⟩,h,hh,c⟩
  · intro g hg
    obtain_dep ⟨ng,stab,keep⟩ := (cut g).mp hg
    obtain_dep ⟨f,af,inv⟩ := aut_inverse_l zf (act g ng)
    exact ⟨f,get f af (reverse_stabilizer act (act g ng) inv stab)
      (fun x hx fx => (inv x x).mpr (keep x hx fx)),inv⟩
  intro f hf g hg
  obtain_dep ⟨nf,sf,kf⟩ := (cut f).mp hf
  obtain_dep ⟨ng,sg,kg⟩ := (cut g).mp hg
  obtain_dep ⟨h,ah,c⟩ := aut_comp_l zf (act f nf) (act g ng)
  exact ⟨h,get h ah (compose_stabilizer sf sg c)
    (fun x hx fx => (c x x).mpr ⟨x,kf x hx fx,kg x hx fx⟩),c⟩

theoremₛ action_of_group (group : AutGroup_d M A R G)
    (fix : ∀ x, M.mem x U ↔ M.mem x A ∧ ∀ g, M.mem g G → ent x x g) :
    Action_d pairs A R G U := by
  obtain_dep ⟨aut,⟨i,hi,id⟩,inverse,compose⟩ := group
  refine ⟨fun g hg => ⟨aut_bij_l Z.1 (KP.exists_pair kp) (aut g hg),(aut g hg).order⟩,
    fun x hx => ⟨i,hi,id x hx⟩,?_,?_,fix⟩
  · rintro x y ⟨g,hg,xy⟩
    obtain_dep ⟨f,hf,inv⟩ := inverse g hg
    exact ⟨f,hf,(inv y x).mpr xy⟩
  rintro x y z ⟨f,hf,xy⟩ ⟨g,hg,yz⟩
  obtain_dep ⟨h,hh,c⟩ := compose f hf g hg
  exact ⟨h,hh,(c x z).mpr ⟨y,xy,yz⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
