import Formalizations.UniversalNull.LawQuantile

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Laws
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
variable (hw : M.IsOmega w) (py : pow P w)
open InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open Mesh
local_alias "val" => UnitReal_d pairs w
local_alias "bor" => Borel_d pairs w P

variable (M : Structure.{u}) in
set_predicate Match_d / match_m (D f μ ν X) in M :=
  ⟪∃ Y s r, pre_sat_l(D,f,X,Y) ∧ entry_sat_l(Y,s,μ) ∧ entry_sat_l(X,r,ν) ∧ valueEq_sat_l(s,r)⟫

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate Push_d / push_m (w P D f μ ν) in M using I₀ :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(f,D,P) ∧
    ∀ X, borel_sat_l(w,P,X) → Laws.match_sat_l(D,f,μ,ν,X)⟫

variable (ma : Law_d pairs w P μ) (mb : Law_d pairs w P ν)
    (cc : Cuts_d M w P C)
variable (ff : fn f D P) (qf : Quantile_d pairs P C μ ν f)

include Z in
theoremₛ pre_unique (a : Pre_d M D f X U) (b : Pre_d M D f X V) : U = V :=
  Z.1.eq_of_same_members _ _ fun x => (a x).trans (b x).symm

include ff in
theoremₛ lookup (a : Pre_d M D f X U) (xy : ent x y f) : M.mem x U ↔ M.mem y X := by
  refine ⟨?_,fun h => (a _).mpr ⟨ff.input_mem_of_pairMember xy,y,h,xy⟩⟩
  intro xu
  obtain ⟨_,v,hv,xv⟩ := (a _).mp xu
  exact ff.1.2 x v y xv xy ▸ hv

theoremₛ pre_mono (a : Pre_d M D f X U) (b : Pre_d M D f Y V)
    (sub : M.MemberSubset X Y) : M.MemberSubset U V := by
  intro x xu
  obtain ⟨xd,y,yx,xy⟩ := (a _).mp xu
  exact (b _).mpr ⟨xd,y,sub _ yx,xy⟩

include ff in
theoremₛ pre_diff (a : Pre_d M D f X U) (b : Pre_d M D f Y V)
    (c : Pre_d M D f T W) (diff : Minus_d M X Y T) : Minus_d M U V W := by
  intro x
  constructor
  · intro xw
    obtain ⟨_,y,yt,xy⟩ := (c _).mp xw
    rw [lookup Z ff a xy,lookup Z ff b xy]
    exact (diff _).mp yt
  rintro ⟨xu,n⟩
  obtain ⟨_,y,yx,xy⟩ := (a _).mp xu
  exact (lookup Z ff c xy).mpr ((diff _).mpr ⟨yx,fun g => n ((lookup Z ff b xy).mpr g)⟩)

include ma in
theoremₛ matched_pre (h : Match_d M D f μ ν X) (a : Pre_d M D f X Y) : bor Y := by
  obtain ⟨U,s,_,b,us,_⟩ := h
  exact pre_unique Z b a ▸ borel Z ma us

include ma mb in
theoremₛ matched_price (h : Match_d M D f μ ν X) (a : Pre_d M D f X Y)
    (ys : ent Y s μ) (xr : ent X r ν) : ValueEq_d M s r := by
  obtain ⟨U,i,j,b,ui,xj,eq⟩ := h
  have e := pre_unique Z b a
  subst U
  rwa [unique Z ma ui ys,unique Z mb xj xr] at eq

include hw py ma mb cc qf in
theoremₛ match_cut (kc : M.mem K C) : Match_d M P f μ ν K := by
  obtain ⟨r,kr⟩ := mb.1 K (borel_open Z (open_of_clopen ((cc _).mp kc).1))
  by_cases e : K = P
  · subst K
    obtain ⟨s,ps⟩ := ma.1 P (borel Z mb kr)
    refine ⟨P,s,r,?_,ps,kr,normalized Z mb kr (price Z ma ps),normalized Z ma ps (price Z mb kr)⟩
    intro x
    exact ⟨fun xp => ⟨xp,qf.1.2.2 _ xp⟩,And.left⟩
  obtain ⟨U,hu⟩ := region Z cc μ r
  have op := region_open cc hu
  obtain ⟨s,us⟩ := ma.1 U (borel_open Z op)
  refine ⟨U,s,r,?_,us,kr,region_mass Z hw py ma mb cc kr hu us⟩
  intro x
  constructor
  · intro xu
    obtain ⟨y,_,xy⟩ := qf.1.2.2 _ (op.1 _ xu)
    exact ⟨op.1 _ xu,y,(quantile_region Z mb qf kc kr e xy hu).mpr xu,xy⟩
  rintro ⟨_,y,yk,xy⟩
  exact (quantile_region Z mb qf kc kr e xy hu).mp yk

end InfinitaryCombinatorics.Formalizations.UniversalNull.Laws
