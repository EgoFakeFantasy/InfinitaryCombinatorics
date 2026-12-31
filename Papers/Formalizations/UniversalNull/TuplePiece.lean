import Formalizations.UniversalNull.TupleCenter
import Formalizations.UniversalNull.TupleFront
import Formalizations.UniversalNull.FrontRectangle
import Formalizations.UniversalNull.TupleTag

/-! A simultaneous old rectangle inside a positive section defined
after adjoining the generic forest. The front is chosen before the
point, so the actual assignment of cells may depend on that point. -/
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
variable (labels : Cond_order_d M K L K) (ha : M.mem a K) (great : ∀ t, M.mem t K → ent t a L)
    (rows : RowPower_d pairs E K L D V)
variable (sys : System_d pairs w P X K L a B R)
include Z hw fe index in
theoremₛ tuple_depth (hm : M.mem m w) (hn : M.mem n w) :
    ∃ l r, M.mem l w ∧ M.mem r w ∧ M.MemberSubset m l ∧
      (∀ k, M.mem k m → ∀ i, M.mem i w → M.SuccessorOf i k →
        ∀ j, plus j i n → M.MemberSubset j l) ∧
      ∀ c, M.mem c E → ∀ i, M.mem i l → ∀ j, Bit_d M J c i w j → M.mem j r := by
  obtain_dep ⟨s,hs,deep⟩ := key_depth Z hw hm hn
  obtain_dep ⟨l,hl,ml,sl⟩ := join_nat Z hw hm hs
  obtain_dep ⟨r,hr,bound⟩ := tracks_bound Z hw fe index hl
  exact ⟨l,r,hl,hr,ml,fun k hk i hi si j sum v hv => sl v (deep k hk i hi si j sum v hv),bound⟩

variable {N₀ : Structure.{u}} (Z' : N₀.Models ZFC) (ι : M.Domain → N₀.Domain)
    (inj : Function.Injective ι)
    (all : ∀ q v, N₀.mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
local_alias "edge" => image_entry_iff_l ι inj all (KP.exists_pair kp) Z'.1
local_alias "mem" => image_member_l ι inj all
include hw py fe index labels ha rows sys Z' inj all in
theoremₛ tuple_piece {Ω : M.Domain → Prop} (gen : Generic_d M B R B Ω)
    (dense : DenseLabels_d M D V H)
    {P' A' T' s' : N₀.Domain} (fact : Factor_d (pairing Z') T' A' P') (hs : N₀.mem s' A') :
    ∃ p Y f, Ω p ∧ M.mem f D ∧ M.mem f H ∧ Clopen_d M w P Y ∧
      TupleTags_d pairs w P E J L p Y f ∧
      ∃ v, Entry_d N₀ v s' T' ∧ InsideTree_d N₀ A' (ι w) (ι Y) v := by
  have law := checked_law Z Z' ι inj all hw py
  obtain_dep ⟨w',hw',random,_⟩ := fact
  have eq := Z'.1.eq_of_same_members w' (ι w)
    (fun x => ⟨hw'.2 _ law.1.1 x,law.1.2 _ hw'.1 x⟩)
  subst w'
  obtain_dep ⟨m',hm',v,hv,vs,sep⟩ := separate_tapes Z' law.1
    (checked_finite Z Z' ι inj all fe) (check_index Z Z' ι inj all index) random hs
  obtain_dep ⟨m,hm,rfl⟩ := (all w m').mp hm'
  obtain_dep ⟨p,gp,n,hn,mn,lev,U,I,g,pn,slots,fg,recG,front⟩ :=
    generic_tuple_front Z hw py fe labels ha rows sys gen dense hm
  obtain_dep ⟨l,r,hl,hr,ml,deep,bound⟩ := tuple_depth Z hw fe index hm hn
  obtain_dep ⟨u,Y,_,⟨y,hy,ag⟩,cyl,z,zv,inside⟩ := old_center Z Z' ι inj all hw py random hv hr
  have apart := old_separated Z Z' ι inj all
    (fun c hc i hi j ij => bound c hc i (ml i hi) j ij) (sep y hy) ag
  obtain_dep ⟨σ,inje,sel⟩ := select_slots Z hw py index hm mn pn slots apart
  obtain_dep ⟨f,hf,fh,dom⟩ := front σ inje
  refine ⟨p,Y,f,gp,hf,fh,clopen_tube hr cyl,?_,z,
    random.2.2.1.trans z v s' inside.1 hv hs zv vs,inside⟩
  refine tag_slots Z hw py index hn pn slots deep hl bound lev fg recG ?_ dom cyl
  intro c hc
  obtain_dep ⟨i,hi,ci⟩ := inje.1.2.2 c hc
  exact ⟨i,hi,ci,sel c i ci⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
