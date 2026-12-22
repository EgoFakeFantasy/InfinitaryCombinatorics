import Formalizations.UniversalNull.ForwardRow

/-! A countable collection of rows with possible positivity on the old base covers all positive events of the full input algebra. -/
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
open Forest Insertion Samples Samples.Pricing Samples.Disintegration Birth BooleanZF
variable {Γ Ψ Φ : M.Domain}
open RandomInput Prefix Support Compression
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
    (part : PositivePart_d M D V z I J)
variable (od : Cond_order_d M E₀ T₀ E₀) (hc : M.mem c₀ E₀)
    (top : ∀ p, M.mem p E₀ → ent p c₀ T₀)
    (nt : NamedCharge_d M w E₀ T₀ c₀ D V z t₀)
variable (table : ActualTable_d zf w B R b W t A T D F z V K Q X₁)
    (base : Cba_d pairs Y L o) (pos : PositivePart_d M Y L o B R)
    (cols : PriceColumns_d pairs Y L o B R K H z D V F Φ δ j)
    (ns : NamedCharge_d M w E₀ T₀ c₀ Y L o σ)
    (avg : ForwardAverage_d M w E₀ T₀ c₀ Y L o K H z D V z δ X₁ σ t₀)

section
variable (I₀ : kpair_convention_l.Interpretation M)
set_predicate RowCover_d / rowCover_m (w P G n) in M using I₀ :=
  ⟪∃ U L, Formula.satisfies_isUnion_iff(U,G) ∧ (∀ x, x ∈ L ↔ x ∈ P ∧ x ∉ U) ∧
    CantorMass.tiny_sat_l(w,n,L)⟫

set_predicate ForwardBook_d / forwardBook_m (w P B Y L o K H D V z δ X Ψ N O l μ ν Λ) in M using I₀ :=
  ⟪Formula.satisfies_cardinalLessOrEqual_iff(Λ,w) ∧
    (∀ v ∈ Λ, ∃ S G, kpair_sat_l(v,S,G) ∧ windowCells_sat_l(w,P,G) ∧
      forwardRow_sat_l(w,Y,L,o,K,H,D,V,z,δ,X,Ψ,N,O,l,μ,ν,S,G)) ∧
    ∀ q ∈ B, ∀ n ∈ w, ∃ S G, entry_sat_l(S,G,Λ) ∧ q ∈ S ∧ rowCover_sat_l(w,P,G,n)⟫
end

variable {Λ S' : M.Domain}

include hw py onto stage part table base pos cols in
theoremₛ covered_row (cells : WindowCells_d pairs w P G)
    (row : ForwardRow_d pairs w Y L o K H D V z δ X₁ Ψ N O l μ ν S' G)
    (sub : M.MemberSubset X I) (pay : ∀ x, M.mem x X → RowPays_d pairs w B R D V Ψ X₁ S' G x) :
    CoveredTable_d pairs w N O l D V z μ ν X := by
  have st := stage
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,cm,_⟩ := st
  obtain_dep ⟨E',T',c',σ,t',oe,he,high,ns,avg,support,tests⟩ := row
  obtainₛ F',ff,rule := ⟪U ∈ G ↦ y ∈ D | entry_sat_l(U,y,Ψ)⟫ using pairs
  case total =>
    intro U hu
    obtain_dep ⟨a,_,ua⟩ := cm.1 _ (cells.2.2 _ hu).1
    exact ⟨a,ua⟩
  case unique => exact fun _ _ _ _ ua ub => (cm.2 _ _ ua).2.2.1 _ ub
  case bound => exact fun _ _ _ ua => (cm.2 _ _ ua).2.1
  obtainₛ A',ran := ⟪ranₛ(F')⟫ via ff.1,ff.2.1
  refine ⟨E',T',c',t',A',oe,he,high,avg.1,
    CantorMass.trans Z (family_size Z ff ran) (ZF.finite_countable_l pairs zf hw cells.1),?_,?_⟩
  · intro a ha
    obtain_dep ⟨U,ua⟩ := (ran _).mp ha
    obtain_dep ⟨hu,read⟩ := (rule _ _).mp ua
    exact ⟨ff.output_mem_of_pairMember ua,pay_slot Z hw py enum onto stage oe he high table base pos cols
      ns avg read (cells.2.2 _ hu).2,tests _ hu _ read⟩
  intro x hx
  obtain_dep ⟨U,hu,a,ua,m⟩ := pay_row Z hw py enum onto stage part oe he high cols ns avg cells
    support ((part.1 _).mp (sub _ hx)).1 (pay _ hx)
  exact ⟨a,(ran _).mpr ⟨U,(rule _ _).mpr ⟨hu,ua⟩⟩,m⟩

include hw py onto stage part table base pos cols in
theoremₛ cover_by_rows (book : ForwardBook_d pairs w P B Y L o K H D V z δ X₁ Ψ N O l μ ν Λ) :
    ∃ M', CoveredTables_d pairs w N O l D V z I μ ν M' := by
  have st := stage
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ba,_,_,cm,_⟩ := st
  obtainₛ Z',powZ := ⟪𝒫(I)⟫
  obtainₛ H',fh,law := ⟪v ∈ Λ ↦ X ∈ Z' | ∀ x, x ∈ X ↔ x ∈ I ∧ ∃ S G,
    kpair_sat_l(v,S,G) ∧ rowPays_sat_l(w,B,R,D,V,Ψ,X₁,S,G,x)⟫ using pairs
  case total =>
    intro v _
    obtainₛ X,cut := ⟪x ∈ I | ∃ S G, kpair_sat_l(v,S,G) ∧ rowPays_sat_l(w,B,R,D,V,Ψ,X₁,S,G,x)⟫ using pairs
    exact ⟨X,cut⟩
  case unique => exact fun _ _ _ _ m n => Z.1.eq_of_same_members _ _ fun x => (m x).trans (n x).symm
  case bound => exact fun _ _ _ r => (powZ _).mpr fun x hx => ((r x).mp hx).1
  obtainₛ U',ran := ⟪ranₛ(H')⟫ via fh.1,fh.2.1
  refine ⟨U',CantorMass.trans Z (family_size Z fh ran) book.1,?_,?_⟩
  · intro X hX
    obtain_dep ⟨v,vx⟩ := (ran _).mp hX
    obtain_dep ⟨hv,test⟩ := (law _ _).mp vx
    obtain_dep ⟨S,G,sg,cells,row⟩ := book.2.1 v hv
    have sub := (powZ _).mp (fh.output_mem_of_pairMember vx)
    refine ⟨sub,covered_row Z hw py enum onto stage part table base pos cols cells row sub ?_⟩
    intro x hx
    obtain_dep ⟨_,S',G',pair,pay⟩ := (test _).mp hx
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M sg pair
    exact pay
  intro x hx
  obtain ⟨hd,nz⟩ := (part.1 _).mp hx
  obtain_dep ⟨p,hp,n,hn,fit⟩ := coverage_floor Z hw py stage enum onto table x hd nz
  obtain_dep ⟨S,G,⟨v,sg,hv⟩,ps,U,A',un,diff,small⟩ := book.2.2 _ hp _ hn
  obtain_dep ⟨S',G',pair,cells,_⟩ := book.2.1 _ hv
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M sg pair
  have cu := clopen_finite_union Z hw cells.1 (fun _ hy => (cells.2.2 _ hy).1) un
  obtain_dep ⟨A,hA⟩ := cells.2.1
  obtain_dep ⟨y,ya⟩ := (cells.2.2 _ hA).2
  obtain_dep ⟨i,_,ui⟩ := cm.1 _ cu
  obtain_dep ⟨d,m⟩ := ba.meet _ _ hd (cm.2 _ _ ui).2.1
  obtain_dep ⟨W',pr,_⟩ := cols.2.2.2.2.1 _ hp
  obtain_dep ⟨X,_,vx⟩ := fh.2.2 _ hv
  exact ⟨X,(ran _).mpr ⟨v,vx⟩,(((law _ _).mp vx).2 _).mpr
    ⟨hx,S,G,sg,p,ps,U,i,d,W',un,ui,m,pr,
      fit _ _ _ _ _ cu ⟨y,(un _).mpr ⟨A,hA,ya⟩⟩ diff small ui m pr⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
