import Formalizations.UniversalNull.RandomFubini

/-! A single track is conjugate to the first-stage column embedding. This includes the zero clopen. -/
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
open Forest Insertion Samples
open RandomInput BooleanZF
variable {Φ Ψ Δ Θ Φ₁ Ψ₁ Δ₁ Θ₁ H₁ N₁ B₁ : M.Domain}
    {b₂ H₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ k₂ Ψ₂ Φ₂ z₂ I₂ J₂ : M.Domain}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (bs : BooleanStage_d pairs B R)
    (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
    (part : PositivePart_d M D V z I J)
    (stage₂ : RandomStage_d pairs w P I J b₂ K₂ H₂ z₂ A₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ E₂ k₂ Ψ₂ Φ₂)
    (split : BitSplit_d pairs w h l)

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate TrackMap_d / trackMap_m (w P h D V z Φ Ψ G) in M using I₀ :=
  ⟪BooleanZF.cbh_sat_l(D,V,z,D,V,z,G) ∧ Formula.satisfies_isInjectionFromTo_iff(G,D,D) ∧
    (∀ p i, entry_sat_l(p,i,Φ) → entry_sat_l(i,i,G)) ∧
    ∀ U Y i j, bitPull_sat_l(w,P,h,U,Y) → entry_sat_l(U,i,Ψ) → entry_sat_l(Y,j,Ψ) →
      entry_sat_l(i,j,G)⟫

theoremₛ inverse_complete (src : Cba_d pairs D V z) (dst : Cba_d pairs D₂ V₂ z₂)
    (hom : Cbh_d pairs D V z D₂ V₂ z₂ r) (bij : M.IsSetBijectionFromTo pairs r D D₂) :
    ∃ s, Cbh_d pairs D₂ V₂ z₂ D V z s ∧ M.IsSetBijectionFromTo pairs s D₂ D ∧
      ∀ x y, ent x y s ↔ ent y x r := by
  obtainₛ s,inv,rev := ⟪invₛ(r)⟫ via bij
  exact ⟨s,dst.order_iso_l pairs src.toBoolean_d inv (fun _ _ _ _ ax by' =>
    embedding_le Z src dst hom bij.1.2 ((rev _ _).mp ax) ((rev _ _).mp by')),inv,rev⟩

include hw py onto stage part stage₂ in
theoremₛ packed_track (hom : Cbh_d pairs D V z D₂ V₂ z₂ r)
    (bij : M.IsSetBijectionFromTo pairs r D D₂) (act : PackedActs_d M w P h l Φ Ψ Φ₂ Ψ₂ r)
    (col : ColumnMap_d pairs D V z D₂ V₂ z₂ f₂ δ) (dh : Cbh_d pairs D V z D₂ V₂ z₂ δ) :
    ∃ G, TrackMap_d pairs w P h D V z Φ Ψ G ∧ Composite_d M G r δ := by
  have one := stage
  have two := stage₂
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,reg,ba,_,_,map,_⟩ := one
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ba₂,_⟩ := two
  obtain_dep ⟨s,sh,inv,rev⟩ := inverse_complete Z ba ba₂ hom bij
  obtain_dep ⟨G,fg,rule⟩ := compose_graph Z dh sh
  refine ⟨G,⟨compose_complete Z dh sh rule fg,⟨fg,?_⟩,?_,?_⟩,?_⟩
  · intro i j a ia ja
    obtain_dep ⟨x,ix,xa⟩ := (rule _ _).mp ia
    obtain_dep ⟨y,jy,ya⟩ := (rule _ _).mp ja
    exact col.1.2 _ _ _ ix ((inv.1.2 _ _ _ ya xa) ▸ jy)
  · intro p i pi
    have hi := (positive_columns Z stage part).output_mem_of_pairMember pi
    obtain_dep ⟨j,_,ij⟩ := dh.function.2.2 _ ((part.1 _).mp hi).1
    exact (rule _ _).mpr ⟨j,ij,(rev _ _).mpr (act.1 _ _ _ pi
      (principal_input_column Z ba part stage₂ col hi ij))⟩
  · intro U Y i j pre ui yj
    by_cases pos : ∃ x, M.mem x U
    · obtain_dep ⟨a,_,meet⟩ := stage_slot Z hw py enum onto stage ui pos
      have hi := (part.1 i).mpr ⟨(map.2 _ _ ui).2.1,fun eq => reg.2.1 a (eq ▸ meet.2.1)⟩
      obtain_dep ⟨x,_,ix⟩ := dh.function.2.2 _ (map.2 _ _ ui).2.1
      exact (rule _ _).mpr ⟨x,ix,(rev _ _).mpr (act.2.1 _ _ _ _ _ pre ui yj
        (principal_input_column Z ba part stage₂ col hi ix))⟩
    have none : ¬ ∃ x, M.mem x Y := by
      rintro ⟨x,hx⟩
      obtain_dep ⟨_,a,ha,_⟩ := (pre _).mp hx
      exact pos ⟨a,ha⟩
    rw [stage_empty Z hw stage ui pos,stage_empty Z hw stage yj none]
    exact (rule _ _).mpr ⟨z₂,dh.zero,sh.zero⟩
  intro x y
  constructor
  · intro xy
    obtain_dep ⟨j,_,yj⟩ := sh.function.2.2 _ (dh.function.output_mem_of_pairMember xy)
    exact ⟨j,(rule _ _).mpr ⟨y,xy,yj⟩,(rev _ _).mp yj⟩
  rintro ⟨j,xj,jy⟩
  obtain_dep ⟨t,xt,tj⟩ := (rule _ _).mp xj
  exact hom.function.1.2 _ _ _ ((rev _ _).mp tj) jy ▸ xt

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
