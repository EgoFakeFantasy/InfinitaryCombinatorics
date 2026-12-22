import Formalizations.UniversalNull.TailFailure
import Formalizations.UniversalNull.ProtectTube
import Formalizations.UniversalNull.ImageSpeed

/-! If no positive event meets every tail, failures form a dense directed
family after the random swap. Some failure must occupy a majority of the test box. -/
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
open Prefix
variable {Φ Ψ : M.Domain}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (bs : BooleanStage_d pairs B R)
    (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
variable {Γ : M.Domain} (part : PositivePart_d M D V z I J)
    (hom : Cbh_d pairs D V z D V z s) (bij : M.IsSetBijectionFromTo pairs s D D)
    (none : ¬ ∃ u, M.mem u I ∧ TailHits_d pairs w P D V Φ Ψ I L O o e Γ q u)
local_alias "fails" => TailFailure_d pairs w P D V Φ Ψ I L O o e Γ q

include hw py onto stage part hom bij none in
theoremₛ failure_majority (hu : M.mem u B) (box : DyadicBox_d M w P U) :
    ∃ X Y p, M.mem X D ∧ ent X Y s ∧ fails Y ∧ M.mem p B ∧ ent p u R ∧
      MajorityWitness_d M B R b w X U p := by
  obtain_dep ⟨ord,_,top,_,_,names,_,step,big,_,_,_,_,_,_,reg,alg,_,_,map,cols,_⟩ := stage
  obtainₛ N,cut := ⟪X ∈ D | ∃ Y, entry_sat_l(X,Y,s) ∧
    tailFailure_sat_l(w,P,D,V,Φ,Ψ,I,L,O,o,e,Γ,q,Y)⟫ using pairs
  have sub : M.MemberSubset N D := fun x h => ((cut _).mp h).1
  have dense (x) (hx : M.mem x C) :
      ∃ y, Below_d M C S C y x ∧ ∃ Y, M.mem Y N ∧ M.mem y Y := by
    obtain_dep ⟨A,oa,xa,low⟩ := ropen_condition_l zf big hx (Insertion.proper Z hx)
    have pr : Rpr_d C S C x A := ⟨oa,xa,low⟩
    obtain_dep ⟨a,ha,aa⟩ := hom.function.2.2 _ ((reg.1 _).mpr oa)
    have nz : a ≠ z := fun eq => reg.2.1 x ((bij.1.2 _ _ _ aa (by rw [eq]; exact hom.zero)) ▸ xa)
    obtain_dep ⟨d,hd,da,bad⟩ := failure_below Z none ((part.1 _).mpr ⟨ha,nz⟩)
    obtain_dep ⟨Y,hy,yd⟩ := bij.2 _ ((part.1 _).mp hd).1
    have yn := (cut Y).mpr ⟨hy,d,yd,bad⟩
    have ny : Y ≠ z := fun eq => ((part.1 _).mp hd).2 (hom.function.1.2 _ _ _ yd (by rw [eq]; exact hom.zero))
    obtain_dep ⟨t,ty⟩ := nonempty_open Z reg ny
    have ta := ((reg.2.2 _ _).mp ((embedding_le Z alg alg hom bij.1.2 yd aa).mpr da)).2.2 t ty
    obtain ⟨tc,nt⟩ := oa.1 _ ta
    obtain_dep ⟨y,yt,yx⟩ := pr.dense_l zf big ta t (below_refl_l big tc nt)
    exact ⟨y,⟨yt.1,yt.2.1,yx⟩,Y,yn,((reg.1 _).mp hy).2.1 _ _ tc yt ty⟩
  have dir (X) (xn : M.mem X N) (Y) (yn : M.mem Y N) :
      ∃ T, M.mem T N ∧ M.MemberSubset X T ∧ M.MemberSubset Y T := by
    obtain_dep ⟨_,a,xa,fa⟩ := (cut _).mp xn
    obtain_dep ⟨_,b,yb,fb⟩ := (cut _).mp yn
    obtain_dep ⟨d,hd,ad,bd,fd⟩ := failure_union Z hw alg part
      (fun _ _ h => cols.output_mem_of_pairMember h) (fun _ _ h => (map.2 _ _ h).2.1)
      (hom.function.output_mem_of_pairMember xa) (hom.function.output_mem_of_pairMember yb) fa fb
    obtain_dep ⟨T,ht,td⟩ := bij.2 _ hd
    exact ⟨T,(cut _).mpr ⟨ht,d,td,fd⟩,
      ((reg.2.2 _ _).mp ((embedding_le Z alg alg hom bij.1.2 xa td).mpr ad)).2.2,
      ((reg.2.2 _ _).mp ((embedding_le Z alg alg hom bij.1.2 yb td).mpr bd)).2.2⟩
  obtain_dep ⟨n,hn,a,_,cyl⟩ := box
  obtain_dep ⟨X,xn,p,hp,pu,wit⟩ := majority_below Z hw py enum onto ord top names step big reg
    sub dense dir hn cyl hu
  obtain_dep ⟨hx,Y,xy,fy⟩ := (cut _).mp xn
  exact ⟨X,Y,p,hx,xy,fy,hp,pu,wit⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
