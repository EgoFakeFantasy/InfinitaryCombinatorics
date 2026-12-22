import Formalizations.UniversalNull.HalfCover
import Formalizations.UniversalNull.OldMajority

/-! A strict majority leaves a positive part after deleting every subcylinder with at most half. Cover a putative null remainder at the next precision and use compactness. -/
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
open Forest Insertion Support Prefix RandomInput
local_alias "half" => AtMostHalf_d pairs w P
local_alias "clop" => Clopen_d M w P

theoremₛ box_clopen (box : DyadicBox_d M w P U) : clop U := by
  obtain ⟨n,hn,_,_,cyl⟩ := box
  exact clopen_tube hn cyl

include hw py in
theoremₛ majority_core (cu : clop U) (maj : ¬ half U s) :
    ∃ R, Meas_d pairs w P R ∧ ¬ Null_d pairs w P R ∧ M.MemberSubset R U ∧
      ∀ V, DyadicBox_d M w P V → M.MemberSubset V U → half V s → ∀ x, M.mem x R → ¬ M.mem x V := by
  obtainₛ Q,pq := ⟪𝒫(P)⟫
  obtainₛ I,read := ⟪V ∈ Q | dyadicBox_sat_l(w,P,V) ∧ V ⊆ U ∧ atMostHalf_sat_l(w,P,V,s)⟫ using pairs
  obtainₛ B,bad := ⟪x ∈ P | ∃ V ∈ I, x ∈ V⟫
  obtainₛ R,cut := ⟪x ∈ U | x ∉ B⟫
  have op V (h : M.mem V I) := open_of_clopen (box_clopen ((read _).mp h).2.1)
  have ob : Open_d M w P B := by
    refine ⟨fun x h => ((bad _).mp h).1,?_⟩
    intro x h
    obtain ⟨_,V,hv,xv⟩ := (bad _).mp h
    obtain ⟨n,hn,inside⟩ := (op _ hv).2 x xv
    exact ⟨n,hn,fun y hy a => (bad _).mpr ⟨hy,V,hv,inside y hy a⟩⟩
  refine ⟨R,meas_diff Z hw py (meas_open Z hw py (open_of_clopen cu)) (meas_open Z hw py ob) cut,
    ?_,fun x h => ((cut _).mp h).1,?_⟩
  · intro nul
    apply maj
    intro i hi
    obtain_dep ⟨j,sj,hj⟩ := hw.1.2 _ hi
    obtain_dep ⟨O,oo,light,cov⟩ := nul.2 j hj
    obtainₛ L,only := ⟪{O}⟫
    obtainₛ H,both := ⟪I ∪ L⟫
    obtain_dep ⟨J,fj,sub,cover⟩ := compact_piece Z hw py cu (I := H) (by
      intro V h
      rcases (both _).mp h with yes|no
      · exact op V yes
      exact ((only V).mp no).symm ▸ oo) (by
      intro x xu
      by_cases xb : M.mem x B
      · obtain ⟨_,V,vi,xv⟩ := (bad _).mp xb
        exact ⟨V,(both _).mpr (.inl vi),xv⟩
      exact ⟨O,(both _).mpr (.inr ((only _).mpr rfl)),cov x ((cut x).mpr ⟨xu,xb⟩)⟩)
    obtainₛ F,fi := ⟪X ∈ J | X ∈ I⟫
    obtainₛ t,trimmed := ⟪x ∈ s | x ∉ O⟫
    have ff := ZF.finite_subset_l pairs zf fj (fun X h => ((fi X).mp h).1)
    have small V (vf : M.mem V F) : DyadicBox_d M w P V ∧ half V t := by
      obtain ⟨_,box,_,le⟩ := (read _).mp ((fi _).mp vf).2
      exact ⟨box,half_subset Z le (fun x h _ => ((trimmed _).mp h).1)⟩
    have le : half U t := by
      apply half_cover Z hw py ff small U cu
      intro x hx xu
      obtain ⟨V,vj,xv⟩ := cover x xu
      rcases (both _).mp (sub _ vj) with vi|vo
      · exact ⟨V,(fi _).mpr ⟨vj,vi⟩,((read _).mp vi).2.2.1,xv⟩
      exact (((trimmed _).mp hx).2 (((only _).mp vo) ▸ xv)).elim
    obtain_dep ⟨E,X,Y,er,cx,cy,parts,fits,yes⟩ := le j hj
    obtain_dep ⟨W,ew,un⟩ := error_add Z hw py hj sj.predecessor_mem er ⟨oo,light⟩
    exact ⟨W,X,Y,ew,cx,cy,parts,fits,fun x xs xu out =>
      yes x ((trimmed _).mpr ⟨xs,fun h => out ((un _).mpr (.inr h))⟩)
        xu (fun h => out ((un _).mpr (.inl h)))⟩
  intro V box vu h x xr xv
  exact ((cut _).mp xr).2 ((bad _).mpr ⟨cu.1 x (vu x xv),V,
    (read _).mpr ⟨(pq _).mpr (box_clopen box).1,box,vu,h⟩,xv⟩)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
