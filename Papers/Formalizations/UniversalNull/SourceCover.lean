import Formalizations.UniversalNull.SourceGap
import Formalizations.UniversalNull.MajoritySeed
import Formalizations.UniversalNull.SideJoin

/-! Decompose the retained part into the actual source cells of the prefix move. -/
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
open Prefix RandomInput Forest Insertion
local_alias "plus" => M.IsOrdinalAddition pairs

variable (Λ : kpair_convention_l.Interpretation M) in
set_predicate Retained_d / retained_m (w P i U d m L) in M using Λ :=
  ⟪∃ I J H, twoParts_sat_l(U,I,J) ∧ CantorMass.clopen_sat_l(w,P,I) ∧
    CantorMass.clopen_sat_l(w,P,J) ∧ CantorMass.tiny_sat_l(w,d,J) ∧
    finite_sat_l(w,H) ∧ (∀ V ∈ H, CantorMass.clopen_sat_l(w,P,V)) ∧
    (∀ V W x, V ∈ H → W ∈ H → x ∈ V → x ∈ W → Formula.satisfies_extensionalEq_iff_eq(V,W)) ∧
    Formula.satisfies_isUnion_iff(I,H) ∧ (∃ V, V ∈ H) ∧
    ∀ V ∈ H, ∃ c ∈ L, ∃ t, Prefix.tile_sat_l(c,i,m,t) ∧ CantorMass.tube_sat_l(P,m,t,V)⟫

include hw py in
theoremₛ retained_cover (cu : Clopen_d M w P U) (au : M.mem a U)
    (du : Decided_d M P U j) (hj : M.mem j w) (hk : M.mem k L)
    (sel : Selected_d M P L j Y) (key : ∀ i x, ent i x Y ↔ i = k ∧ M.mem x U)
    (hs : M.mem s w) (ds : M.mem d s) (add : plus m j s) (jm : M.mem j m)
    (src : Sources_d M L j m Y C) (remn : Remainder_d pairs w P L j m Y C) :
    Retained_d pairs w P k U d m C := by
  obtain_dep ⟨I,J,parts,ci,cj,small,read⟩ := decided_gap Z hw py cu du hj hs ds add jm
  have hm := ZF.ordinalAddition_mem_omega zf pairs hw hj hs add
  have le := ((hw.isOrdinal kp).mem hm).transitive.memberSubset jm
  obtainₛ Q,pq := ⟪𝒫(P)⟫
  obtainₛ H,cut := ⟪V ∈ Q | ∃ c ∈ C, ∃ t, tile_sat_l(c,k,m,t) ∧ CantorMass.tube_sat_l(P,m,t,V)⟫
  have bounded V (hv : M.mem V H) : M.MemberSubset V P ∧ Decided_d M P V m := by
    obtain_dep ⟨vq,_,_,_,_,cv⟩ := (cut _).mp hv
    exact ⟨(pq _).mp vq,fun x hx y hy xy => (cv _).mpr ⟨hy,link ((cv _).mp hx).2 xy⟩⟩
  have cell c t (hc : M.mem c C) (ct : Tile_d M c k m t) : ∃ V, M.mem V H ∧ Tube_d M P m t V := by
    obtain_dep ⟨V,cv⟩ := tube Z P m t
    exact ⟨V,(cut _).mpr ⟨(pq _).mpr (clopen_tube hm cv).1,c,hc,t,ct,cv⟩,cv⟩
  refine ⟨I,J,H,parts,ci,cj,small,CantorMass.finite_level Z hw py hm bounded,
    fun V h => ⟨(bounded V h).1,m,hm,(bounded V h).2⟩,?_,?_,?_,fun V h => ((cut V).mp h).2⟩
  · intro V W x hv hw' xv xw
    obtain_dep ⟨_,_,_,_,_,cv⟩ := (cut _).mp hv
    obtain_dep ⟨_,_,_,_,_,cw⟩ := (cut _).mp hw'
    have ag := link ((cv x).mp xv).2 (flip ((cw x).mp xw).2)
    exact Z.1.eq_of_same_members V W fun y => (cv y).trans
      ((and_congr_right fun _ => ⟨link (flip ag),link ag⟩).trans (cw y).symm)
  · intro x
    have cov (hx : M.mem x P) := covered Z hw py hm le sel src hk hx
    constructor
    · intro xi
      obtain ⟨xu,off⟩ := (read x).mp xi
      have hx := ci.1 x xi
      obtain_dep ⟨c,hc,i,t,ct,tx⟩ := (cov hx).mpr ⟨(key _ _).mpr ⟨rfl,xu⟩,off⟩
      obtain ⟨_,rfl,_⟩ := source_info src hc ct
      obtain_dep ⟨V,hv,cv⟩ := cell c t hc ct
      exact ⟨V,hv,(cv x).mpr ⟨hx,tx⟩⟩
    rintro ⟨V,hv,xv⟩
    obtain_dep ⟨_,c,hc,t,ct,cv⟩ := (cut _).mp hv
    obtain ⟨hx,tx⟩ := (cv x).mp xv
    obtain ⟨kx,off⟩ := (cov hx).mp ⟨c,hc,m,t,ct,tx⟩
    exact (read x).mpr ⟨((key _ _).mp kx).2,off⟩
  have ha := cu.1 a au
  have ka := (key k a).mpr ⟨rfl,au⟩
  obtain_dep ⟨c,hc,t,ct,_⟩ := (remn k hk a ha ka).1
  obtain_dep ⟨V,hv,_⟩ := cell c t hc ct
  exact ⟨V,hv⟩

include hw py in
theoremₛ source_partition (hn : M.mem n w) (ha : M.mem a P) (cyl : Tube_d M P n a U)
    (nj : M.MemberSubset n j) (hj : M.mem j w) (hk : M.mem k L)
    (sel : Selected_d M P L j Y) (key : ∀ i x, ent i x Y ↔ i = k ∧ M.mem x U)
    (hs : M.mem s w) (ds : M.mem d s) (add : plus m j s) (jm : M.mem j m)
    (src : Sources_d M L j m Y C) (remn : Remainder_d pairs w P L j m Y C) :
    ∃ I J H, TwoParts_d M U I J ∧ Clopen_d M w P I ∧ Clopen_d M w P J ∧ Tiny_d pairs w d J ∧
      fin H ∧ (∀ V, M.mem V H → Clopen_d M w P V) ∧
      (∀ V W x, M.mem V H → M.mem W H → M.mem x V → M.mem x W → V = W) ∧
      M.IsUnionOf I H ∧ (∃ V, M.mem V H) ∧
      ∀ V, M.mem V H → ∃ c, M.mem c C ∧ ∃ t, Tile_d M c k m t ∧ Tube_d M P m t V :=
  retained_cover Z hw py (clopen_tube hn cyl) ((cyl a).mpr ⟨ha,fun _ _ => Iff.rfl⟩)
    (fun x hx y hy eq => (cyl y).mpr ⟨hy,link ((cyl x).mp hx).2 (trim nj eq)⟩)
    hj hk sel key hs ds add jm src remn

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
