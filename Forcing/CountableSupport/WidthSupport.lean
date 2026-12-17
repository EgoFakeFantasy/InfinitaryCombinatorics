import WidthRead
import YesMetaZFC.SetTheory.Combinatorics.Splitting

/-! The positive slots may be arbitrarily sparse. Enumerate them in
increasing order inside the model and put a singleton at each one. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace WidthCoding
open Miller
variable {w h E L J H s i t f A y j X k : M.Domain}

variable {U D g : M.Domain}

variable (M : Structure.{u}) in
set_predicate Positive_d / positive_m (w h) in M :=
  ⟪∀ m ∈ w, ∃ j ∈ w, m ∈ j ∧ ∃ k, entry_sat_l(j,k,h) ∧ ¬ Formula.satisfies_isEmpty_iff(k)⟫

def Enumeration (I : kpair_convention_l.Interpretation M) (w h U D : M.Domain) : Prop :=
  InfiniteReal_d M w U ∧
  (∀ j, M.mem j U → ∃ k, Entry_d M j k h ∧ ∃ t, M.mem t k) ∧
  M.IsSetBijectionFromTo I D w U ∧
  ∀ i l j v, M.mem i l → Entry_d M i j D → Entry_d M l v D → M.mem j v

theoremₛ enumeration (hw : M.IsOmega w) (pos : Positive_d M w h) :
    ∃ U D, Enumeration pairs w h U D := by
  obtainₛ U,law := ⟪j ∈ w | ∃ k, entry_sat_l(j,k,h) ∧ ¬ Formula.satisfies_isEmpty_iff(k)⟫
  have inf : InfiniteReal_d M w U := by
    refine ⟨fun j hj => ((law j).mp hj).1,fun m hm => ?_⟩
    obtain_dep ⟨j,hj,mj,k,jk,non⟩ := pos m hm
    exact ⟨j,(law j).mpr ⟨hj,k,jk,non⟩,mj⟩
  have big : ¬ Finite_d pairs w U := by
    intro small
    obtain_dep ⟨m,hm,cap⟩ := ZF.finite_nat_bound_l pairs zf hw small inf.1
    obtain_dep ⟨j,hj,mj⟩ := inf.2 m hm
    exact KP.mem_irrefl_d kp j (((hw.isOrdinal kp).mem (inf.1 j hj)).transitive m mj j (cap j hj))
  obtain_dep ⟨D,bij,inc⟩ := Combinatorics.sp_increasing_enum_l pairs zf hw inf.1 big
  refine ⟨U,D,inf,fun j hj => ?_,bij,inc⟩
  obtain_dep ⟨_,k,jk,non⟩ := (law j).mp hj
  exact ⟨k,jk,Classical.byContradiction fun no => non (fun a ha => no ⟨a,ha⟩)⟩

variable (M : Structure.{u}) in
set_predicate Spread_d / spread_m (D f s) in M :=
  ⟪∀ i j x, entry_sat_l(i,j,D) → (entry_sat_l(i,x,f) ↔ entry_sat_l(j,x,s))⟫

variable (M : Structure.{u}) in
set_predicate Pull_d / pull_m (D g f) in M := ⟪spread_sat_l(D,f,g)⟫

theoremₛ spread (seq : Enumeration pairs w h U D) (fn : M.IsSetFunctionFromTo pairs f w w) :
    ∃ s, M.IsSetFunctionFromTo pairs s U w ∧ Spread_d M D f s := by
  have bij := seq.2.2.1
  obtainₛ J,jb,inv := ⟪invₛ(D)⟫ via bij
  obtain_dep ⟨s,fs,law⟩ := ZF.exists_compositionFunction zf pairs jb.1.1 fn
  refine ⟨s,fs,?_⟩
  intro i j x ij
  have ji := (inv j i).mpr ij
  constructor
  · exact fun ix => (law j x).mpr ⟨bij.1.1.output_mem_of_pairMember ij,i,ji,ix⟩
  intro jx
  obtain_dep ⟨_,l,jl,lx⟩ := (law j x).mp jx
  exact jb.1.1.1.2 j l i jl ji ▸ lx

theoremₛ pull (seq : Enumeration pairs w h U D) (fn : M.IsSetFunctionFromTo pairs g w w) :
    ∃ f, M.IsSetFunctionFromTo pairs f w w ∧ Pull_d M D g f := by
  have fd := seq.2.2.1.1.1.mono_target_l pairs seq.1.1
  obtain_dep ⟨f,ff,law⟩ := ZF.exists_compositionFunction zf pairs fd fn
  refine ⟨f,ff,?_⟩
  intro i j x ij
  constructor
  · intro ix
    obtain_dep ⟨_,l,il,lx⟩ := (law i x).mp ix
    exact fd.1.2 i l j il ij ▸ lx
  exact fun jx => (law i x).mpr ⟨fd.input_mem_of_pairMember ij,j,ij,jx⟩

theoremₛ spread_agreement (hw : M.IsOmega w) (seq : Enumeration pairs w h U D) {r}
    (out : Spread_d M D f s) (back : Pull_d M D g r)
    (hits : Stem.Matches_d M w f r) : Stem.Matches_d M w s g := by
  intro m hm
  obtain_dep ⟨j,hu,mj⟩ := seq.1.2 m hm
  obtain_dep ⟨i,hi,ij⟩ := seq.2.2.1.2 j hu
  obtain_dep ⟨l,hl,il,x,hx,lx,lr⟩ := hits i hi
  obtain_dep ⟨v,hv,lv⟩ := seq.2.2.1.1.1.2.2 l hl
  have vw := seq.1.1 v hv
  exact ⟨v,vw,((hw.isOrdinal kp).mem vw).transitive j (seq.2.2.2 i l j v il ij lv) m mj,
    x,hx,(out l v x lv).mp lx,(back l v x lv).mp lr⟩

end WidthCoding

end InfinitaryCombinatorics.CountableSupport
