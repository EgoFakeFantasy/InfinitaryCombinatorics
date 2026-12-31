import CategoryFusion
import EventuallyDifferentValues

/-! Baire category and two basic sources of meager sets. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace BaireCategory
variable {w θ U Q O I N z d l h g c κ A C L B S D V T X Y R E J F K H G i j k m n a b s x y p q r u v f e t P W γ δ α : M.Domain}

/-- Baire category theorem. -/
theoremₛ comeager (hw : M.IsOmega w) (space : Fseq_space_d pairs w w S)
    (dense : DenseRows_d M w S R) :
    ∃ g, M.IsSetFunctionFromTo pairs g w w ∧ Meets_d M w S R g := by
  obtain_dep ⟨o,empty,ho⟩ := hw.1.1
  obtain_dep ⟨s,fs⟩ := ZF.exists_inclusionInjection zf pairs
    (show M.MemberSubset o w from fun i hi => (empty i hi).elim)
  obtain_dep ⟨g,fg,meet,_⟩ := fusion Z hw space (fun _ h => h)
    ((space s).mpr ⟨o,ho,fs.1⟩) (R := R) (by
      intro i hi t ht
      obtain_dep ⟨n,hn,ft⟩ := (space t).mp ht
      obtain_dep ⟨u,hu,tu,j,hj,ij,jo⟩ := append_at Z hw space ft hn hi ho
      obtain_dep ⟨l,hl,fu⟩ := (space u).mp hu
      obtain_dep ⟨a,ia⟩ := (fu.2.1 i).mp
        (((hw.isOrdinal kp).mem hl).transitive j (fu.input_mem_of_pairMember jo) i ij)
      obtain_dep ⟨r,hr,ur,ir⟩ := dense i hi u hu
      exact ⟨r,hr,fun v hv => ur v (tu v hv),⟨a,entry_le ur ia⟩,r,hr,ir,fun _ h => h⟩)
  exact ⟨g,fg,meet⟩

theoremₛ proper (hw : M.IsOmega w) (space : Fseq_space_d pairs w w S)
    (fns : M.IsFunctionSpace pairs N w w) : ¬ Meager_d M w S N := by
  rintro ⟨R,dense,miss⟩
  obtain_dep ⟨g,fg,meet⟩ := comeager Z hw space dense
  exact miss g ((fns g).mpr fg) meet

/-- The complement of the set of reals agreeing infinitely often with
a fixed function is meager. -/
theoremₛ avoided (hw : M.IsOmega w) (space : Fseq_space_d pairs w w S)
    (avoid : EventuallyDifferent.Avoids_d pairs w X) : Meager_d M w S X := by
  obtain_dep ⟨g,fg,far⟩ := avoid
  obtainₛ W,prod := ⟪w × S⟫ using pairs
  obtainₛ R,mem := ⟪v ∈ W | ∃ i t, kpair_sat_l(v,i,t) ∧
    ∃ j ∈ w, i ∈ j ∧ ∃ a, entry_sat_l(j,a,g) ∧ entry_sat_l(j,a,t)⟫
  refine ⟨R,?_,?_⟩
  · intro i hi s hs
    obtain_dep ⟨n,hn,fs⟩ := (space s).mp hs
    obtain_dep ⟨j,hj,nj,ij⟩ := above_two Z hw hn hi
    obtain_dep ⟨a,ha,ja⟩ := fg.2.2 j hj
    obtain_dep ⟨m,sm,hm⟩ := hw.1.2 j hj
    have sub := ((hw.isOrdinal kp).mem hj).transitive.memberSubset nj
    obtain_dep ⟨t,ft,st,law⟩ := pad Z fs (m := m) (fun k hk => (sm k).mpr (.inl (sub k hk))) ha
    have jt := law j sm.predecessor_mem (fun h => KP.mem_irrefl_d kp j (sub j h))
    have ht := (space t).mpr ⟨m,hm,ft⟩
    obtain_dep ⟨v,vt⟩ := (pairs).total i t
    exact ⟨t,ht,st,v,vt,(mem v).mpr ⟨(prod v).mpr ⟨i,hi,t,ht,vt⟩,i,t,vt,j,hj,ij,a,ja,jt⟩⟩
  intro f hf all
  obtain_dep ⟨i,hi,after⟩ := far f hf
  obtain_dep ⟨t,_,⟨v,vt,hv⟩,tf⟩ := all i hi
  obtain_dep ⟨_,k,s,vs,j,hj,ij,a,ja,jt⟩ := (mem v).mp hv
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M vt vs
  exact after j hj ij a a (entry_le tf jt) ja rfl

theoremₛ one_meager (hw : M.IsOmega w) (space : Fseq_space_d pairs w w S)
    (ff : M.IsSetFunctionFromTo pairs f w w)
    (one : ∀ x, M.mem x X ↔ x = f) : Meager_d M w S X := by
  obtainₛ W,prod := ⟪w × S⟫ using pairs
  obtainₛ R,mem := ⟪v ∈ W | ∃ i t, kpair_sat_l(v,i,t) ∧ ¬ (t ⊆ f)⟫
  refine ⟨R,?_,?_⟩
  · intro i hi s hs
    obtain_dep ⟨n,hn,fs⟩ := (space s).mp hs
    obtain_dep ⟨m,sm,hm⟩ := hw.1.2 n hn
    obtain_dep ⟨a,ha,na⟩ := ff.2.2 n hn
    obtain_dep ⟨b,sb,hb⟩ := hw.1.2 a ha
    obtain_dep ⟨t,ft,st,law⟩ := pad Z fs (m := m) (fun k hk => (sm k).mpr (.inl hk)) hb
    have nt := law n sm.predecessor_mem (KP.mem_irrefl_d kp n)
    have ht := (space t).mpr ⟨m,hm,ft⟩
    obtain_dep ⟨v,vt⟩ := (pairs).total i t
    refine ⟨t,ht,st,v,vt,(mem v).mpr ⟨(prod v).mpr ⟨i,hi,t,ht,vt⟩,i,t,vt,fun tf => ?_⟩⟩
    have eq := ff.1.2 n b a (entry_le tf nt) na
    exact KP.mem_irrefl_d kp a (eq ▸ sb.predecessor_mem)
  intro x hx all
  have eq := (one x).mp hx
  subst x
  obtain_dep ⟨o,_,ho⟩ := hw.1.1
  obtain_dep ⟨t,_,⟨v,vt,hv⟩,tf⟩ := all o ho
  obtain_dep ⟨_,k,s,vs,no⟩ := (mem v).mp hv
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M vt vs
  exact no tf

end BaireCategory

end InfinitaryCombinatorics.CountableSupport
