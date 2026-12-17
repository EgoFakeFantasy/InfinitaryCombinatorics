import BoundSelection

/-! Finite support limits of countable cofinality preserve directed unbounded families. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace WeakBounding
open YesMetaZFC.SetTheory.Combinatorics
variable {w X N b B R D V F K H G L p f g k n δ γ α : M.Domain}

variable {U : M.Domain → Prop}

/-- No first eventual bound at an internal limit of cofinality ω.
The finite domains put each witness condition into one of countably
many rows. Properness of the terminal order is used only for covering.
No uniform name or outside enumeration of the prefix models is needed. -/
theoremₛ limit (hw : M.IsOmega w) (sys : Row_system_d pairs δ F K b)
    (support : Row_system_supp_d pairs false w F) (pr : Proper_d pairs w D V D)
    (cf : M.IsCofinality pairs w γ)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U)
    (family : ∀ g, M.mem g X → M.IsSetFunctionFromTo pairs g w w)
    (directed : Directed pairs w X)
    (prev : ∀ α, M.mem α γ → ∀ B R, Entry_d M α B F → Entry_d M α R K →
      UnboundedAt Z w X b B R (fun p => M.mem p B ∧ U p)) :
    UnboundedAt Z w X b D V U := by
  have st := sys.stages γ D V hd hv
  obtain_dep ⟨p,hp⟩ := gen.inhabited
  have gb := gen.upward p b hp st.base (st.top p (gen.proper p hp).1)
  obtain_dep ⟨κ,hκ⟩ := ZF.exists_hartogsNumber zf pairs w
  obtain_dep ⟨ez,e,chk,all,inj,nat,_,countOld,cover,_⟩ :=
    proper_extension_l st.order Z gen hw pr gb hκ
  have mem {u v} : e u ∈ e v ↔ M.mem u v := image_member_l e inj all
  refine ⟨ez,e,chk,?_,fun t ft => ?_⟩
  · intro y hy
    obtain ⟨g,hg,rfl⟩ := (all X y).mp hy
    exact image_function_l e inj all (family g hg)
  apply Classical.byContradiction
  intro none
  -- One ground table and one countable cofinal range.
  obtain_dep ⟨H,table⟩ := witnesses Z hw st gen ez e chk all inj ft (X := X)
    (fun g hg => Classical.byContradiction fun no => none ⟨e g,mem.mpr hg,no⟩)
  obtain_dep ⟨L,size,sub,sup⟩ := cofinal_range Z cf
  obtain_dep ⟨_,seq⟩ := cf.hasCofinalSequence
  obtain_dep ⟨τ,name⟩ := gname_exists_l zf st.base
  obtain_dep ⟨T,gv⟩ := name_value_l (R := V) (z := D) (U := U) name.1
  have filter := gname_value_l zf st.order gen name gv e chk
  -- All the chosen escapes are bounded by a single old member g.
  obtain_dep ⟨Y,inside,small,choices⟩ := select Z hw sys seq.isLimitOrdinal.1 hd hv gen
    ez e all inj filter nat sub ((countOld L).mpr size) family prev table
  obtain_dep ⟨A,ax,count,inc⟩ := cover X Y inside small
  obtain_dep ⟨g,hg,bound⟩ := directed A ax count
  -- The certificate for g determines a row and a cutoff where the
  -- selected escape cannot be below g.
  obtain_dep ⟨k,hk,q,gq,mark⟩ := table.hit g hg
  obtain_dep ⟨α,hα,B,hb,qb⟩ := in_row Z sys support cf sub sup hd hv (gen.proper q gq).1
  obtain_dep ⟨x,hx,esc⟩ := choices _ (mem.mpr hα) _ (mem.mpr hk) _
    ((image_entry_iff_l e inj all (KP.exists_pair kp) ez.1 _ _ _).mp hb)
  obtain ⟨a,ha,rfl⟩ := (all A x).mp (inc _ hx)
  exact esc _ (mem.mpr hg) ((certified_iff Z ez e inj all filter).mpr ⟨q,gq,qb,mark⟩)
    ((leStar_iff Z ez e inj all (family a (ax a ha)) (family g hg)).mpr (bound a ha))

end WeakBounding


end InfinitaryCombinatorics.CountableSupport
