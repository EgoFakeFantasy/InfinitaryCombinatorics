import Formalizations.UniversalNull.PrefixCountable
import YesMetaZFC.SetTheory.Ord.Arithmetic.Algebra

/-! Refining a source and its image by the same word leaves the
spatial map unchanged. All concatenations are internal. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}

variable {A B C E F G H I J K L S U W Y v u z : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs

open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
variable {N O e o : M.Domain}

theoremₛ nest (hw : M.IsOmega w) (hn : M.mem n w) (hm : M.mem m w)
    (sum : plus j n m) (ax : Attach_d pairs w n x a x)
    (tu : Attach_d pairs w m a t u) (uv : Attach_d pairs w n x u v) :
    Attach_d pairs w j x t v := by
  have wo := hw.isOrdinal kp
  refine ⟨(agreement Z hw hn hm sum ax uv).mp tu.1,?_⟩
  intro i hi l li
  obtain_dep ⟨s,si,_⟩ := ZF.ordinalAddition_existsUnique zf pairs m (wo.mem hi)
  have hs := ZF.ordinalAddition_mem_omega zf pairs hw hm hi si
  obtain_dep ⟨r,rs,_⟩ := ZF.ordinalAddition_existsUnique zf pairs n (wo.mem hs)
  have eq := ZF.ordinalAddition_assoc zf pairs (wo.mem hn) (wo.mem hm) (wo.mem hi) sum si rs li
  subst r
  exact (uv.2 s hs l rs).trans (tu.2 i hi s si)

theoremₛ refine_rule (hw : M.IsOmega w) (power : pow P w)
    (hn : M.mem n w) (hm : M.mem m w) (hi : M.mem i w)
    (left : plus j n i) (right : plus l m i)
    (xy : Replaces_d pairs w P n x m y x y) :
    Replaces_d pairs w P j x l y x y ∧
    ∀ u, M.mem u P → ∀ v, M.mem v P →
      Replaces_d pairs w P j x l y u v → Replaces_d pairs w P n x m y u v := by
  obtain_dep ⟨a,ha,ax,ay⟩ := xy
  obtain_dep ⟨s,hs,sa⟩ := strip Z hw power
    (show CantorMass.Agree_d M i a a from fun _ _ => Iff.rfl)
  refine ⟨⟨s,hs,nest Z hw hn hi left ax sa ax,nest Z hw hm hi right ay sa ay⟩,?_⟩
  rintro u hu v hv ⟨t,_,tu,tv⟩
  obtain_dep ⟨r,hr,tr⟩ := attach Z hw power hi a t
  have step {n j x u : M.Domain} (hn : M.mem n w) (sum : plus j n i)
      (ax : Attach_d pairs w n x a x) (hu : M.mem u P) (tu : Attach_d pairs w j x t u) :
      Attach_d pairs w n x r u := by
    obtain_dep ⟨v,hv,rv⟩ := attach Z hw power hn x r
    have eq := unique Z hw power (ZF.ordinalAddition_mem_omega zf pairs hw hn hi sum)
      hv hu (nest Z hw hn hi sum ax tr rv) tu
    exact eq ▸ rv
  exact ⟨r,hr,step hn left ax hu tu,step hm right ay hv tv⟩

theoremₛ common_depth (hw : M.IsOmega w) (hL : M.mem L w) :
    ∃ B, M.mem B w ∧ M.mem L B ∧
      ∀ i, M.mem i L → ∀ j, M.mem j L → ∃ n, M.mem n B ∧
        ∃ m, M.mem m w ∧ plus n i m ∧ plus L j m := by
  have wo := hw.isOrdinal kp
  obtain_dep ⟨s,sL,hs⟩ := hw.1.2 L hL
  obtain_dep ⟨B,hB,sB,_,bound⟩ := depth Z hw hs hL
  refine ⟨B,hB,sB L sL.predecessor_mem,?_⟩
  intro i hi j hj
  have iw := wo.transitive L hL i hi
  have jw := wo.transitive L hL j hj
  obtain_dep ⟨m,hm,jm⟩ := offset Z hw jw hL (fun lj => KP.mem_irrefl_d kp L
    ((wo.mem hL).transitive j hj L lj))
  have ms : M.mem m s := by
    rcases ZF.ordinalAddition_right_eq_or_mem zf pairs (wo.mem jw) (wo.mem hm) jm with eq | lt
    · exact eq.symm ▸ sL.predecessor_mem
    exact (sL m).mpr (.inl lt)
  obtain_dep ⟨n,im,_⟩ := ZF.ordinalAddition_existsUnique zf pairs i (wo.mem hm)
  obtain_dep ⟨r,is',_⟩ := ZF.ordinalAddition_existsUnique zf pairs i (wo.mem hs)
  exact ⟨n,bound i hi r is' n ((ZF.ordinalAddition_mem_iff zf pairs (wo.mem hs) is').mpr
    (.inr ⟨m,ms,im⟩)),m,hm,im,jm⟩

theoremₛ align (hw : M.IsOmega w) (power : pow P w) (prod : M.IsCartesianProduct pairs X w P)
    (hL : M.mem L w) (NL : M.MemberSubset N L) (lb : M.mem L B)
    (bound : ∀ i, M.mem i L → ∀ j, M.mem j L → ∃ n, M.mem n B ∧
      ∃ m, M.mem m w ∧ plus n i m ∧ plus L j m)
    (pieces : Pieces_d pairs w P X N f) (hk : M.mem k w) (xy : Point_d M f k x l y) :
    ∃ n, M.mem n B ∧ Replaces_d pairs w P n x L y x y ∧
      ∀ u, M.mem u P → ∀ v, M.mem v P → Replaces_d pairs w P n x L y u v →
        Point_d M f k u l v := by
  obtain ⟨off,rule⟩ := pieces.2 k x l y xy
  by_cases kn : M.mem k N
  · obtain_dep ⟨i,hi,j,hj,rep,all⟩ := rule kn
    obtain_dep ⟨n,hn,m,hm,im,jm⟩ := bound i (NL i hi) j (NL j hj)
    have sub := (hw.isOrdinal kp).transitive.memberSubset hL
    obtain ⟨refined,restrict⟩ := refine_rule Z hw power (sub i (NL i hi)) (sub j (NL j hj)) hm im jm rep
    exact ⟨n,hn,refined,fun u hu v hv r => all u hu v hv (restrict u hu v hv r)⟩
  obtain ⟨rfl,rfl⟩ := off (.inl kn)
  obtain_dep ⟨a,ha,ax⟩ := strip Z hw power (show CantorMass.Agree_d M L x x from fun _ _ => Iff.rfl)
  refine ⟨L,lb,⟨a,ha,ax,ax⟩,?_⟩
  rintro u hu v hv ⟨t,_,tu,tv⟩
  obtain_dep ⟨j,_,r,_,ur⟩ := point_at Z prod pieces hk hu
  obtain ⟨rfl,rfl⟩ := (pieces.2 k u j r ur).1 (.inl kn)
  exact unique Z hw power hL hu hv tu tv ▸ ur

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
