import Formalizations.MeetingMADNegativeInner.NativeEarlyMenu
import Formalizations.MeetingMADNegativeInner.NativePacketGroundBranch
import Formalizations.MeetingMADNegativeInner.NativeFrontCode

/-! Every actual branch crosses a finite address cut. The first
crossing after its trunk has an actual immediate predecessor. -/
namespace Formalizations.MeetingMADNegativeInner
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.SetTheory.Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M Z.1 (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP zf

variable {w D S T g e t i l : M.Domain}

theoremₛ branch_address_function (hw : M.IsOmega w)
    (space : Fseq_space_d pairs w D S)
    (tree : Tree_d (M := M) S T)
    (branch : PacketBranch_d pairs w D T g)
    (addr : M.IsSetInjectionFromTo pairs e S w) :
    ∃ f, M.IsSetInjectionFromTo pairs f w w ∧
      ∀ n j, Entry_d M n j f →
        ∃ x, M.mem x T ∧ M.IsRestrictionOf pairs x g n ∧ Entry_d M x j e := by
  obtainₛ f,ff,law := ⟪n ∈ w ↦ j ∈ w | ∃ x ∈ T, Formula.satisfies_isRestriction_iff(x,g,n) ∧ entry_sat_l(x,j,e)⟫ using pairs
  case total =>
    intro n hn
    obtain_dep ⟨x,xt,xr⟩ := branch.2 n hn
    obtain_dep ⟨j,hj,xj⟩ := addr.1.2.2 x (tree.1 x xt)
    exact ⟨j,x,xt,xr,xj⟩
  case unique =>
    rintro n hn j k ⟨x,xt,xr,xj⟩ ⟨y,yt,yr,yk⟩
    have eq : x=y := Z.1.eq_of_same_members _ _ (fun p => ⟨
      native_restriction_mono Z branch.1 ((hw.isOrdinal kp).transitive.memberSubset hn) xr yr (fun _ h => h) p,
      native_restriction_mono Z branch.1 ((hw.isOrdinal kp).transitive.memberSubset hn) yr xr (fun _ h => h) p⟩)
    subst y
    exact addr.1.1.2 x j k xj yk
  case bound =>
    rintro n j hn ⟨x,xt,xr,xj⟩
    exact addr.1.output_mem_of_pairMember xj
  refine ⟨f,⟨ff,?_⟩,fun n j nj => ((law n j).mp nj).2⟩
  intro n m j nj mj
  obtain_dep ⟨x,xt,xr,xj⟩ := ((law n j).mp nj).2
  obtain_dep ⟨y,yt,yr,yj⟩ := ((law m j).mp mj).2
  have eq := addr.2 x y j xj yj
  subst y
  have fx := xr.isSetFunctionFromTo branch.1 ((hw.isOrdinal kp).transitive.memberSubset (ff.input_mem_of_pairMember nj))
  have fy := yr.isSetFunctionFromTo branch.1 ((hw.isOrdinal kp).transitive.memberSubset (ff.input_mem_of_pairMember mj))
  exact fx.2.1.eq Z.1 fy.2.1

/-- An actual injection of the internal omega into itself cannot
have the tail of its range below a fixed finite ordinal. -/
theoremₛ injection_tail_crosses (hw : M.IsOmega w)
    {f} (fn : M.IsSetInjectionFromTo pairs f w w)
    (hi : M.mem i w) (hl : M.mem l w) :
    ∃ n j, M.mem n w ∧ ¬ M.mem n l ∧ Entry_d M n j f ∧ ¬ M.mem j i := by
  apply Classical.byContradiction
  intro no
  obtain_dep ⟨b,hb,bound⟩ := ZF.omega_prefix_bound_l zf hw fn.1 hl
  obtain_dep ⟨m,hm,im,bm⟩ : ∃ m, M.mem m w ∧ M.MemberSubset i m ∧ M.MemberSubset b m := by
    rcases (hw.isOrdinal kp).compare_eq_l Z.1 hi hb with eq | lt | gt
    · exact ⟨i,hi,fun _ h => h,fun x hx => eq.symm ▸ hx⟩
    · exact ⟨b,hb,((hw.isOrdinal kp).mem hb).transitive.memberSubset lt,fun _ h => h⟩
    · exact ⟨i,hi,fun _ h => h,((hw.isOrdinal kp).mem hi).transitive.memberSubset gt⟩
  have narrow : M.IsSetFunctionFromTo pairs f w m := by
    refine ⟨fn.1.1,fn.1.2.1,?_⟩
    intro n hn
    obtain_dep ⟨j,hj,nj⟩ := fn.1.2.2 n hn
    by_cases nl : M.mem n l
    · exact ⟨j,bm j (bound n j (Or.inl nl) nj),nj⟩
    exact ⟨j,im j (Classical.byContradiction (fun ji => no ⟨n,j,hn,nl,nj,ji⟩)),nj⟩
  have finite : Finite_d pairs w m := ⟨m,hm,ZF.exists_inclusionInjection zf pairs (fun _ h => h)⟩
  exact not_finite_of_omega_injection Z hw ⟨f,narrow,fn.2⟩ finite

theoremₛ branch_address_crossing (hw : M.IsOmega w)
    (space : Fseq_space_d pairs w D S)
    (tree : Tree_d (M := M) S T)
    (branch : PacketBranch_d pairs w D T g)
    (addr : M.IsSetInjectionFromTo pairs e S w)
    (ht : M.mem t T) (tl : M.IsRestrictionOf pairs t g l)
    (hl : M.mem l w) (hi : M.mem i w)
    {j₀} (te : Entry_d M t j₀ e) (ji : M.mem j₀ i) :
    ∃ x y a j n, M.mem x T ∧ M.mem y T ∧ M.MemberSubset t x ∧
      Fseq_end_d pairs w y x a ∧ Entry_d M x j e ∧ M.mem j i ∧
      Entry_d M y n e ∧ ¬ M.mem n i := by
  obtain_dep ⟨f,fn,read⟩ := branch_address_function Z hw space tree branch addr
  obtainₛ B,bLaw := ⟪n ∈ w | n ∉ l ∧ ∃ j, entry_sat_l(n,j,f) ∧ j ∉ i⟫
  obtain_dep ⟨a,j,ha,al,aj,ji'⟩ := injection_tail_crosses Z hw fn hi hl
  obtain_dep ⟨n,hn,min⟩ := KP.mem_minimal_exists_d kp (show ∃ n, M.mem n B from ⟨a,(bLaw a).mpr ⟨ha,al,j,aj,ji'⟩⟩)
  obtain_dep ⟨nw,nl,j',nj,j'i⟩ := (bLaw n).mp hn
  obtain_dep ⟨y,yt,yr,yj⟩ := read n j' nj
  have ne : n ≠ l := by
    intro eq
    subst n
    have e : y=t := native_same_domain_subset Z
      (yr.isSetFunctionFromTo branch.1 ((hw.isOrdinal kp).transitive.memberSubset hl))
      (tl.isSetFunctionFromTo branch.1 ((hw.isOrdinal kp).transitive.memberSubset hl))
      (native_restriction_mono Z branch.1 ((hw.isOrdinal kp).transitive.memberSubset hl) yr tl (fun _ h => h))
    subst y
    exact j'i (addr.1.1.2 t j₀ j' te yj ▸ ji)
  have ln : M.mem l n := by
    rcases (hw.isOrdinal kp).compare_eq_l Z.1 hl nw with eq | lt | gt
    · exact (ne eq.symm).elim
    · exact lt
    · exact (nl gt).elim
  obtain_dep ⟨m,hm,sm⟩ := hw.exists_predecessor_of_mem_of_nonempty zf nw ⟨l,ln⟩
  have lm : M.MemberSubset l m := ((sm l).mp ln).elim
    (((hw.isOrdinal kp).mem hm).transitive.memberSubset) (fun eq => by
      have e := Z.1.eq_of_same_members l m eq
      exact fun p hp => e ▸ hp)
  obtain_dep ⟨j,hj,mj⟩ := fn.1.2.2 m hm
  obtain_dep ⟨x,xt,xr,xj⟩ := read m j mj
  have tx := native_restriction_mono Z branch.1 ((hw.isOrdinal kp).transitive.memberSubset hl) tl xr lm
  have ji : M.mem j i := by
    apply Classical.byContradiction
    intro no
    have ml : ¬M.mem m l := fun h => KP.mem_irrefl_d kp m (lm m h)
    exact min m ((bLaw m).mpr ⟨hm,ml,j,mj,no⟩) sm.predecessor_mem
  have fx := xr.isSetFunctionFromTo branch.1 ((hw.isOrdinal kp).transitive.memberSubset hm)
  have fy := yr.isSetFunctionFromTo branch.1 ((hw.isOrdinal kp).transitive.memberSubset nw)
  obtain_dep ⟨a,ad,ma⟩ := fy.2.2 m sm.predecessor_mem
  have rest : M.IsRestrictionOf pairs x y m := by
    refine ⟨fx.1.1,?_⟩
    intro b v
    constructor
    · intro bv
      obtain ⟨bm,bg⟩ := (xr.2 b v).mp bv
      exact ⟨bm,(yr.2 b v).mpr ⟨(sm b).mpr (Or.inl bm),bg⟩⟩
    · rintro ⟨bm,by'⟩
      exact (xr.2 b v).mpr ⟨bm,((yr.2 b v).mp by').2⟩
  have ext : Fseq_end_d pairs w y x a := ⟨n,m,
    ⟨⟨nw,⟨(hw.isOrdinal kp).mem nw,fy.1,fy.2.1⟩⟩,hm,sm,
      ⟨hm,(hw.isOrdinal kp).mem hm,fx.1,fx.2.1⟩,rest,ma⟩⟩
  exact ⟨x,y,a,j,j',xt,yt,tx,ext,xj,ji,yj,j'i⟩

#print axioms branch_address_function
#print axioms branch_address_crossing
end Formalizations.MeetingMADNegativeInner
