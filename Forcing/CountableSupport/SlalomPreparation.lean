import SlalomHullBound
import UniformSplit
import InitialMaster

/-! Place the two slalom spaces and both selectors in one hull before constructing the final predictor. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Narrow

variable {ω W D V b p q r s f g h i j x y n k H Y : M.Domain}
open Bounding (Table Mark_d)
variable {u v Y₀ h₀ h₁ u₀ v₀ W₀ A₀ : M.Domain}

open RowQuotient
variable {α β γ B R C S δ F K N X E L A τ a m y₀ : M.Domain} {U : M.Domain → Prop}
local_alias "later" => extension_l M zf B R B U
local_alias "atRow" => Miller.CheckedAt Z Property ω Y₀ b

open YesMetaZFC.SetTheory.Internal
variable {l t G P χ I J : M.Domain}

variable (M : Structure.{u}) in
set_predicate Guard_d / guard_m (ω C D V H W N h q) in M :=
  ⟪∃ g ∈ W, g ∈ N ∧ g ⊆ h ∧ live_sat_l(ω,C,D,V,H,q,g)⟫

/-- In the current quotient, meet the requested finite length and
leave a predictor for the next cut, still below the fixed h. -/
def Moves (M : Structure.{u}) (ω W F K γ D V H N h : M.Domain) : Prop :=
  ∀ α B R β C S, M.mem α γ → M.mem α N → M.mem β γ → M.mem β N →
    Entry_d M α B F → Entry_d M α R K → Entry_d M β C F → Entry_d M β S K →
    ∀ m, Mstr_d M B R B N m → ∀ U, Generic_d M B R B U → U m →
    ∀ q, M.mem q N → Active M B D V U q → Guard_d M ω B D V H W N h q →
    ∀ k, M.mem k ω → ∃ r, M.mem r N ∧ Active M B D V U r ∧
      Entry_d M r q V ∧ Hit_d M H k r h ∧ Guard_d M ω C D V H W N h r

/-- Place the selectors, product and check graphs in the hull before
choosing the bound. Only then fix h, which need not be in the hull. -/
theoremₛ prepare {n} {φ : BinarySchema (n+4)} {ρ : Env M n}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega ω) (pred : Predictors pairs ω A₀ u₀ W Y₀ H)
    (inner : Room pairs u₀ v₀) (mid : Budget_d pairs ω v₀)
    (bigger : Room pairs v₀ h₀) (wide : Budget_d pairs ω h₀)
    (outer : Room pairs h₀ h₁) (sp : Space_d pairs ω A₀ h₀ W₀)
    (rule : Row_rule_d pairs true ω φ ρ) (pr : Row_pr_rule_d pairs φ ρ)
    (it : Row_iteration_d pairs true ω b φ ρ δ F K)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K)
    (before : Miller.AllBefore Z Property ω Y₀ b F K γ)
    (T : Table M ω D V H) (hg : M.mem g W)
    (small : M.CardinalLessOrEqual pairs E ω) :
    ∃ χ I N h, Hsub_d pairs ω χ I N ∧ M.MemberSubset E N ∧ M.mem ω N ∧ M.mem b N ∧
      (∀ β, M.mem β N → Row_pil_stage_d pairs F K b N β) ∧
      Fits_d pairs ω A₀ h₁ h ∧ M.MemberSubset g h ∧ M.mem g N ∧ Moves M ω W F K γ D V H N h := by
  obtain_dep ⟨X,prod⟩ := ZF.exists_cartesianProduct zf pairs D W
  obtain_dep ⟨u,A,ga,wu⟩ := check_exists_l M Z.1 (check_ind_l M zf) (check_ops_l M zf) b W₀
  obtain_dep ⟨v,L,gl,xv⟩ := check_exists_l M Z.1 (check_ind_l M zf) (check_ops_l M zf) b X
  obtain_dep ⟨E₁,s₁,seed₁⟩ := add_four Z hw small ω F K D
  obtain_dep ⟨E₂,s₂,h₂⟩ := add_four Z hw s₁ V H W X
  obtain_dep ⟨E₃,s₃,h₃⟩ := add_four Z hw s₂ A L g W₀
  obtain_dep ⟨κ,P,reg,lt,layer,cover⟩ := ZFC.h_cover_l pairs Z hw E₃
  have tr := ZF.h_transitive_l pairs zf layer
  have pc : PairClosed M P := fun _ _ _ hx hy xy => ZFC.h_kpair_l Z hw reg lt layer xy hx hy
  obtain ⟨e₂,_,_,_,outerP⟩ := h₃ P (tr E₃ cover)
  obtain ⟨e₁,vp,hp,wp,_⟩ := h₂ P e₂
  obtain ⟨_,op,fp,kp',dp⟩ := seed₁ P e₁
  obtain_dep ⟨d,envSel⟩ := name_selector Z envSchema b P
  obtain_dep ⟨c,pairSel⟩ := name_selector Z pairSchema b P
  obtain_dep ⟨E₄,ins⟩ := KP.exists_insert kp E₃ d
  obtain_dep ⟨E₅,ins'⟩ := KP.exists_insert kp E₄ c
  have size := ZF.countable_insert_l pairs zf hw (ZF.countable_insert_l pairs zf hw s₃ ins) ins'
  obtain_dep ⟨_,χ,I,N,_,_,_,family,hull,inc,wn,fn,kn,_,bn,aux,_,lift,_⟩ :=
    row_iteration_pr_prepare_l Z hw rule pr it size
  have pil := row_pr_induction_l Z rule it family hull lift fn kn aux wn
  have sub x h := inc x ((ins' x).mpr (.inl h))
  obtain ⟨n₂,an,ln,gn,outerN⟩ := h₃ N (fun x h => sub x ((ins x).mpr (.inl h)))
  obtain ⟨n₁,vn,hn,fam,xn⟩ := h₂ N n₂
  obtain ⟨en,_,_,_,dn⟩ := seed₁ N n₁
  have hg' := (sp g).mpr (enlarge Z pred.pos mid bigger
    (enlarge Z pred.pos pred.width inner ((pred.space g).mp hg)))
  obtain_dep ⟨h,hh,gh,major⟩ := hull_bound Z hw pred.pos wide outer sp hull.2.2.2.2.1 hg'
  refine ⟨χ,I,N,h,hull,en,wn,bn,pil,hh,gh,gn,?_⟩
  intro α B R β C S ag ai bg bj hb hr hc hs m master U gen gm q qn active guard k hk
  obtain_dep ⟨w,hw',nw,wh,live⟩ := guard
  have sys := it.1
  have ord := sys.conditions.1.mem ((sys.conditions.2.2 γ).mpr ⟨D,hd⟩)
  have row := sys.stages α B R hb hr
  have next := sys.stages β C S hc hs
  have link := sys.links α γ B R D V hb hr hd hv (ord.transitive.memberSubset ag)
  have last := sys.links β γ C S D V hc hs hd hv (ord.transitive.memberSubset bg)
  have choices l hl := active_option Z enum onto hw pred row next
    (sys.stages γ D V hd hv).order link last (before β bg C S hc hs) T gen active hw' live (l := l) hl
  obtain_dep ⟨a,ha,na,continueAt⟩ :=
    hull_envelope Z hull pc tr envSel (sub d ((ins d).mpr (.inr rfl))) pairSel
      (inc c ((ins' c).mpr (.inr rfl))) row gen master gm
      ⟨(trans_entry_l tr fp hb).2,hull_lookup Z hull sys.conditions.2.1 fn ai hb⟩
      ⟨(trans_entry_l tr kp' hr).2,hull_lookup Z hull sys.relations.2.1 kn ai hr⟩
      ⟨op,wn⟩ ⟨(trans_entry_l tr fp hc).2,hull_lookup Z hull sys.conditions.2.1 fn bj hc⟩
      ⟨dp,dn⟩ ⟨vp,vn⟩ ⟨hp,hn⟩ ⟨wp,fam⟩ ⟨tr D dp q active.1,qn⟩ ⟨tr W wp w hw',nw⟩
      ⟨outerP,outerN⟩ ⟨outerN,A,u,an,ga,wu⟩ prod ⟨xn,L,v,ln,gl,xv⟩
      (before α ag B R hb hr U gen) pred inner mid bigger sp choices
  obtain_dep ⟨i,hi,eventually⟩ := major a ha na
  obtain_dep ⟨j,hj,ij,kj⟩ := above_two Z hw hi hk
  obtain_dep ⟨l,hl,jl,r,f,nr,nf,act,⟨_,hf,rq,hit,agree,ready⟩,tail⟩ := continueAt j hj
  have laterAt := ((hw.isOrdinal kp).mem hl).transitive j jl
  have fh := combine Z hw ((pred.space f).mp hf).1 wh agree tail hl (laterAt i ij) eventually
  have good := hit_sub wh hit
  have kl := laterAt k kj
  exact ⟨r,nr,act,rq,fun j hj => good j ((hw.isOrdinal kp).mem hl |>.transitive k kl j hj),
    f,hf,nf,fh,ready⟩

end Narrow

end InfinitaryCombinatorics.CountableSupport
