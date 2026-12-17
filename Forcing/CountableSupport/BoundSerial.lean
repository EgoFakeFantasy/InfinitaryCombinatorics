import BoundState
import RequestDensity

/-! Fusion at an internal limit of countable cofinality. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Bounding

variable {ω W D V b p q r s f g h i j x y n k H Y : M.Domain}

open RowQuotient
variable {α β γ B R C S δ F K N X E L A τ a m y₀ : M.Domain} {U : M.Domain → Prop}
local_alias "later" => extension_l M zf B R B U
local_alias "atRow" => Miller.CheckedAt Z Property ω W b

open YesMetaZFC.SetTheory.Internal
variable {l t G P χ I J : M.Domain}

variable {Q B₀ R₀ : M.Domain}

/-- Real seriality for the strengthened state. The induction and
the fusion itself are performed by the proper iteration machinery. -/
theoremₛ serial (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (sys : Row_system_d pairs δ F K b) (hd : Entry_d M γ D F) (hv : Entry_d M γ V K)
    (hull : Hsub_d pairs ω χ I N)
    (pil : ∀ β, M.mem β N → Row_pil_stage_d pairs F K b N β)
    (cof : M.IsCofinalOrdinalSequence pairs Q ω γ) (qn : M.mem Q N) (wn : M.mem ω N)
    (ba : Entry_d M b a Q) (hb₀ : Entry_d M a B₀ F) (hr₀ : Entry_d M a R₀ K)
    (hp : M.mem p D) (moves : Moves M ω W F K γ D V H N h)
    (state : Row_pr_state_d pairs a B₀ R₀ b D N y₀)
    (extra : State_d M ω B₀ R₀ b D V H W N h p y₀)
    (seq : M.IsSetFunctionFromTo pairs E ω L)
    (tasks : ∀ k Y, Entry_d M k Y E → ∀ r, M.mem r Y ↔ M.mem r D ∧ Initial_d M V H p h k r) :
    Serial Z ω b F K γ D V E := by
  have weak : M.IsCofinalNondecreasingOrdinalSequence pairs Q ω γ :=
    ⟨cof.1, ⟨cof.isIncreasing.1,fun i hi j hj ij u v iu jv =>
      .inr (cof.isIncreasing.2 i hi j hj ij u v iu jv)⟩,cof.2.2⟩
  have fn := weak.isSetFunctionFromTo
  have idx i α (edge : Entry_d M i α Q) : M.mem α N :=
    hull_lookup Z hull fn.1 qn (hull_nat Z hull wn i (fn.input_mem_of_pairMember edge)) edge
  refine ⟨Q,N,weak,5,parameters ω W H h p,invariant,Thread_d pairs F K b D V N Q ω W H h p,
    invariant_law Z F K b D V N Q E ω W H h p,?_,⟨y₀,a,B₀,R₀,ba,hb₀,hr₀,state,extra⟩,?_⟩
  · rintro i y ⟨α,B,R,ia,hb,hr,st,_⟩
    exact ⟨α,B,R,ia,hb,hr,st⟩
  rintro i j y hi ij ⟨α,B,R,ia,hb,hr,st,guard⟩
  obtain_dep ⟨l,il,hl⟩ := hull.1.1.2 i hi
  have hj : M.mem j ω := il.eq Z.1 ij ▸ hl
  obtain_dep ⟨β,bg,jb⟩ := fn.2.2 j hj
  obtain_dep ⟨C,S,hc,hs⟩ := prefix_rows Z sys hd bg
  obtain_dep ⟨Y,_,iy⟩ := seq.2.2 i hi
  have ag := fn.output_mem_of_pairMember ia
  have ab := (cof.1.1.mem bg).transitive.memberSubset
    (cof.isIncreasing.2 i hi j hj ij.predecessor_mem α β ia jb)
  have ai := idx i α ia
  have bj := idx j β jb
  have first := sys.links α β B R C S hb hr hc hs ab
  have last := sys.links β γ C S D V hc hs hd hv (cof.1.1.transitive.memberSubset bg)
  obtain_dep ⟨z,next,guard',move⟩ := advance Z enum onto hull bj ab
    (sys.stages α B R hb hr) (sys.stages β C S hc hs) (sys.stages γ D V hd hv).order first last hp
    (pil β bj α B R C S ai ab hb hr hc hs) (tasks i Y iy)
    (fun m ms G gen gm q qn active ok =>
      moves α B R β C S ag ai bg bj hb hr hc hs m ms G gen gm q qn active ok i hi) st guard
  exact ⟨z,⟨β,C,S,jb,hc,hs,next,guard'⟩,j,α,B,R,β,C,S,Y,ij,ia,jb,hb,hr,hc,hs,iy,move⟩

/-- The countable-cofinality case. A single condition controls every
coordinate of an arbitrary table by one old function. -/
theoremₛ countable_limit {n} {φ : BinarySchema (n+4)} {ρ : Env M n}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega ω) (space : M.IsFunctionSpace pairs W ω ω)
    (rule : Row_rule_d pairs true ω φ ρ) (pr : Row_pr_rule_d pairs φ ρ)
    (it : Row_iteration_d pairs true ω b φ ρ δ F K)
    (cf : M.IsCofinality pairs ω γ) (hd : Entry_d M γ D F) (hv : Entry_d M γ V K)
    (before : Miller.AllBefore Z Property ω W b F K γ) :
    Bounds M ω W D V := by
  intro H T p hp
  obtain_dep ⟨_,cofSeq⟩ := cf.hasCofinalSequence
  have lim := cofSeq.isLimitOrdinal
  obtain_dep ⟨o,_,ho⟩ := hw.1.1
  obtain_dep ⟨U,cofinal,size⟩ := (ZF.cf_omega_countable_l pairs zf hw).mp cf
  obtain_dep ⟨a,au,_⟩ := (cofinal.2.2 o).mp (hw.subset_limitOrdinal kp lim o ho)
  obtain_dep ⟨Q,_,cof,zero⟩ := ZF.cc_strict_cofinal_from_l pairs zf hw cofinal size au
  have ag := cofinal.2.1 a au
  obtain_dep ⟨B,R,hb,hr⟩ := prefix_rows Z it.1 hd ag
  have row := it.1.stages a B R hb hr
  have term := it.1.stages γ D V hd hv
  have link := it.1.links a γ B R D V hb hr hd hv (lim.1.transitive.memberSubset ag)
  obtain_dep ⟨q,hq,qp,g,hg,live⟩ := live_dense Z enum onto hw row term.order link
    (before a ag B R hb hr) T hp
  obtain_dep ⟨u,ub,rest⟩ := link.restrict q hq
  obtain_dep ⟨Y,small,seed⟩ := add_four Z hw size Q a q u
  obtain_dep ⟨χ,I,N,h,hull,inc,wn,bn,pil,hh,gh,gn,moves⟩ :=
    prepare Z enum onto hw space rule pr it hd hv before T hg small
  obtain ⟨_,qn,an,nh,un⟩ := seed N inc
  obtain_dep ⟨m,mu,master⟩ := master_below Z it.1 hb hr bn (pil a an) ub un
  obtain_dep ⟨K',quot⟩ := row_quot_exists_l zf row.base a D N
  obtain_dep ⟨τ,check,name,_⟩ := zf_check_l M zf row.base q
  obtain_dep ⟨x,code⟩ := (pairs).total m τ
  have mem := row_quot_check_l zf row.order row.base quot hq nh ub rest check mu.1 mu.2.2
  have state : Row_pr_state_d pairs a B R b D N x := ⟨m,τ,K',code,master,name,quot,mem⟩
  have init := start Z row qp (show Guard_d M ω B D V H W N h q from ⟨g,hg,gn,gh,live⟩) code check state
  let η := ((((Definable.nilEnv V).push V).push H).push p).push h
  let ψ : BinarySchema 4 := {
    code := closedₛ initial_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read k r : ψ.denote η k r ↔ Initial_d M V H p h k r :=
    readₛ initial_sat_l M Z.1 ((η.push k).push r) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨E,L,seq,tasks⟩ := request_graph Z ψ η ω D (Initial_d M V H p h) read
  have thread := serial Z enum onto it.1 hd hv hull pil cof qn wn (zero b it.1.empty) hb hr hp
    moves state init seq tasks
  obtain_dep ⟨s,hs,sp,cover⟩ := dense_requests Z hw rule it lim hd hv enum onto hp
    (fun i Y r iy hy => ((tasks i Y iy r).mp hy).2.1) thread
  refine ⟨s,hs,sp,h,hh,?_⟩
  intro i hi r hr rs
  obtain_dep ⟨j,ji,hj⟩ := hw.1.2 i hi
  obtain_dep ⟨X,t,jx,ht,tr,v,vx,hv,tv⟩ := cover j hj r hr rs
  have hit := ((tasks j X jx v).mp vx).2.2
  exact ⟨t,ht,tr,T.hit hv ht tv hit i ji.predecessor_mem⟩

end Bounding
end InfinitaryCombinatorics.CountableSupport
