import BaseRefine
import RequestDensity
import InitialMaster

/-! A common strengthening of the YesMetaZFC proper iteration thread. The guard P depends on the prefix and the condition. Only its separation instances and the formula reading the strengthened thread are needed. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace RowQuotient.Guided

variable {ω W D V b p q r s f g h i j x y n k H Y : M.Domain}

open RowQuotient
variable {α β γ B R C S δ F K N X E L A τ a m y₀ : M.Domain}

open YesMetaZFC.SetTheory.Internal
variable {l t G χ I J : M.Domain}

/-- A condition name belongs to a checked set all of whose members
are below the original condition and satisfy the given predicate P
at the current prefix. P itself can depend on parameters outside N. -/
def State (M : Structure.{u}) (P : M.Domain → M.Domain → Prop) (B R b V p y : M.Domain) : Prop :=
  ∃ s τ X η, KPair_d M y s τ ∧
    (∀ q, M.mem q X → Entry_d M q p V ∧ P B q) ∧
    Check_d M b X η ∧ Mem_force_d M B R B s τ η

variable (P : M.Domain → M.Domain → Prop)

theoremₛ start (row : Row_stage_d M α B R b) (qp : Entry_d M q p V)
    (guard : P B q)
    (code : KPair_d M y m τ) (check : Check_d M b q τ)
    (state : Row_pr_state_d pairs α B R b D N y) :
    State M P B R b V p y := by
  obtain_dep ⟨s,σ,_,key,master,_⟩ := state
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M code key
  obtain_dep ⟨X,unit⟩ := KP.exists_singleton kp q
  obtain_dep ⟨η,ce,_⟩ := zf_check_l M zf row.base X
  refine ⟨m,τ,X,η,code,?_,ce,
    check_mem_force_l row.order zf row.base check ce master.1 (row.top m master.1) ((unit q).mpr rfl)⟩
  intro r hr
  have eq := (unit r).mp hr
  subst r
  exact ⟨qp,guard⟩

theoremₛ advance (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hull : Hsub_d pairs ω χ I N) (bn : M.mem β N) (ab : M.MemberSubset α β)
    (row : Row_stage_d M α B R b) (next : Row_stage_d M β C S b) (O : Cond_order_d M D V D)
    (first : Row_link_d pairs α B R C S) (last : Row_link_d pairs β C S D V)
    (hp : M.mem p D) (pil : Row_pil_d pairs α B R b C S N)
    (T : M.Domain → M.Domain → Prop)
    (separate : ∀ C E, ∃ Y, ∀ r, M.mem r Y ↔ M.mem r E ∧ P C r)
    (task : ∀ r, M.mem r E ↔ M.mem r D ∧ (Entry_d M r p V ∧ T k r))
    (moves : ∀ m, Mstr_d M B R B N m → ∀ U, Generic_d M B R B U → U m →
      ∀ q, M.mem q N → Active M B D V U q → P B q →
      ∃ r, M.mem r N ∧ Active M B D V U r ∧
        Entry_d M r q V ∧ T k r ∧ P C r)
    (state : Row_pr_state_d pairs α B R b D N y) (extra : State M P B R b V p y) :
    ∃ z, Row_pr_state_d pairs β C S b D N z ∧ State M P C S b V p z ∧
      Row_pr_move_d pairs α B R b D V N β S E y z := by
  obtain_dep ⟨m,τ,Q,code,master,name,quot,hit⟩ := state
  obtain_dep ⟨m',τ',X,η,key,sub,check,forced⟩ := extra
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M code key
  obtain_dep ⟨Y,cut⟩ := separate C E
  obtain_dep ⟨z,s,σ,a,st,move,pair,_,ca,member⟩ :=
    advance_quotient Z enum onto hull bn ab row next.order O first last code master quot name hit
      (E := Y) (by
        rintro U gen gm q qn active ⟨e,chk,all,inj,val⟩
        have qx := (image_member_l e inj all).mp
          ((qval_mem_forcing_l row.order zf gen val (chk X η check)).mp ⟨m,gm,forced⟩)
        obtain ⟨qp,guard⟩ := sub q qx
        obtain_dep ⟨r,rn,hr,rq,good,ready⟩ := moves m master U gen gm q qn active guard
        exact ⟨r,rn,hr,rq,(cut r).mpr ⟨(task r).mpr
          ⟨hr.1,O.trans r q p hr.1 active.1 hp rq qp,good⟩,ready⟩⟩)
      (fun _ => True) (by
        intro ρ Q' q' n' h'
        obtain_dep ⟨s,sc,ms,master',low⟩ := pil ρ m Q' q' n' h' master
        exact ⟨s,sc,ms,master',low,trivial⟩)
  refine ⟨z,st,⟨s,σ,Y,a,pair,?_,ca,member⟩,
    move_subset Z row.base (fun r hr => ((cut r).mp hr).1) move⟩
  intro r hr
  obtain ⟨re,ready⟩ := (cut r).mp hr
  exact ⟨((task r).mp re).2.1,ready⟩

variable {Q B₀ R₀ : M.Domain}

/-- Real seriality for the strengthened state. The induction and
the fusion itself are performed by the proper iteration machinery. -/
theoremₛ serial (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (sys : Row_system_d pairs δ F K b) (hd : Entry_d M γ D F) (hv : Entry_d M γ V K)
    (hull : Hsub_d pairs ω χ I N)
    (pil : ∀ β, M.mem β N → Row_pil_stage_d pairs F K b N β)
    (cof : M.IsCofinalOrdinalSequence pairs Q ω γ) (qn : M.mem Q N) (wn : M.mem ω N)
    (ba : Entry_d M b a Q) (hb₀ : Entry_d M a B₀ F) (hr₀ : Entry_d M a R₀ K)
    (hp : M.mem p D) (T : M.Domain → M.Domain → Prop)
    (separate : ∀ C E, ∃ Y, ∀ r, M.mem r Y ↔ M.mem r E ∧ P C r)
    (moves : ∀ α B R β C S, M.mem α γ → M.mem α N → M.mem β γ → M.mem β N →
      Entry_d M α B F → Entry_d M α R K → Entry_d M β C F → Entry_d M β S K →
      ∀ m, Mstr_d M B R B N m → ∀ U, Generic_d M B R B U → U m →
      ∀ q, M.mem q N → Active M B D V U q → P B q →
      ∀ k, M.mem k ω → ∃ r, M.mem r N ∧ Active M B D V U r ∧
        Entry_d M r q V ∧ T k r ∧ P C r)
    (state : Row_pr_state_d pairs a B₀ R₀ b D N y₀)
    (extra : State M P B₀ R₀ b V p y₀)
    (seq : M.IsSetFunctionFromTo pairs E ω L)
    (tasks : ∀ k Y, Entry_d M k Y E → ∀ r, M.mem r Y ↔ M.mem r D ∧ (Entry_d M r p V ∧ T k r))
    {m} (η : Env M m) (θ : BinarySchema (m+8))
    (read : ∀ i y, θ.denote (requestEnv η F K b D V N Q E) i y ↔
      ∃ α B R, Entry_d M i α Q ∧ Entry_d M α B F ∧ Entry_d M α R K ∧
        Row_pr_state_d pairs α B R b D N y ∧ State M P B R b V p y) :
    Serial Z ω b F K γ D V E := by
  have weak : M.IsCofinalNondecreasingOrdinalSequence pairs Q ω γ :=
    ⟨cof.1, ⟨cof.isIncreasing.1,fun i hi j hj ij u v iu jv =>
      .inr (cof.isIncreasing.2 i hi j hj ij u v iu jv)⟩,cof.2.2⟩
  have fn := weak.isSetFunctionFromTo
  have idx i α (edge : Entry_d M i α Q) : M.mem α N :=
    hull_lookup Z hull fn.1 qn (hull_nat Z hull wn i (fn.input_mem_of_pairMember edge)) edge
  refine ⟨Q,N,weak,m,η,θ,(fun i y => ∃ α B R, Entry_d M i α Q ∧
    Entry_d M α B F ∧ Entry_d M α R K ∧ Row_pr_state_d pairs α B R b D N y ∧
    State M P B R b V p y),read,?_,⟨y₀,a,B₀,R₀,ba,hb₀,hr₀,state,extra⟩,?_⟩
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
  obtain_dep ⟨z,next,guard',move⟩ := advance Z P enum onto hull bj ab
    (sys.stages α B R hb hr) (sys.stages β C S hc hs) (sys.stages γ D V hd hv).order first last hp
    (pil β bj α B R C S ai ab hb hr hc hs) T separate (tasks i Y iy)
    (fun m ms G gen gm q qn active ok =>
      moves α B R β C S ag ai bg bj hb hr hc hs m ms G gen gm q qn active ok i hi) st guard
  exact ⟨z,⟨β,C,S,jb,hc,hs,next,guard'⟩,j,α,B,R,β,C,S,Y,ij,ia,jb,hb,hr,hc,hs,iy,move⟩

end RowQuotient.Guided

end InfinitaryCombinatorics.CountableSupport
