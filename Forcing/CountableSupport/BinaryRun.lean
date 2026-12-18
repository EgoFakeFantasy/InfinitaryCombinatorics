import BinaryClub

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace BinaryTree
open YesMetaZFC.SetTheory.Descriptive
variable {ω B S A T p q r s t x y u v a n m k i j : M.Domain}
local_alias "sp" => Fseq_space_d pairs ω B S
local_alias "perf" => Perfect_d pairs ω B S

open Miller
variable {b : Bool}
local_alias "ord" => Order pairs ω B S A T b

variable {X H J N L K : M.Domain}

variable (M : Structure.{u}) in
set_predicate Frame_d / frame_m (H i n p) in M :=
  ⟪∃ L, entry_sat_l(i,L,H) ∧ kpair_sat_l(L,n,p)⟫

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate Step_d / step_m (ω B A T J i L K) in M using I :=
  ⟪∀ n p m q, kpair_sat_l(L,n,p) → kpair_sat_l(K,m,q) →
    raise_sat_l(ω,B,p,n,m) ∧ keeps_sat_l(m,p,q) ∧
    (∀ D, Miller.task_sat_l(A,T,J,i,D) → handles_sat_l(A,m,p,D,q))⟫

set_predicate Link_d / link_m (L K) in M using I :=
  ⟪∀ n p m q, kpair_sat_l(L,n,p) → kpair_sat_l(K,m,q) → n ∈ m ∧ keeps_sat_l(n,p,q)⟫
end

/-- H is a set of the ground. Its ith row gives a height n and a tree
p. Later trees agree with p up through n. The next row already carries
a fork above every node at n and handles the ith dense set. -/
structure Run (I : kpair_convention_l.Interpretation M) (ω B A T J N H p : M.Domain) : Prop where
  total : ∀ i, M.mem i ω → ∃ n q, Frame_d M H i n q
  valid : ∀ i n q, Frame_d M H i n q → M.mem i ω ∧ M.mem n ω ∧ M.mem q A ∧ M.mem q N
  unique : ∀ i n q m r, Frame_d M H i n q → Frame_d M H i m r → n = m ∧ q = r
  first : ∀ o, (∀ x, ¬ M.mem x o) → Frame_d M H o o p
  step : ∀ i j n q m r, M.SuccessorOf j i → Frame_d M H i n q → Frame_d M H j m r →
    Raise_d I ω B q n m ∧ Keeps_d I m q r ∧
    (∀ D, Task_d M A T J i D → Handles_d I A m q D r)
  chain : ∀ i j n q m r, M.mem i j → Frame_d M H i n q → Frame_d M H j m r →
    M.mem n m ∧ Keeps_d I n q r

/-- Convert any internal sequence of admissible frames and local
successor steps into a run, including coherence between arbitrary rows.
The frame space may encode more constraints than just a height and tree. -/
theoremₛ run_of_steps (hw : M.IsOmega ω) (pos : ord)
    (fn : M.IsSetFunctionFromTo pairs H ω X)
    (valid : ∀ L, M.mem L X → ∃ n u, M.mem n ω ∧ M.mem u A ∧ M.mem u N ∧ KPair_d M L n u)
    (start : ∀ o, (∀ x, ¬ M.mem x o) → Frame_d M H o o p)
    (steps : ∀ i j L K, M.SuccessorOf j i → Entry_d M i L H → Entry_d M j K H →
      Step_d pairs ω B A T J i L K) : Run pairs ω B A T J N H p := by
  have decode {L n u} (hl : M.mem L X) (e : KPair_d M L n u) :
      M.mem n ω ∧ M.mem u A ∧ M.mem u N := by
    obtain_dep ⟨k,v,hk,va,vn,code⟩ := valid L hl
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M code e
    exact ⟨hk,va,vn⟩
  let η := Definable.nilEnv p
  let ψ : BinarySchema 0 := { code := closedₛ link_m (.bound 1) .newest }
  have link L K : ψ.denote η L K ↔ Link_d pairs L K :=
    readₛ link_sat_l pairs Z.1 ((η.push L).push K) (.bound 1) .newest
  have lower {m n u v} (nm : M.mem n m)
      (hm : M.mem m ω) (hu : M.mem u A) (hv : M.mem v A) (keep : Keeps_d pairs m u v) :
      Keeps_d pairs n u v :=
    ⟨keep.1,fun _ ht lt => below_level Z hw ((pos.cond u).mp hu).1 ((pos.cond v).mp hv).1
      keep hm ht lt (((hw.isOrdinal kp).mem hm).transitive n nm)⟩
  have chain := ZF.rel_chain_l pairs zf ψ η hw fn (by
    intro L K W _ hk hw' lk kw
    apply (link L W).mpr
    intro n u k w first last
    obtain_dep ⟨m,v,hm,hv,_,mid⟩ := valid K hk
    obtain ⟨hk',wa,_⟩ := decode hw' last
    obtain ⟨nm,a⟩ := (link L K).mp lk n u m v first mid
    obtain ⟨mk,c⟩ := (link K W).mp kw m v k w mid last
    have nk := ((hw.isOrdinal kp).mem hk').transitive m mk n nm
    refine ⟨nk,go c.1 a.1,?_⟩
    intro t ht lt
    exact (lower nm hm hv wa c).2 t (a.2 t ht lt) lt) (by
    intro i j L K ij il jk
    apply (link L K).mpr
    intro n u m v a b'
    obtain ⟨_,ua,_⟩ := decode (fn.output_mem_of_pairMember il) a
    obtain ⟨hm,va,_⟩ := decode (fn.output_mem_of_pairMember jk) b'
    obtain ⟨raise,keep,_⟩ := steps i j L K ij il jk n u m v a b'
    exact ⟨raise.1,lower raise.1 hm ua va keep⟩)
  refine ⟨?_,?_,?_,start,?_,?_⟩
  · intro i hi
    obtain_dep ⟨L,hl,il⟩ := fn.2.2 i hi
    obtain_dep ⟨n,u,_,_,_,code⟩ := valid L hl
    exact ⟨n,u,L,il,code⟩
  · rintro i n u ⟨L,il,e⟩
    exact ⟨fn.input_mem_of_pairMember il,decode (fn.output_mem_of_pairMember il) e⟩
  · rintro i n u m v ⟨L,il,e⟩ ⟨K,ik,f⟩
    have eq := fn.1.2 i L K il ik
    subst K
    exact kpair_injective_l M e f
  · rintro i j n u m v ij ⟨L,il,e⟩ ⟨K,jk,f⟩
    exact steps i j L K ij il jk n u m v e f
  rintro i j n u m v ij ⟨L,il,e⟩ ⟨K,jk,f⟩
  exact (link L K).mp (chain i j L K ij il jk) n u m v e f

variable (I : kpair_convention_l.Interpretation M) in
set_predicate RowsStep_d / rowsStep_m (ω B A T J W i L K) in M using I :=
  ⟪∀ n p m q, kpair_sat_l(L,n,p) → kpair_sat_l(K,m,q) →
    raise_sat_l(ω,B,p,n,m) ∧ keeps_sat_l(m,p,q) ∧
    (∀ D, Miller.task_sat_l(A,T,J,i,D) → handles_sat_l(A,m,p,D,q)) ∧
    (∀ D, entry_sat_l(i,D,W) → handles_sat_l(A,m,p,D,q))⟫

/-- In addition to ordinary dense tasks, allow a list of local
requests dense only in the suborder used to build the run. -/
theoremₛ run_with_rows {W} (hw : M.IsOmega ω) (pos : ord) (hp : M.mem p A) (pn : M.mem p N)
    (reply : ∀ i, M.mem i ω → ∀ n r, M.mem n ω → M.mem r A → M.mem r N →
      ∃ q, M.mem q A ∧ M.mem q N ∧ Keeps_d pairs n r q ∧
        (∀ D, Task_d M A T J i D → Handles_d pairs A n r D q) ∧
        (∀ D, Entry_d M i D W → Handles_d pairs A n r D q)) :
    ∃ H, Run pairs ω B A T J N H p ∧
      ∀ i j n u m v, M.SuccessorOf j i → Frame_d M H i n u → Frame_d M H j m v →
        ∀ D, Entry_d M i D W → Handles_d pairs A m u D v := by
  obtainₛ C,cut := ⟪x ∈ A | x ∈ N⟫
  obtainₛ X,prod := ⟪ω × C⟫ using pairs
  obtain_dep ⟨o,empty,ho⟩ := hw.1.1
  obtain_dep ⟨Y,yp⟩ := (pairs).total o p
  have start := (prod Y).mpr ⟨o,ho,p,(cut p).mpr ⟨hp,pn⟩,yp⟩
  let ρ := ((((((Definable.nilEnv p).push ω).push B).push A).push T).push J).push W
  let φ : UnarySchema (6+2) := {
    code := closedₛ rowsStep_m (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read i L K : φ.denote ((ρ.push i).push L) K ↔ RowsStep_d pairs ω B A T J W i L K :=
    readₛ rowsStep_sat_l pairs Z.1 (((ρ.push i).push L).push K)
      (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨H,fn,init,steps⟩ := ZFC.indexed_choice_l pairs Z φ ρ hw start (by
    intro i L hi hl
    obtain_dep ⟨n,hn,u,hu,code⟩ := (prod L).mp hl
    obtain ⟨ua,un⟩ := (cut u).mp hu
    obtain_dep ⟨m,hm,raise⟩ := raise_height Z hw ((pos.cond u).mp ua).1 hn
    obtain_dep ⟨v,va,vn,keep,hit⟩ := reply i hi m u hm ua un
    obtain_dep ⟨K,pair⟩ := (pairs).total m v
    refine ⟨K,(prod K).mpr ⟨m,hm,v,(cut v).mpr ⟨va,vn⟩,pair⟩,(read i L K).mpr ?_⟩
    intro n' u' m' v' a b'
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M code a
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair b'
    exact ⟨raise,keep,hit⟩)
  refine ⟨H,run_of_steps Z hw pos fn ?_ ?_ ?_,?_⟩
  · intro L hl
    obtain_dep ⟨n,hn,u,hu,code⟩ := (prod L).mp hl
    exact ⟨n,u,hn,((cut u).mp hu).1,((cut u).mp hu).2,code⟩
  · intro z hz
    have eq := Z.1.eq_of_same_members z o (fun x => ⟨fun h => (hz x h).elim,fun h => (empty x h).elim⟩)
    subst z
    exact ⟨Y,init o empty,yp⟩
  · intro i j L K ij il jk n u m v nu mv
    obtain ⟨a,b,c,_⟩ := (read i L K).mp (steps i j L K ij il jk) n u m v nu mv
    exact ⟨a,b,c⟩
  rintro i j n u m v ij ⟨L,il,nu⟩ ⟨K,jk,mv⟩
  exact ((read i L K).mp (steps i j L K ij il jk) n u m v nu mv).2.2.2

theoremₛ run (hw : M.IsOmega ω) (pos : ord) (hp : M.mem p A) (pn : M.mem p N)
    (reply : ∀ i, M.mem i ω → ∀ n r, M.mem n ω → M.mem r A → M.mem r N →
      ∃ q, M.mem q A ∧ M.mem q N ∧ Keeps_d pairs n r q ∧
        ∀ D, Task_d M A T J i D → Handles_d pairs A n r D q) :
    ∃ H, Run pairs ω B A T J N H p := by
  obtain_dep ⟨o,empty,_⟩ := hw.1.1
  obtain_dep ⟨H,h,_⟩ := run_with_rows Z hw pos hp pn (J := J) (W := o) (by
    intro i hi n r hn hr rn
    obtain_dep ⟨q,hq,qn,keep,hit⟩ := reply i hi n r hn hr rn
    exact ⟨q,hq,qn,keep,hit,fun D id' => id'.elim fun c h => (empty c h.2).elim⟩)
  exact ⟨H,h⟩

end BinaryTree
end InfinitaryCombinatorics.CountableSupport
