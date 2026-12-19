import SquareRecursion

/-! # Compression of a regressive coherent sequence

This is the local step from a global square sequence to square at κ.
The induction is carried out on the ground model's ordinals, including
at limits of countable cofinality. -/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Square
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
variable {κ θ G H b D : M.Domain}

set_predicate Good_d / good_m (κ H b D) in M :=
  ⟪club_sat(D,b) ∧ short_sat(κ,D) ∧
    ∀ a, acc_sat(D,b,a) → ∀ E, rd_entry0_sat_l(a,E,H) → trace_sat(D,a,E)⟫

theoremₛ reduction_good (Z : M.Models ZF) (ko : M.IsOrdinal κ)
    (data : Regressive Z κ θ G) (run : Run Z κ θ G H)
    (bt : M.mem b θ) (bl : M.IsLimitOrdinal b) (bd : Rd_entry_d b D H)
    (ih : ∀ τ, M.mem τ b → M.IsLimitOrdinal τ → ∀ C, Rd_entry_d τ C H → Good_d κ H τ C) :
    Good_d κ H b D := by
  rcases run.eqn b D bd with ⟨no,e⟩|⟨yes,B,τ,r,C,bb,tb,rank,tc,pull⟩
  · subst D
    have bk : M.MemberSubset b κ := by
      rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) bl.1 ko with rfl|l|l
      · exact fun _ h => h
      · exact ko.transitive.memberSubset l
      · exact (no ⟨l,bl⟩).elim
    obtain ⟨cl,sh⟩ := whole Z bl bk
    refine ⟨cl,sh,?_⟩
    intro a acc E ae
    rcases run.eqn a E ae with ⟨_,e⟩|⟨yes,_⟩
    · subst E
      exact fun x => ⟨fun h => ⟨bl.1.transitive a acc.1 x h,h⟩,And.right⟩
    · exact (no ⟨bl.1.transitive a acc.1 κ yes.1,bl⟩).elim
  obtain ⟨club,_,cut⟩ := data.rows b bt bl yes.1 B bb
  obtain ⟨cc,sh,tr⟩ := ih τ tb (rank_limit Z bl club rank) C tc
  refine ⟨pull_club Z bl.1 club rank pull cc,pull_short Z rank pull sh,?_⟩
  intro a acc E ae
  obtain ⟨large,i,ai,small⟩ := pull_acc Z club rank pull acc
  obtain ⟨ka,coh⟩ := cut a large
  have al := acc_limit bl.1 acc
  rcases run.eqn a E ae with ⟨no,_⟩|⟨_,A,σ,s,L,aa,_,rk,sl,cutE⟩
  · exact (no ⟨ka,al⟩).elim
  have trace := coh A aa
  have eq := rank_trace Z al.1 rank rk trace ai
  subst σ
  exact pull_trace Z al.1 rank rk trace ai (tr i small L sl) pull cutE

private set_predicate Fault_d / fault_m (κ H b) in M :=
  ⟪Formula.satisfies_isLimitOrdinal_iff(b) ∧ ∃ D, rd_entry0_sat_l(b,D,H) ∧ ¬ Good_d(κ,H,b,D)⟫

theoremₛ run_good (Z : M.Models ZF) (ko : M.IsOrdinal κ) (ho : M.IsOrdinal θ)
    (data : Regressive Z κ θ G) (run : Run Z κ θ G H)
    (bt : M.mem b θ) (bl : M.IsLimitOrdinal b) (bd : Rd_entry_d b D H) :
    Good_d κ H b D := by
  obtainₛ U, bad := ⟪x ∈ θ | Fault_d(κ,H,x)⟫
  apply Classical.byContradiction
  intro no
  obtain ⟨a,au,least⟩ := ho.least_eq_l Z.1 (fun x h => ((bad x).mp h).1)
    ⟨b,(bad b).mpr ⟨bt,bl,D,bd,no⟩⟩
  obtain ⟨at',al,E,ae,fail⟩ := (bad a).mp au
  apply fail
  apply reduction_good Z ko data run at' al ae
  intro τ ta tl C tc
  apply Classical.byContradiction
  intro notGood
  have tu := (bad τ).mpr ⟨ho.transitive a at' τ ta,tl,C,tc,notGood⟩
  exact (least τ tu).elim (fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) a (eq ▸ ta))
    (fun at'' => KP.mem_irrefl_d (ZF.modelsKP Z) a (al.1.transitive τ ta a at''))

/-- The regressive order-type bound alone suffices. In particular no
regularity, cardinality or power assumptions on κ are used. -/
theoremₛ compress (Z : M.Models ZF) (ko : M.IsOrdinal κ) (ho : M.IsOrdinal θ)
    (data : Regressive Z κ θ G) : Holds κ θ := by
  obtain ⟨H,run⟩ := reduce_rows Z ho data
  obtain ⟨S,lim⟩ := limits Z θ ho
  obtain ⟨P,pow⟩ := ZF.exists_powerSet Z θ
  obtain ⟨F,graph,cut⟩ := ZF.exists_restriction Z (pairs Z) H S
  have spec b (bs : M.mem b S) : M.mem b θ ∧ M.IsLimitOrdinal b :=
    ⟨((lim b).mp bs).1,(limit_iff ho ((lim b).mp bs).1).mp ((lim b).mp bs)⟩
  have get b (bs : M.mem b S) : ∃ D, Rd_entry_d b D H :=
    (run.dom b).mp (spec b bs).1
  have fn : M.IsSetFunctionFromTo (pairs Z) F S P := by
    refine ⟨⟨graph,fun a c d ac ad => run.fn.2 a c d ((cut a c).mp ac).2 ((cut a d).mp ad).2⟩,
      fun b => ⟨fun bs => (get b bs).imp fun D h => (cut b D).mpr ⟨bs,h⟩,
        fun ⟨D,bd⟩ => ((cut b D).mp bd).1⟩,?_⟩
    intro b bs
    obtain ⟨D,bd⟩ := get b bs
    obtain ⟨bt,bl⟩ := spec b bs
    have cl := (run_good Z ko ho data run bt bl bd).1
    exact ⟨D,(pow D).mpr fun x xd => ho.transitive b bt x (cl.1 x xd),(cut b D).mpr ⟨bs,bd⟩⟩
  refine ⟨S,lim,F,P,pow,fn0_of_function_l (ZF.modelsKP Z) fn,?_⟩
  intro b D bd
  obtain ⟨bs,bh⟩ := (cut b D).mp bd
  obtain ⟨bt,bl⟩ := spec b bs
  obtain ⟨cl,sh,coh⟩ := run_good Z ko ho data run bt bl bh
  refine ⟨cl,sh,?_⟩
  intro a acc
  have at' := ho.transitive b bt a acc.1
  exact ⟨(lim a).mpr ((limit_iff ho at').mpr (acc_limit bl.1 acc)),
    fun E ae => coh a acc E ((cut a E).mp ae).2⟩

end InfinitaryCombinatorics.Jensen.Square
