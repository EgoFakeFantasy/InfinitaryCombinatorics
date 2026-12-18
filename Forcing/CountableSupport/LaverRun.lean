import LaverClub

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Laver
open YesMetaZFC.SetTheory.Descriptive Miller
variable {ω S A T B R p q r t s v u x D : M.Domain}
local_alias "order" => TreeFactor.TreeOrder_d (M := M) test ω A T S
local_alias "aux" => Miller.Poset_d pairs ω B R S

variable {N J L K o : M.Domain}

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Direct_d / direct_m (ω S A T J i L v Q) in M using I :=
  ⟪Miller.branchAt_sat_l(ω,L,v) ∧
    ∀ D, Miller.task_sat_l(A,T,J,i,D) → barrier_sat_l(S,A,D,Q)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Step_d / step_m (ω S A T B R o J i L K) in M using I :=
  ⟪Miller.advance_sat_l(ω,B,R,o,i,L,K) ∧
    ∀ v Q, entry_sat_l(v,Q,K) → direct_sat_l(ω,S,A,T,J,i,L,v,Q)⟫

/-- Select immediate children and their pure refinements for a
definable label test. Different fusions may impose different tests. -/
theoremₛ step_by (hw : M.IsOmega ω) (pos : order) (m : aux)
    (empty : ∀ x, ¬ M.mem x o)
    {W} (prod : M.IsCartesianProduct pairs W S A) (i : M.Domain)
    (sub : M.MemberSubset L W) (front : Front_d pairs ω B N L)
    {Y} (ok : M.Domain → Prop) (cut : ∀ y, M.mem y Y ↔ M.mem y W ∧
      ∃ v Q, KPair_d M y v Q ∧ BranchAt_d pairs ω L v ∧ ok Q)
    (make : ∀ p, M.mem p A → M.mem p N → ∀ v, M.mem v p → Split_d pairs ω p v →
      ∃ q, M.mem q A ∧ M.mem q N ∧ M.MemberSubset q p ∧ Trunk_d pairs ω q v ∧ ok q) :
    ∃ K, M.MemberSubset K W ∧ Front_d pairs ω B N K ∧ Advance_d pairs ω B R o i L K ∧
      ∀ v Q, Entry_d M v Q K → BranchAt_d pairs ω L v ∧ ok Q := by
  have many t p (tp : Entry_d M t p L) n (hn : M.mem n ω) :
      ∃ a, M.mem a ω ∧ M.mem n a ∧ ∃ v, M.mem v p ∧ Fseq_end_d pairs ω v t a ∧
        Viable_d pairs ω B R N o i L Y v := by
    obtain ⟨_,pn,_,split⟩ := front.1 t p tp
    have hp : M.mem p A := by
      obtain_dep ⟨z,pair,hz⟩ := tp
      obtain_dep ⟨s,_,q,hq,pq⟩ := (prod z).mp (sub z hz)
      exact (kpair_injective_l M pq pair).2 ▸ hq
    obtain_dep ⟨a,ha,na,v,hv,ext⟩ := split n hn
    have vs := (trees Z pos hp).2.1.1 v hv
    have sv := fork Z hw pos m hp split v hv (Fseq_end_d.subset_l pairs ext)
    obtain_dep ⟨q,hq,qn,qp,stem,hit⟩ := make p hp pn v hv sv
    obtain_dep ⟨y,code⟩ := (pairs).total v q
    have wy := (prod y).mpr ⟨v,vs,q,hq,code⟩
    refine ⟨a,ha,na,v,hv,ext,y,(cut y).mpr ⟨wy,v,q,code,⟨t,p,a,tp,hv,ext⟩,hit⟩,
      v,q,code,forget Z hw pos m hq,qn,stem.1,stem.2.2 v stem.1 (fun _ h => h),
      fun _ h => h,?_,t,p,a,tp,hv,ext,qp⟩
    intro D task
    obtain_dep ⟨z,_,hz⟩ := task.1
    exact (empty z hz).elim
  obtain_dep ⟨K,ky,fr,next⟩ := advance_thin Z hw m front i many
  refine ⟨K,fun y hy => ((cut y).mp (ky y hy)).1,fr,next,?_⟩
  rintro v Q ⟨y,pair,hy⟩
  obtain_dep ⟨_,u,P,eq,d⟩ := (cut y).mp (ky y hy)
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M eq pair
  exact d

/-- The choice pool only contains immediate children. Both the chosen
tree and its barrier belong to the ground, with the tree in N. -/
theoremₛ step (hw : M.IsOmega ω) (pos : order) (m : aux) (ready : Ready pairs ω S A T N)
    (inj : M.IsSetInjectionFromTo pairs J N ω) (empty : ∀ x, ¬ M.mem x o)
    {W} (prod : M.IsCartesianProduct pairs W S A) (i : M.Domain)
    (sub : M.MemberSubset L W) (front : Front_d pairs ω B N L) :
    ∃ K, M.MemberSubset K W ∧ Front_d pairs ω B N K ∧ Step_d pairs ω S A T B R o J i L K := by
  obtainₛ Y,cut := ⟪y ∈ W | ∃ v Q, kpair_sat_l(y,v,Q) ∧
    direct_sat_l(ω,S,A,T,J,i,L,v,Q)⟫ using pairs
  exact step_by Z hw pos m empty prod i sub front
    (fun Q => ∀ D, Task_d M A T J i D → Barrier_d M S A D Q) cut
    (fun _ hp pn _ hv sv => next_tree Z hw pos m ready inj hp pn hv sv i)

theoremₛ run (hw : M.IsOmega ω) (pos : order) (m : aux) (ready : Ready pairs ω S A T N)
    (inj : M.IsSetInjectionFromTo pairs J N ω) (hp : M.mem p A) (pn : M.mem p N) :
    ∃ o X H, Run pairs ω B R N o X H p ∧
      ∀ i j L K, M.SuccessorOf j i → Entry_d M i L H → Entry_d M j K H →
        ∀ v Q, Entry_d M v Q K → Direct_d pairs ω S A T J i L v Q := by
  obtain_dep ⟨o,empty,_⟩ := hw.1.1
  obtain_dep ⟨_,tree,t,stem⟩ := trees Z pos hp
  obtainₛ W,prod := ⟪S × A⟫ using pairs
  obtain_dep ⟨d,pair⟩ := (pairs).total t p
  have root : Entry_d M t p W := ⟨d,pair,(prod d).mpr ⟨t,tree.1 t stem.1,p,hp,pair⟩⟩
  let ρ := ((((((((Definable.nilEnv p).push ω).push S).push A).push T).push B).push R).push o).push J
  let φ : UnarySchema (8+2) := {
    code := closedₛ step_m (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have law i L K : φ.denote ((ρ.push i).push L) K ↔ Step_d pairs ω S A T B R o J i L K :=
    readₛ step_sat_l pairs Z.1 (((ρ.push i).push L).push K)
      (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨X,H,seq,all⟩ := run_with_steps Z φ ρ _ law (fun _ _ _ h => h.1) hw
    root stem.1 (stem.2.2 t stem.1 (fun _ h => h)) (forget Z hw pos m hp) pn
    (fun i _ _ sub fr => step Z hw pos m ready inj empty prod i sub fr)
  exact ⟨o,X,H,seq,fun i j L K ij il jk => (all i j L K ij il jk).2⟩

end Laver
end InfinitaryCombinatorics.CountableSupport
