import LaverPure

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

open YesMetaZFC.SetTheory.ZFC
variable {N X J : M.Domain}

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Reply_d / reply_m (ω S A T t p D q) in M using I :=
  ⟪q ∈ A ∧ q ⊆ p ∧ trunk_sat_l(ω,q,t) ∧
    (dense_set_sat_l(A,T,A,D) → barrier_sat_l(S,A,D,q))⟫

structure Ready (I : kpair_convention_l.Interpretation M) (ω S A T N : M.Domain) : Prop where
  refineTree : ∀ t p D, M.mem t S → M.mem p N → M.mem D N →
    (∃ q, Reply_d I ω S A T t p D q) → ∃ q, M.mem q N ∧ Reply_d I ω S A T t p D q
  witness : ∀ v q D, M.mem v S → M.mem q N → M.mem D N →
    (∃ d, Covers_d M A v q D d) → ∃ d, M.mem d N ∧ Covers_d M A v q D d

/-- First close under pure tree choices, then under the dense labels
at individual nodes. Only the space of finite sequences needs counting. -/
theoremₛ club (hw : M.IsOmega ω) (pos : order) (inc : M.MemberSubset A X) :
    ∃ C, Cc_club_d pairs ω X C ∧ ∀ N, M.mem N C → Ready pairs ω S A T N := by
  have small := ZF.countable_fseq_l pairs zf hw (ZF.exists_inclusionInjection zf pairs
    (fun _ h => h)) ((read Z _ _ _).mp pos.1).1
  let ρ := ((((Definable.nilEnv ω).push ω).push S).push A).push T
  let φ : UnarySchema (4+1+2) := {
    code := closedₛ reply_m (.bound 7) (.bound 6) (.bound 5) (.bound 4)
      (.bound 3) (.bound 2) (.bound 1) .newest }
  have step t p D q : φ.denote (((ρ.push t).push p).push D) q ↔ Reply_d pairs ω S A T t p D q :=
    readₛ reply_sat_l pairs Z.1 ((((ρ.push t).push p).push D).push q)
      (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  let η := (Definable.nilEnv A).push A
  let ψ : UnarySchema (1+1+2) := {
    code := closedₛ covers_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have hit v q D d : ψ.denote (((η.push v).push q).push D) d ↔ Covers_d M A v q D d :=
    readₛ covers_sat_l M ((((η.push v).push q).push D).push d)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨C,hc,_⟩ := ZFC.cc_all_l pairs Z hw X
  obtain_dep ⟨V,hv,f⟩ := labelled_club pairs Z hw small hc φ ρ
  obtain_dep ⟨W,hw',g⟩ := labelled_club pairs Z hw small hv ψ η
  refine ⟨W,hw',fun N hn => ⟨?_,?_⟩⟩
  · rintro t p D ht hp hd ⟨q,hq⟩
    obtain_dep ⟨y,hy,h⟩ := (f N (g N hn).1).2 t p D ht hp hd
      ⟨q,inc q hq.1,(step t p D q).mpr hq⟩
    exact ⟨y,hy,(step t p D y).mp h⟩
  rintro v q D hv hq hd ⟨d,hd'⟩
  obtain_dep ⟨y,hy,h⟩ := (g N hn).2 v q D hv hq hd
    ⟨d,inc d hd'.1,(hit v q D d).mpr hd'⟩
  exact ⟨y,hy,(hit v q D y).mp h⟩

theoremₛ next_tree (hw : M.IsOmega ω) (pos : order) (m : aux) (ready : Ready pairs ω S A T N)
    (inj : M.IsSetInjectionFromTo pairs J N ω) (hp : M.mem p A) (pn : M.mem p N)
    (ht : M.mem t p) (split : Split_d pairs ω p t) (i : M.Domain) :
    ∃ q, M.mem q A ∧ M.mem q N ∧ M.MemberSubset q p ∧ Trunk_d pairs ω q t ∧
      ∀ D, Task_d M A T J i D → Barrier_d M S A D q := by
  have choose D (dn : M.mem D N) : ∃ q, M.mem q N ∧ Reply_d pairs ω S A T t p D q := by
    apply ready.refineTree t p D ((trees Z pos hp).2.1.1 t ht) pn dn
    by_cases dense : Dense_set_d M A T A D
    · obtain_dep ⟨q,hq,sub,tr,hit⟩ := pure Z hw pos m hp ht split dense
      exact ⟨q,hq,sub,tr,fun _ => hit⟩
    obtain_dep ⟨q,hq,tr,eq⟩ := restrict Z hw pos m hp ht split
    exact ⟨q,hq,fun x hx => ((eq x).mp hx).1,tr,fun h => (dense h).elim⟩
  by_cases task : ∃ D, Task_d M A T J i D
  · obtain_dep ⟨D,di,dense⟩ := task
    obtain_dep ⟨q,qn,hq,sub,tr,hit⟩ := choose D (inj.1.input_mem_of_pairMember di)
    exact ⟨q,hq,qn,sub,tr,fun E he => (inj.2 D E i di he.1) ▸ hit dense⟩
  obtain_dep ⟨q,qn,hq,sub,tr,_⟩ := choose p pn
  exact ⟨q,hq,qn,sub,tr,fun D h => (task ⟨D,h⟩).elim⟩

end Laver
end InfinitaryCombinatorics.CountableSupport
