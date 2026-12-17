import BinaryFront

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

variable {N J X : M.Domain}
open YesMetaZFC.SetTheory.ZFC

structure Ready (I : kpair_convention_l.Interpretation M) (ω S A N : M.Domain) : Prop where
  refineTree : ∀ t p D, M.mem t ω → M.mem p N → M.mem D N →
    (∃ q, Handles_d I A t p D q) → ∃ q, M.mem q N ∧ Handles_d I A t p D q
  witness : ∀ v q D, M.mem v S → M.mem q N → M.mem D N →
    (∃ d, Laver.Covers_d M A v q D d) → ∃ d, M.mem d N ∧ Laver.Covers_d M A v q D d

/-- Close the hull both under the simultaneous thinning operation
and under individual labels on a given front. -/
theoremₛ club (hw : M.IsOmega ω) (pos : ord) (inc : M.MemberSubset A X) :
    ∃ C, Cc_club_d pairs ω X C ∧ ∀ N, M.mem N C → Ready pairs ω S A N := by
  have top := ((pos.cond S).mp pos.top).1
  have small := ZF.countable_fseq_l pairs zf hw (ZF.exists_inclusionInjection zf pairs
    ((hw.isOrdinal kp).transitive.memberSubset (two_nat Z hw top.1))) top.2.1
  have self : M.CardinalLessOrEqual pairs ω ω := ZF.exists_inclusionInjection zf pairs (fun _ h => h)
  let ρ := (Definable.nilEnv A).push A
  let φ : UnarySchema (1+1+2) := {
    code := closedₛ handles_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have step n p D q : φ.denote (((ρ.push n).push p).push D) q ↔ Handles_d pairs A n p D q :=
    readₛ handles_sat_l pairs Z.1 ((((ρ.push n).push p).push D).push q)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  let η := (Definable.nilEnv A).push A
  let ψ : UnarySchema (1+1+2) := {
    code := closedₛ Laver.covers_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have hit v q D d : ψ.denote (((η.push v).push q).push D) d ↔ Laver.Covers_d M A v q D d :=
    readₛ Laver.covers_sat_l M ((((η.push v).push q).push D).push d)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨C,hc,_⟩ := ZFC.cc_all_l pairs Z hw X
  obtain_dep ⟨V,hv,f⟩ := labelled_club pairs Z hw self hc φ ρ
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

theoremₛ respond (hw : M.IsOmega ω) (pos : ord) (ready : Ready pairs ω S A N)
    (inj : M.IsSetInjectionFromTo pairs J N ω) (hp : M.mem p A) (pn : M.mem p N)
    (hn : M.mem n ω) (i : M.Domain) :
    ∃ q, M.mem q A ∧ M.mem q N ∧ Keeps_d pairs n p q ∧
      ∀ D, Task_d M A T J i D → Handles_d pairs A n p D q := by
  by_cases task : ∃ D, Task_d M A T J i D
  · obtain_dep ⟨D,di,dense⟩ := task
    obtain_dep ⟨q,qn,h⟩ := ready.refineTree n p D hn pn (inj.1.input_mem_of_pairMember di)
      (handles Z hw pos hp hn dense)
    exact ⟨q,h.1,qn,h.2.1,fun E he => (inj.2 D E i di he.1) ▸ h⟩
  exact ⟨p,hp,pn,⟨fun _ h => h,fun _ h _ => h⟩,fun D h => (task ⟨D,h⟩).elim⟩

end BinaryTree
end InfinitaryCombinatorics.CountableSupport
