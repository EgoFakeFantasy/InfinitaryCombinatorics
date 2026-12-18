import BinaryGraft
import LaverClub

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

variable {D X L : M.Domain}

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Handles_d / handles_m (A n p D q) in M using I :=
  ⟪q ∈ A ∧ keeps_sat_l(n,p,q) ∧ ∀ s ∈ q,
    Formula.satisfies_isSequenceOfLength_iff(s,n) → ∃ d, Laver.covers_sat_l(A,s,q,D,d)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Partial_d / partial_m (A n p D X) in M using I :=
  ⟪(∀ s ∈ X, s ∈ p ∧ Formula.satisfies_isSequenceOfLength_iff(s,n)) →
    ∃ q ∈ A, keeps_sat_l(n,p,q) ∧ ∀ s ∈ X, ∃ d, Laver.covers_sat_l(A,s,q,D,d)⟫

/-- Thin below the nodes of a finite level one at a time. Later grafts
may shrink the other tails but never lose their dense witnesses. -/
theoremₛ handles_in (hw : M.IsOmega ω) (pos : ord) {E}
    (subE : M.MemberSubset E A) (hp : M.mem p E) (hn : M.mem n ω)
    (reply : ∀ u, M.mem u E → ∀ s, M.mem s u → M.IsSequenceOfLength pairs s n →
      ∃ q, M.mem q E ∧ Keeps_d pairs n u q ∧ ∃ d, Laver.Covers_d M E s q D d) :
    ∃ q, Handles_d pairs E n p D q := by
  obtainₛ L,level := ⟪s ∈ p | Formula.satisfies_isSequenceOfLength_iff(s,n)⟫ using pairs
  have h := ((pos.cond p).mp (subE p hp)).1
  have fin := finite_level Z hw h.2.1 h.1 hn (L := L) fun s hs =>
    ⟨h.2.2.1.1 s ((level s).mp hs).1,((level s).mp hs).2⟩
  let η := ((((Definable.nilEnv p).push E).push n).push p).push D
  let φ : UnarySchema 4 := { code := closedₛ partial_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read X : φ.denote η X ↔ Partial_d pairs E n p D X :=
    readₛ partial_sat_l pairs Z.1 (η.push X) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  suffices φ.denote η L by
    obtain_dep ⟨q,hq,keep,hits⟩ := (read L).mp this (fun s => (level s).mp)
    exact ⟨q,hq,keep,fun s hs ls => hits s ((level s).mpr ⟨keep.1 s hs,ls⟩)⟩
  apply ZF.finite_ind_l pairs zf hw φ η _ _ L fin
  · intro O empty
    exact (read O).mpr fun _ => ⟨p,hp,⟨fun _ e => e,fun _ e _ => e⟩,
      fun s hs => (empty s hs).elim⟩
  intro X s Y _ ih add
  apply (read Y).mpr
  intro sub
  obtain_dep ⟨u,hu,keep,hits⟩ := (read X).mp ih fun t ht => sub t ((add t).mpr (.inl ht))
  obtain ⟨hs,ls⟩ := sub s ((add s).mpr (.inr rfl))
  obtain_dep ⟨q,hq,kq,hit⟩ := reply u hu s (keep.2 s hs ls) ls
  refine ⟨q,hq,⟨go kq.1 keep.1,fun t ht lt => kq.2 t (keep.2 t ht lt) lt⟩,?_⟩
  intro t ht
  rcases (add t).mp ht with old | rfl
  · obtain_dep ⟨d,da,dd,cover⟩ := hits t old
    exact ⟨d,da,dd,fun y hy => cover y (kq.1 y hy)⟩
  exact hit

theoremₛ handles (hw : M.IsOmega ω) (pos : ord) (hp : M.mem p A) (hn : M.mem n ω)
    (dense : Dense_set_d M A T A D) : ∃ q, Handles_d pairs A n p D q := by
  refine handles_in Z hw pos (E := A) (fun _ h => h) hp hn ?_
  intro u hu s hs ls
  have h := ((pos.cond u).mp hu).1
  obtain_dep ⟨v,hv,cut⟩ := narrow Z hw pos hu hs
  obtain_dep ⟨r,hr,rd⟩ := dense.2 v hv (fun e => KP.mem_irrefl_d kp A (e ▸ hv))
  have rv := ((pos.edge r v).mp hr.2.2).2.2
  have sr := contains Z hw ((pos.cond r).mp hr.1).1 (h.2.2.1.1 s hs)
    (fun t ht => ((cut t).mp (rv t ht)).2)
  obtain_dep ⟨q,hq,kq,above⟩ := graft Z hw pos hu hr.1 sr ls (fun t ht => ((cut t).mp (rv t ht)).1)
  exact ⟨q,hq,kq,r,hr.1,rd,above⟩

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Fork_d / fork_m (ω B p s k) in M using I :=
  ⟪∃ t ∈ p, s ⊆ t ∧ (∃ m ∈ k, Formula.satisfies_isSequenceOfLength_iff(t,m)) ∧
    ∀ a ∈ B, ∃ v ∈ p, fseq_end_sat_l(ω,v,t,a)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Raise_d / raise_m (ω B p n k) in M using I :=
  ⟪n ∈ k ∧ ∀ s ∈ p, Formula.satisfies_isSequenceOfLength_iff(s,n) → fork_sat_l(ω,B,p,s,k)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Heights_d / heights_m (ω B p n X) in M using I :=
  ⟪X ⊆ p → ∃ k ∈ ω, n ∈ k ∧ ∀ s ∈ X, fork_sat_l(ω,B,p,s,k)⟫

theoremₛ fork_mono (f : Fork_d pairs ω B p s i) (ij : M.MemberSubset i j) :
    Fork_d pairs ω B p s j := by
  obtain_dep ⟨t,ht,st,⟨m,hm,len⟩,split⟩ := f
  exact ⟨t,ht,st,⟨m,ij m hm,len⟩,split⟩

/-- Choose a height beyond the next fork on every cone of a level. -/
theoremₛ raise_height (hw : M.IsOmega ω) (h : perf p) (hn : M.mem n ω) :
    ∃ k, M.mem k ω ∧ Raise_d pairs ω B p n k := by
  obtainₛ L,level := ⟪s ∈ p | Formula.satisfies_isSequenceOfLength_iff(s,n)⟫ using pairs
  have fin := finite_level Z hw h.2.1 h.1 hn (L := L) fun s hs =>
    ⟨h.2.2.1.1 s ((level s).mp hs).1,((level s).mp hs).2⟩
  let η := ((((Definable.nilEnv p).push ω).push B).push p).push n
  let φ : UnarySchema 4 := { code := closedₛ heights_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read X : φ.denote η X ↔ Heights_d pairs ω B p n X :=
    readₛ heights_sat_l pairs Z.1 (η.push X) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  suffices φ.denote η L by
    obtain_dep ⟨k,hk,nk,all⟩ := (read L).mp this (fun s hs => ((level s).mp hs).1)
    exact ⟨k,hk,nk,fun s hs ls => all s ((level s).mpr ⟨hs,ls⟩)⟩
  apply ZF.finite_ind_l pairs zf hw φ η _ _ L fin
  · intro E empty
    obtain_dep ⟨i,si,hi⟩ := hw.1.2 n hn
    exact (read E).mpr fun _ => ⟨i,hi,si.predecessor_mem,fun s hs => (empty s hs).elim⟩
  intro X s Y _ ih add
  apply (read Y).mpr
  intro sub
  obtain_dep ⟨i,hi,ni,all⟩ := (read X).mp ih fun t ht => sub t ((add t).mpr (.inl ht))
  obtain_dep ⟨t,ht,st,split⟩ := h.2.2.2.2 s (sub s ((add s).mpr (.inr rfl)))
  obtain_dep ⟨m,hm,ft⟩ := (h.2.1 t).mp (h.2.2.1.1 t ht)
  obtain_dep ⟨k,hk,ik,mk⟩ : ∃ k, M.mem k ω ∧ M.MemberSubset i k ∧ M.mem m k := by
    rcases (hw.isOrdinal kp).wellOrder.linear.compare i hi m hm with eq | im | mi
    · obtain_dep ⟨k,sk,hk⟩ := hw.1.2 m hm
      exact ⟨k,hk,fun x hx => (sk x).mpr (.inl ((eq x).mp hx)),sk.predecessor_mem⟩
    · obtain_dep ⟨k,sk,hk⟩ := hw.1.2 m hm
      exact ⟨k,hk,fun x hx => (sk x).mpr (.inl (((hw.isOrdinal kp).mem hm).transitive i im x hx)),
        sk.predecessor_mem⟩
    exact ⟨i,hi,fun _ e => e,mi⟩
  refine ⟨k,hk,ik n ni,?_⟩
  intro u hu
  rcases (add u).mp hu with old | rfl
  · exact fork_mono Z (all u old) ik
  exact ⟨t,ht,st,⟨m,mk,length Z hw hm ft⟩,split⟩

end BinaryTree
end InfinitaryCombinatorics.CountableSupport
