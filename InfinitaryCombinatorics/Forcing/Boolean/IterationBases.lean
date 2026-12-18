import InfinitaryCombinatorics.Forcing.Boolean.IterationMinima
import InfinitaryCombinatorics.Forcing.Boolean.OmegaSplit
import MillerJointBases
import YesMetaZFC.SetTheory.Filter.AlmostChain

/-! Derive the two remaining small minima from witnesses that survive
the iteration. The lower bounds use arbitrary new families. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.Values

namespace Iteration
variable {M : Structure.{1}} (Z : M.Models ZFC) {w k : M.Domain}
  (hw : M.IsOmega w)
local_alias "pairs" => pairing Z
include Z hw

theoremₛ filter_of_pbase {A} (old : PBase_d pairs w A) : FilterBase_d M w A := by
  obtain_dep ⟨inf,decide,meet,_⟩ := old
  obtain_dep ⟨o,_,ho⟩ := hw.1.1
  refine ⟨?_,?_,?_⟩
  · exact fun a ha => ⟨(inf a ha).1,(large_iff Z hw (inf a ha).1).mpr (inf a ha).2⟩
  · intro a ha b hb
    obtain_dep ⟨c,hc,ca,cb,_⟩ := meet a ha b hb o ho
    exact ⟨c,hc,ca,cb⟩
  · intro s hs
    obtain_dep ⟨a,ha,h⟩ := decide s hs
    exact ⟨a,ha,h.imp (fun yes n _ => yes n) (fun no n _ => no n)⟩

theoremₛ small_ultra (old : SmallBases_d pairs w k) :
    ∃ A, M.CardinalLessOrEqual pairs A k ∧ FilterBase_d M w A := by
  obtain_dep ⟨A,small,base⟩ := old.1
  exact ⟨A,small,filter_of_pbase Z hw base⟩

/-- Apply the internal free ultrafilter extension theorem to the empty chain.
Every member has elements beyond every internal cutoff. -/
theoremₛ power_ultra {P} (power : M.IsPowerSetOf P w) (size : M.IsCardinalOf pairs k P) :
    ∃ A, M.CardinalLessOrEqual pairs A k ∧ FilterBase_d M w A := by
  have zf := ZFC.models_zf_l Z
  obtainₛ O, empty := ⟪∅[M]⟫
  obtain_dep ⟨A,h,free,_⟩ := FilterZF.fi_almost_chain_ultrafilter_l pairs Z (S := O) hw
    (fun a ha => (empty a ha).elim) (fun a ha => (empty a ha).elim)
  have sub : M.MemberSubset A P := fun a ha => (power a).mpr (h.1.1 a ha)
  obtain_dep ⟨i,hi⟩ := ZF.exists_inclusionInjection zf pairs sub
  obtain_dep ⟨j,hj⟩ := size.2.symm zf pairs
  refine ⟨A,ZF.exists_compositionInjection zf pairs hi hj.1,?_,
    fun a ha b hb => h.1.2.2.2 a b ha hb,?_⟩
  · intro a ha
    refine ⟨h.1.1 a ha,fun n hn => ?_⟩
    by_contra bad
    apply free a ha
    have below : M.MemberSubset a n := fun i ia => Classical.byContradiction fun ni =>
      bad ⟨i,h.1.1 a ha i ia,ni,ia⟩
    exact ⟨n,hn,ZF.exists_inclusionInjection zf pairs below⟩
  intro s hs
  obtainₛ t, ht := ⟪i ∈ w | i ∉ s⟫
  rcases FilterZF.maximal_decides_d (ZF.modelsKP zf) power h hs ht with yes | no
  · exact ⟨s,yes,.inl fun _ _ => id⟩
  exact ⟨t,no,.inr fun i _ hi => ((ht i).mp hi).2⟩

theoremₛ ultra_at (r : ReapingAt_d pairs w k)
    (upper : ∃ A, M.CardinalLessOrEqual pairs A k ∧ FilterBase_d M w A) :
    UltraAt_d pairs w k := by
  obtain_dep ⟨o,_,ho⟩ := hw.1.1
  refine ⟨r.1,upper,?_⟩
  intro μ lt B cap base
  obtain_dep ⟨s,hs,cuts⟩ := r.2.2 μ lt B cap base.1
  obtain_dep ⟨a,ha,h⟩ := base.2.2 s hs
  rcases h with yes | no
  · obtain_dep ⟨n,hn,_,na,ns⟩ := (cuts a ha).2 o ho
    exact ns (yes n hn na)
  obtain_dep ⟨n,hn,_,na,ns⟩ := (cuts a ha).1 o ho
  exact no n hn na ns

/-- Use only the pairs in w × w. The old preservation theorem also
accepts untyped incidence sets, but quantifies over the same rows. -/
theoremₛ omega_upper {A} (split : OmegaSplit_d M w A) {x}
    (rows : InfiniteRows_d pairs w x) :
    ∃ s, M.mem s A ∧ CutsRows_d pairs w x s := by
  have many : ManyRows_d M w x := by
    intro n hn
    exact (cofinal_iff Z hw (fun a => Entry_d M n a x)).mp (rows.2 n hn)
  obtain_dep ⟨s,hs,colors⟩ := split.2 x many
  refine ⟨s,hs,fun n hn => ⟨?_,?_⟩⟩
  · apply (cofinal_iff Z hw (fun a => Entry_d M n a x ∧ M.mem a s)).mpr
    intro i hi
    obtain_dep ⟨m,hm,im,ms,e⟩ := (colors n hn i hi).1
    exact ⟨m,hm,im,e,ms⟩
  apply (cofinal_iff Z hw (fun a => Entry_d M n a x ∧ ¬ M.mem a s)).mpr
  intro i hi
  obtain_dep ⟨m,hm,im,ms,e⟩ := (colors n hn i hi).2
  exact ⟨m,hm,im,e,ms⟩

/-- A constant sequence converts simultaneous splitting into splitting. -/
theoremₛ constant_rows {y} (large : Large_d M w y) :
    ∃ x, InfiniteRows_d pairs w x ∧ ∀ s, CutsRows_d pairs w x s → Cuts_d M w y s := by
  obtainₛ x, graph, edge := ⟪i,m ∈ w | m ∈ y⟫ using pairs
  refine ⟨x,⟨graph,?_⟩,?_⟩
  · intro i hi k hk
    obtain_dep ⟨a,ha,ge,ay⟩ := large k hk
    exact ⟨a,ha,ge,(edge i a).mpr ⟨hi,ha,ay⟩⟩
  intro s cut
  obtain_dep ⟨o,_,ho⟩ := hw.1.1
  constructor
  · intro k hk
    obtain_dep ⟨a,ha,ge,e,h⟩ := (cut o ho).1 k hk
    exact ⟨a,ha,ge,((edge o a).mp e).2.2,h⟩
  intro k hk
  obtain_dep ⟨a,ha,ge,e,h⟩ := (cut o ho).2 k hk
  exact ⟨a,ha,ge,((edge o a).mp e).2.2,h⟩

theoremₛ omega_at (s : SplitAt_d pairs w k) {A} (small : M.CardinalLessOrEqual pairs A k)
    (split : OmegaSplit_d M w A) :
    OmegaSplitAt_d pairs w k := by
  refine ⟨s.1,⟨A,small,split.1,fun _ rows => omega_upper Z hw split rows⟩,?_⟩
  intro μ lt B cap sub
  by_contra bad
  apply s.2.2 μ lt B cap
  refine ⟨sub,fun y _hy inf => ?_⟩
  obtain_dep ⟨x,rows,use⟩ := constant_rows Z hw inf
  by_contra no
  exact bad ⟨x,rows,fun t ht cut => no ⟨t,ht,use t cut⟩⟩

end Iteration
end InfinitaryCombinatorics.Forcing.Boolean
