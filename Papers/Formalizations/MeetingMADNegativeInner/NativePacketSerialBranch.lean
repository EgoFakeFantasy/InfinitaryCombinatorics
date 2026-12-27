import Formalizations.MeetingMADNegativeInner.NativePacketLevels
import YesMetaZFC.SetTheory.DependentChoice

namespace Formalizations.MeetingMADNegativeInner

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.SetTheory.Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M Z.1 (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP zf

variable (M : Structure.{u}) in
set_predicate PacketChainAt_d / packetChainAt_m (F j) in M :=
  ⟪∀ i ∈ j, ∀ s v, entry_sat_l(i,s,F) → entry_sat_l(j,v,F) → s ⊆ v⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate PacketLongAt_d / packetLongAt_m (w D F i) in M using I :=
  ⟪∃ s n, entry_sat_l(i,s,F) ∧ n ∈ w ∧
    Formula.satisfies_isFunctionFromTo_iff(s,n,D) ∧ i ⊆ n⟫

variable {w D S T X E : M.Domain}

/-- Strict inclusion between two finite sequence graphs forces
strict increase of their actual ordinal domains. -/
theorem packet_strict_length (hw : M.IsOmega w) {s v m n}
    (hm : M.mem m w) (hn : M.mem n w)
    (fs : M.IsSetFunctionFromTo pairs s m D)
    (fv : M.IsSetFunctionFromTo pairs v n D)
    (sub : M.MemberSubset s v) (strict : ¬M.MemberSubset v s) :
    M.mem m n := by
  have ord := hw.isOrdinal kp
  have mn : M.MemberSubset m n := by
    intro i hi
    obtain_dep ⟨x,_,p,pair,hp⟩ := fs.2.2 i hi
    exact fv.input_mem_of_pairMember (show Entry_d M i x v from ⟨p,pair,sub p hp⟩)
  rcases KP.ordinal_trichotomy_l kp (ord.mem hm) (ord.mem hn) with eq | lt | gt
  · subst n
    apply False.elim
    apply strict
    intro p hp
    obtain_dep ⟨i,x,pair⟩ := fv.1.1 p hp
    obtain_dep ⟨y,_,q,pq,hq⟩ := fs.2.2 i (fv.input_mem_of_pairMember ⟨p,pair,hp⟩)
    have same := fv.1.2 i x y ⟨p,pair,hp⟩ ⟨q,pq,sub q hq⟩
    subst y
    exact ((pairs).unique pair pq).symm ▸ hq
  · exact lt
  · exact (KP.mem_irrefl_d kp n (mn n gt)).elim

/-- Use native dependent choice on literal strictly extending
finite nodes, then form their internal union. Returns an actual
branch and the actual chosen chain with cofinal lengths. -/
theoremₛ packet_branch_from_strict_serial (hw : M.IsOmega w)
    (space : Fseq_space_d pairs w D S) (tree : Tree_d (M := M) S T)
    (subX : M.MemberSubset X T) {v} (hv : M.mem v X)
    (serial : ∀ s, M.mem s X → ∃ t, M.mem t X ∧ Entry_d M s t E)
    (grow : ∀ s t, M.mem s X → M.mem t X → Entry_d M s t E →
      M.MemberSubset s t ∧ ¬M.MemberSubset t s) :
    ∃ g F, PacketBranch_d pairs w D T g ∧
      M.IsSetFunctionFromTo pairs F w X ∧ M.MemberSubset v g ∧
      (∀ i s, Entry_d M i s F → M.MemberSubset s g) ∧
      (∀ i, M.mem i w → PacketLongAt_d pairs w D F i) ∧
      ∀ i j s t, M.SuccessorOf j i → Entry_d M i s F → Entry_d M j t F → Entry_d M s t E := by
  obtain_dep ⟨F,ff,init,step⟩ := ZFC.dependent_choice_l pairs Z hw hv serial
  have ord := hw.isOrdinal kp
  have node {i s} (is : Entry_d M i s F) : M.mem s T :=
    subX s (ff.output_mem_of_pairMember is)
  have next {i j s t} (succ : M.SuccessorOf j i)
      (is : Entry_d M i s F) (jt : Entry_d M j t F) :
      M.MemberSubset s t ∧ ¬M.MemberSubset t s :=
    grow s t (ff.output_mem_of_pairMember is) (ff.output_mem_of_pairMember jt) (step i j s t succ is jt)
  have chain : ∀ j, M.mem j w → PacketChainAt_d M F j := by
    let ρ := (Definable.nilEnv F).push F
    let φ : UnarySchema 1 := { code := closedₛ packetChainAt_m (.bound 1) .newest }
    have read j : φ.denote ρ j ↔ PacketChainAt_d M F j :=
      readₛ packetChainAt_sat_l M Z.1 (ρ.push j) (.bound 1) .newest
    apply hw.induction (PacketChainAt_d M F)
    · obtain_dep ⟨Y,hy⟩ := ZF.separation_exists_d zf φ ρ w
      exact ⟨Y,fun j => (hy j).trans (and_congr Iff.rfl (read j))⟩
    · intro o empty i hi
      exact (empty i hi).elim
    · intro i hi ih j succ l lj s t ls jt
      obtain_dep ⟨u,_,iu⟩ := ff.2.2 i hi
      have ut := (next succ iu jt).1
      rcases (succ l).mp lj with li | eq
      · exact fun p hp => ut p (ih l li s u ls iu p hp)
      · have eql := Z.1.eq_of_same_members l i eq
        subst l
        exact (ff.1.2 i s u ls iu).symm ▸ ut
  have long : ∀ i, M.mem i w → PacketLongAt_d pairs w D F i := by
    let ρ := (((Definable.nilEnv w).push w).push D).push F
    let φ : UnarySchema 3 := { code := closedₛ packetLongAt_m (.bound 3) (.bound 2) (.bound 1) .newest }
    have read i : φ.denote ρ i ↔ PacketLongAt_d pairs w D F i :=
      readₛ packetLongAt_sat_l pairs Z.1 (ρ.push i) (.bound 3) (.bound 2) (.bound 1) .newest
    apply hw.induction (PacketLongAt_d pairs w D F)
    · obtain_dep ⟨Y,hy⟩ := ZF.separation_exists_d zf φ ρ w
      exact ⟨Y,fun i => (hy i).trans (and_congr Iff.rfl (read i))⟩
    · intro o empty
      have ov := init o empty
      obtain_dep ⟨m,hm,fv⟩ := (space v).mp (tree.1 v (subX v hv))
      exact ⟨v,m,ov,hm,fv,fun p hp => (empty p hp).elim⟩
    · intro i hi ih j succ
      obtain_dep ⟨s,m,is,hm,fs,im⟩ := ih
      obtain_dep ⟨l,il,hl⟩ := hw.1.2 i hi
      have hj := il.eq Z.1 succ ▸ hl
      obtain_dep ⟨t,_,jt⟩ := ff.2.2 j hj
      obtain_dep ⟨n,hn,ft⟩ := (space t).mp (tree.1 t (node jt))
      have st := next succ is jt
      have mn := packet_strict_length Z hw hm hn fs ft st.1 st.2
      have in' : M.mem i n := by
        rcases ord.compare_eq_l Z.1 hi hm with eq | lt | gt
        · exact eq.symm ▸ mn
        · exact (ord.mem hn).transitive m mn i lt
        · exact (KP.mem_irrefl_d kp m (im m gt)).elim
      refine ⟨t,n,jt,hn,ft,fun x hx => ?_⟩
      rcases (succ x).mp hx with xi | eq
      · exact (ord.mem hn).transitive i in' x xi
      · exact (Z.1.eq_of_same_members x i eq).symm ▸ in'
  obtain_dep ⟨V,ran⟩ := ZF.exists_range_of_setFunction zf pairs ff.1 ff.2.1
  obtain_dep ⟨g,join⟩ := KP.exists_union kp V
  have embed i s (is : Entry_d M i s F) : M.MemberSubset s g :=
    fun p hp => (join p).mpr ⟨s,(ran s).mpr ⟨i,is⟩,hp⟩
  have from_node i x (ix : Entry_d M i x g) :
      ∃ s j, Entry_d M j s F ∧ Entry_d M i x s := by
    obtain_dep ⟨p,pair,hp⟩ := ix
    obtain_dep ⟨s,hs,ps⟩ := (join p).mp hp
    obtain_dep ⟨j,js⟩ := (ran s).mp hs
    exact ⟨s,j,js,p,pair,ps⟩
  have field {i x} (ix : Entry_d M i x g) : M.mem i w ∧ M.mem x D := by
    obtain_dep ⟨s,j,js,is⟩ := from_node i x ix
    obtain_dep ⟨m,hm,fs⟩ := (space s).mp (tree.1 s (node js))
    exact ⟨ord.transitive m hm i (fs.input_mem_of_pairMember is),fs.output_mem_of_pairMember is⟩
  have reached (i : M.Domain) (hi : M.mem i w) : ∃ x, Entry_d M i x g := by
    obtain_dep ⟨j,succ,hj⟩ := hw.1.2 i hi
    obtain_dep ⟨s,n,js,hn,fs,jn⟩ := long j hj
    obtain_dep ⟨x,_,p,pair,ps⟩ := fs.2.2 i (jn i succ.predecessor_mem)
    exact ⟨x,p,pair,embed j s js p ps⟩
  have fg : M.IsSetFunctionFromTo pairs g w D := by
    refine ⟨⟨?_,?_⟩,?_,?_⟩
    · intro p hp
      obtain_dep ⟨s,hs,ps⟩ := (join p).mp hp
      obtain_dep ⟨j,js⟩ := (ran s).mp hs
      obtain_dep ⟨m,hm,fs⟩ := (space s).mp (tree.1 s (node js))
      exact fs.1.1 p ps
    · intro i x y ix iy
      obtain_dep ⟨s,j,js,is⟩ := from_node i x ix
      obtain_dep ⟨t,k,kt,it⟩ := from_node i y iy
      obtain_dep ⟨m,hm,fs⟩ := (space s).mp (tree.1 s (node js))
      obtain_dep ⟨n,hn,ft⟩ := (space t).mp (tree.1 t (node kt))
      rcases ord.compare_eq_l Z.1 (ff.input_mem_of_pairMember js) (ff.input_mem_of_pairMember kt) with eq|lt|gt
      · subst k
        have st := ff.1.2 j s t js kt
        exact fs.1.2 i x y is (st.symm ▸ it)
      · obtain_dep ⟨p,pair,hp⟩ := is
        exact ft.1.2 i x y ⟨p,pair,chain k (ff.input_mem_of_pairMember kt) j lt s t js kt p hp⟩ it
      · obtain_dep ⟨p,pair,hp⟩ := it
        exact fs.1.2 i x y is ⟨p,pair,chain j (ff.input_mem_of_pairMember js) k gt t s kt js p hp⟩
    · intro i
      exact ⟨reached i,fun ⟨_,ix⟩ => (field ix).1⟩
    · intro i hi
      obtain_dep ⟨x,ix⟩ := reached i hi
      exact ⟨x,(field ix).2,ix⟩
  obtain_dep ⟨o,empty,_⟩ := hw.1.1
  have vg := embed o v (init o empty)
  refine ⟨g,F,⟨fg,?_⟩,ff,vg,embed,long,step⟩
  intro n hn
  obtain_dep ⟨s,m,ns,hm,fs,nm⟩ := long n hn
  obtain_dep ⟨u,rest⟩ := ZF.exists_restriction zf pairs s n
  have fu := rest.isSetFunctionFromTo fs nm
  have us := (space u).mpr ⟨n,hn,fu⟩
  have subU : M.MemberSubset u s := by
    intro p hp
    obtain_dep ⟨i,x,pair⟩ := fu.1.1 p hp
    obtain_dep ⟨q,pq,hq⟩ := ((rest.2 i x).mp ⟨p,pair,hp⟩).2
    exact ((pairs).unique pair pq).symm ▸ hq
  have ut := tree.2 s (node ns) u us subU
  refine ⟨u,ut,fu.1.1,?_⟩
  intro i x
  constructor
  · intro ix
    obtain_dep ⟨p,pair,hp⟩ := ix
    exact ⟨fu.input_mem_of_pairMember ⟨p,pair,hp⟩,p,pair,embed n s ns p (subU p hp)⟩
  · rintro ⟨hi,ix⟩
    obtain_dep ⟨y,_,iy⟩ := fu.2.2 i hi
    obtain_dep ⟨p,pair,hp⟩ := iy
    exact (fg.1.2 i y x ⟨p,pair,embed n s ns p (subU p hp)⟩ ix) ▸ (show Entry_d M i y u from ⟨p,pair,hp⟩)

end Formalizations.MeetingMADNegativeInner