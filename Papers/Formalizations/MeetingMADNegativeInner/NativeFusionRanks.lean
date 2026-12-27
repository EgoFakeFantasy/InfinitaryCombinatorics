import Formalizations.MeetingMADNegativeInner.NativeRankSequence

namespace Formalizations.MeetingMADNegativeInner
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.SetTheory.Descriptive

universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

variable (I : kpair_convention_l.Interpretation M) in
set_predicate PacketStageRank_d / packetStageRank_m (w A U K D s H g o i f) in M using I :=
  ⟪∀ T, entry_sat_l(i,T,H) → packetRankSequence_sat_l(w,A,U,K,D,T,s,g,o,f)⟫

variable {w A U K D S s H Q g o : M.Domain}

theoremₛ native_fusion_branch_each
    (_hw : M.IsOmega w)
    (run : PacketFusionRows_d pairs w A U K D S s H)
    (cut : PacketFusionIntersection_d M w S H Q)
    (bg : PacketBranch_d pairs w D Q g)
    {i T} (it : Entry_d M i T H) :
    PacketBranch_d pairs w D T g := by
  obtain_dep ⟨P,fn⟩ := run.1
  exact ⟨bg.1,fun n hn => by
    obtain_dep ⟨x,xq,xr⟩ := bg.2 n hn
    exact ⟨x,((cut x).mp xq).2 i (fn.input_mem_of_pairMember it) T it,xr⟩⟩

theoremₛ native_fusion_rank_at
    (hw : M.IsOmega w)
    (run : PacketFusionRows_d pairs w A U K D S s H)
    (cut : PacketFusionIntersection_d M w S H Q)
    (qt : Tree_d (M := M) S Q)
    (_space : Fseq_space_d pairs w D S)
    {x i j T r} (xq : M.mem x Q) (sx : M.MemberSubset s x)
    (fx : M.IsSetFunctionFromTo pairs x i D) (ij : M.mem i j)
    (jt : Entry_d M j T H) (rank : PacketRank_d pairs w A U K D T x r) :
    PacketRank_d pairs w A U K D Q x r := by
  obtain_dep ⟨P,fn⟩ := run.1
  have _xt := ((cut x).mp xq).2 j (fn.input_mem_of_pairMember jt) T jt
  have tb := run.2.1 j T jt
  apply packet_rank_of_same_desc Z rank
  intro a y ext
  by_cases ys : M.mem y S
  · exact (native_fusion_row_stable Z hw run cut xq sx fx ij jt ys ext).symm
  exact ⟨fun yt => (ys (tb.1.1 y yt)).elim,fun yq => (ys (qt.1 y yq)).elim⟩

theoremₛ native_fusion_ranks
    (hw : M.IsOmega w)
    (run : PacketFusionRows_d pairs w A U K D S s H)
    (cut : PacketFusionIntersection_d M w S H Q)
    (qt : Tree_d (M := M) S Q)
    (space : Fseq_space_d pairs w D S) :
    ∀ x, M.mem x Q → M.MemberSubset s x →
      ∃ r, PacketRank_d pairs w A U K D Q x r := by
  obtain_dep ⟨P,fn⟩ := run.1
  intro x xq sx
  obtain_dep ⟨i,hi,fx⟩ := (space x).mp (qt.1 x xq)
  obtain_dep ⟨j,ij,hj⟩ := hw.1.2 i hi
  obtain_dep ⟨T,_,jt⟩ := fn.2.2 j hj
  have xt := ((cut x).mp xq).2 j hj T jt
  obtain_dep ⟨r,hr⟩ := (run.2.1 j T jt).2.2.2.1 x xt sx
  exact ⟨r,native_fusion_rank_at Z hw run cut qt space xq sx fx ij.predecessor_mem jt hr⟩

theoremₛ native_fusion_stage_functions
    (hw : M.IsOmega w)
    (run : PacketFusionRows_d pairs w A U K D S s H)
    (cut : PacketFusionIntersection_d M w S H Q)
    (bg : PacketBranch_d pairs w D Q g) (ho : M.mem o w) :
    ∃ P F, M.IsSetFunctionFromTo pairs F w P ∧
      ∀ i f, Entry_d M i f F → PacketStageRank_d pairs w A U K D s H g o i f := by
  obtain_dep ⟨V,vfn⟩ := run.1
  obtainₛ W,prod := ⟪w × w⟫ using pairs
  obtain_dep ⟨P,pow⟩ := ZF.exists_powerSet zf W
  let ρ := (((((((((Definable.nilEnv w).push w).push A).push U).push K).push D).push s).push H).push g).push o
  let φ : BinarySchema 9 := {
    code := closedₛ packetStageRank_m (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read i f : φ.denote ρ i f ↔ PacketStageRank_d pairs w A U K D s H g o i f :=
    readₛ packetStageRank_sat_l pairs Z.1 ((ρ.push i).push f) (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨F,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := w) (Y := P) (by
    intro i hi
    obtain_dep ⟨T,_,it⟩ := vfn.2.2 i hi
    have gt := native_fusion_branch_each Z hw run cut bg it
    obtain_dep ⟨f,rs⟩ := native_rank_sequence_exists Z hw gt ho (run.2.1 i T it).2.2.2.1
    have sub : M.MemberSubset f W := by
      intro p hp
      obtain_dep ⟨n,r,nr⟩ := rs.1.1.1 p hp
      have h : Entry_d M n r f := ⟨p,nr,hp⟩
      exact (prod p).mpr ⟨n,rs.1.input_mem_of_pairMember h,r,rs.1.output_mem_of_pairMember h,nr⟩
    exact ⟨f,(pow f).mpr sub,(read i f).mpr
      (fun T' it' => (vfn.1.2 i T T' it it') ▸ rs)⟩)
  exact ⟨P,F,fn,fun i f if' => (read i f).mp (law i f if')⟩

theoremₛ native_fusion_rank_agrees
    (hw : M.IsOmega w) (fnK : M.IsSetFunctionFromTo pairs K w w)
    (run : PacketFusionRows_d pairs w A U K D S s H)
    (cut : PacketFusionIntersection_d M w S H Q)
    (qt : Tree_d (M := M) S Q) (space : Fseq_space_d pairs w D S)
    (bg : PacketBranch_d pairs w D Q g)
    {F f} (rs : PacketRankSequence_d pairs w A U K D Q s g o f)
    (stage : ∀ i f, Entry_d M i f F → PacketStageRank_d pairs w A U K D s H g o i f)
    {i j f' r r'} (hj : M.mem j w) (ij : M.mem i j)
    (jf : Entry_d M j f' F) (ir : Entry_d M i r f) (ir' : Entry_d M i r' f') :
    r=r' := by
  obtain_dep ⟨P,fn⟩ := run.1
  have hi := rs.1.input_mem_of_pairMember ir
  obtain_dep ⟨T,_,jt⟩ := fn.2.2 j hj
  have gt := native_fusion_branch_each Z hw run cut bg jt
  obtain_dep ⟨x,xq,xr⟩ := bg.2 i hi
  have fx := xr.isSetFunctionFromTo bg.1 ((hw.isOrdinal kp).transitive.memberSubset hi)
  rcases native_rank_sequence_read Z hw bg rs xr ir with yes | no
  · rcases native_rank_sequence_read Z hw gt (stage j f' jf T jt) xr ir' with yes' | no'
    · exact packet_rank_unique Z hw fnK yes.2
        (native_fusion_rank_at Z hw run cut qt space xq yes.1 fx ij jt yes'.2)
    exact (no'.1 yes.1).elim
  · rcases native_rank_sequence_read Z hw gt (stage j f' jf T jt) xr ir' with yes' | no'
    · exact (no.1 yes'.1).elim
    exact no.2.trans no'.2.symm

#print axioms native_fusion_ranks
#print axioms native_fusion_stage_functions
#print axioms native_fusion_rank_agrees
end Formalizations.MeetingMADNegativeInner



