import Formalizations.MeetingMADNegativeInner.NativePacketLevels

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

variable {w A U K D S C R top : M.Domain}

theorem packet_node_fixes (space : Fseq_space_d pairs w D S)
    {T s i x} (tree : Tree_d (M := M) S T) (hs : M.mem s T)
    (comp : ∀ v, M.mem v T → M.MemberSubset v s ∨ M.MemberSubset s v)
    (ix : Entry_d M i x s) : Miller.Fixes_d M T i x := by
  intro v hv y iy
  rcases comp v hv with vs | sv
  · obtain_dep ⟨_,_,fs⟩ := (space s).mp (tree.1 s hs)
    obtain_dep ⟨p,pair,hp⟩ := iy
    exact fs.1.2 i y x ⟨p,pair,vs p hp⟩ ix
  · obtain_dep ⟨_,_,fv⟩ := (space v).mp (tree.1 v hv)
    obtain_dep ⟨p,pair,hp⟩ := ix
    exact fv.1.2 i y x iy ⟨p,pair,sv p hp⟩

theorem packet_pos_node (pos : PacketPoset_d pairs w A U K D S C R top)
    {T s} (hT : M.mem T C) (hs : M.mem s T) :
    PacketValidWord_d pairs w K D s := by
  obtain_dep ⟨t,tree⟩ := ((pos.2.1 T).mp hT).2
  exact (tree.2.2.1 s hs).1

theorem packet_pos_tree (pos : PacketPoset_d pairs w A U K D S C R top)
    {T} (hT : M.mem T C) : Tree_d (M := M) S T := by
  obtain_dep ⟨t,tree⟩ := ((pos.2.1 T).mp hT).2
  exact tree.1

theorem packet_pos_levels (hw : M.IsOmega w)
    (free : ∀ Y, M.mem Y U → ¬Finite_d pairs w Y)
    (pos : PacketPoset_d pairs w A U K D S C R top)
    {T} (hT : M.mem T C) : ∀ i, M.mem i w → Miller.Reached_d M T i := by
  obtain_dep ⟨t,tree⟩ := ((pos.2.1 T).mp hT).2
  exact packet_levels Z hw free tree

/-- The actual generic branch is a member of the target model and
every coordinate value is supported by every tree in the genuine filter. -/
theorem packet_possible_branch {N : Structure.{u}} (nz : N.Models ZFC)
    (hw : M.IsOmega w) (free : ∀ Y, M.mem Y U → ¬Finite_d pairs w Y)
    (space : Fseq_space_d pairs w D S) (pos : PacketPoset_d pairs w A U K D S C R top)
    (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {H} (sub : N.MemberSubset H (e C))
    (gen : Generic_d M C R C (fun q => N.mem (e q) H)) :
    ∃ g, N.IsSetFunctionFromTo (pairing nz) g (e w) (e D) ∧
      ∀ i v, Entry_d N i v g → Miller.Possible_d N H i v := by
  let I := pairing nz
  let ρ := (Definable.nilEnv H).push H
  let φ : BinarySchema 1 := { code := closedₛ Miller.possible_m (.bound 2) (.bound 1) .newest }
  have read i x : φ.denote ρ i x ↔ Miller.Possible_d N H i x :=
    readₛ Miller.possible_sat_l N nz.1 ((ρ.push i).push x) (.bound 2) (.bound 1) .newest
  have edge := image_entry_iff_l e inj full (KP.exists_pair kp) nz.1
  obtain_dep ⟨g,fn,law⟩ := ZFC.uniformize_formula_l I nz φ ρ (X := e w) (Y := e D) (by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := (full w a).mp ha
    obtain_dep ⟨p,hp,s,hs,⟨x,ix⟩,comp⟩ := packet_decide_dense Z hw free space pos gen hi
    have pC := (gen.proper p hp).1
    have tree := packet_pos_tree Z pos pC
    obtain_dep ⟨_,_,fs⟩ := (space s).mp (tree.1 s hs)
    have fix := packet_node_fixes Z space tree hs comp ix
    refine ⟨e x,(full D _).mpr ⟨x,fs.output_mem_of_pairMember ix,rfl⟩,(read _ _).mpr ?_⟩
    intro b hb
    obtain ⟨q,_,rfl⟩ := (full C b).mp (sub b hb)
    obtain_dep ⟨r,hr,rp,rq⟩ := gen.directed p q hp hb
    obtain_dep ⟨v,hv,y,iy⟩ := packet_pos_levels Z hw free pos (gen.proper r hr).1 i hi
    have eq := fix v (((pos.2.2.2.1 r p).mp rp).2.2 v hv) y iy
    subst y
    exact ⟨e v,(full q _).mpr ⟨v,((pos.2.2.2.1 r q).mp rq).2.2 v hv,rfl⟩,
      (edge _ _ _).mp iy⟩)
  exact ⟨g,fn,fun i v iv => (read i v).mp (law i v iv)⟩

include Z in
/-- Any ground prefix decision is read by the actual branch function. -/
theorem packet_fixed_entry {N : Structure.{u}} (nz : N.Models ZFC)
    (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {H g : N.Domain}
    (fn : N.IsSetFunctionFromTo (pairing nz) g (e w) (e D))
    (law : ∀ i v, Entry_d N i v g → Miller.Possible_d N H i v)
    {p i x : M.Domain} (hp : N.mem (e p) H) (hi : M.mem i w)
    (fix : Miller.Fixes_d M p i x) : Entry_d N (e i) (e x) g := by
  obtain_dep ⟨v,hv,iv⟩ := fn.2.2 (e i) ((full w _).mpr ⟨i,hi,rfl⟩)
  obtain ⟨y,_,rfl⟩ := (full D v).mp hv
  obtain_dep ⟨t,ht,it⟩ := law _ _ iv _ hp
  obtain ⟨s,hs,rfl⟩ := (full p t).mp ht
  have edge := image_entry_iff_l e inj full (KP.exists_pair kp) nz.1
  have eq := fix s hs y ((edge _ _ _).mpr it)
  exact eq ▸ iv

/-- Restrict a finite node before the required coordinate. The
restriction lies in every comparable node reaching that coordinate. -/
theoremₛ packet_prefix_subset (hw : M.IsOmega w)
    {n m l s v u : M.Domain} (hm : M.mem m w) (hl : M.mem l w)
    (nm : M.mem n m) (nl : M.mem n l)
    (fs : M.IsSetFunctionFromTo pairs s m D)
    (fv : M.IsSetFunctionFromTo pairs v l D)
    (rest : M.IsRestrictionOf pairs u s n)
    (comp : M.MemberSubset s v ∨ M.MemberSubset v s) : M.MemberSubset u v := by
  have ord := hw.isOrdinal kp
  have fn := rest.isSetFunctionFromTo fs ((ord.mem hm).transitive.memberSubset nm)
  intro p hp
  obtain_dep ⟨i,x,pair⟩ := fn.1.1 p hp
  obtain ⟨hi,ix⟩ := (rest.2 i x).mp ⟨p,pair,hp⟩
  rcases comp with sv | vs
  · obtain_dep ⟨q,pq,hq⟩ := ix
    exact ((pairs).unique pair pq).symm ▸ (sv q hq)
  · obtain_dep ⟨y,_,iy⟩ := fv.2.2 i ((ord.mem hl).transitive n nl i hi)
    obtain_dep ⟨q,pq,hq⟩ := iy
    have same := fs.1.2 i y x ⟨q,pq,vs q hq⟩ ix
    subst y
    exact ((pairs).unique pair pq).symm ▸ hq

/-- The checked restriction of a decided node is the literal
restriction of the final possible branch, not just a pointwise code. -/
theorem packet_image_restriction {N : Structure.{u}} (nz : N.Models ZFC)
    (hw : M.IsOmega w) (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {H g : N.Domain}
    (fn : N.IsSetFunctionFromTo (pairing nz) g (e w) (e D))
    (law : ∀ i v, Entry_d N i v g → Miller.Possible_d N H i v)
    {p n m s u : M.Domain} (hp : N.mem (e p) H) (hm : M.mem m w)
    (nm : M.mem n m) (fs : M.IsSetFunctionFromTo pairs s m D)
    (rest : M.IsRestrictionOf pairs u s n)
    (fix : ∀ i x, Entry_d M i x s → Miller.Fixes_d M p i x) :
    N.IsRestrictionOf (pairing nz) (e u) g (e n) := by
  have ord := hw.isOrdinal kp
  have fu := rest.isSetFunctionFromTo fs ((ord.mem hm).transitive.memberSubset nm)
  have fe : N.IsSetFunctionFromTo (pairing nz) (e u) (e n) (e D) :=
    image_function_l e inj full fu
  have edge := image_entry_iff_l e inj full (KP.exists_pair kp) nz.1
  refine ⟨fe.1.1,?_⟩
  intro i x
  constructor
  · intro ix
    have hi := fe.input_mem_of_pairMember ix
    obtain ⟨i,hin,rfl⟩ := (full n i).mp hi
    obtain ⟨x,_,rfl⟩ := (full D x).mp (fe.output_mem_of_pairMember ix)
    have old := ((rest.2 i x).mp ((edge i x u).mpr ix)).2
    exact ⟨hi,packet_fixed_entry Z nz e inj full fn law hp
      (ord.transitive m hm n nm |> fun hn => ord.transitive n hn i hin) (fix i x old)⟩
  · rintro ⟨hi,ix⟩
    obtain ⟨i,hin,rfl⟩ := (full n i).mp hi
    obtain_dep ⟨a,_,ia⟩ := fu.2.2 i hin
    have old := ((rest.2 i a).mp ia).2
    have hwi := ord.transitive n (ord.transitive m hm n nm) i hin
    have ga := packet_fixed_entry Z nz e inj full fn law hp hwi (fix i a old)
    have eq := fn.1.2 _ _ _ ix ga
    exact eq.symm ▸ ((edge i a u).mp ia)

/-- Every literal finite restriction of the generic branch is a
checked node in every actual filter condition. -/
theorem packet_branch_in_each {N : Structure.{u}} (nz : N.Models ZFC)
    (hw : M.IsOmega w) (free : ∀ Y, M.mem Y U → ¬Finite_d pairs w Y)
    (space : Fseq_space_d pairs w D S) (pos : PacketPoset_d pairs w A U K D S C R top)
    (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {H g} (gen : Generic_d M C R C (fun q => N.mem (e q) H))
    (fn : N.IsSetFunctionFromTo (pairing nz) g (e w) (e D))
    (law : ∀ i v, Entry_d N i v g → Miller.Possible_d N H i v)
    {p} (hp : N.mem (e p) H) :
    PacketBranch_d (pairing nz) (e w) (e D) (e p) g := by
  refine ⟨fn,?_⟩
  intro a ha
  obtain ⟨n,hn,rfl⟩ := (full w a).mp ha
  obtain_dep ⟨q,hq,s,hs,⟨x,nx⟩,comp⟩ := packet_decide_dense Z hw free space pos gen hn
  have qtree := packet_pos_tree Z pos (gen.proper q hq).1
  obtain_dep ⟨m,hm,fs⟩ := (space s).mp (qtree.1 s hs)
  have nm := fs.input_mem_of_pairMember nx
  obtain_dep ⟨u,rest⟩ := ZF.exists_restriction zf pairs s n
  have fu := rest.isSetFunctionFromTo fs (((hw.isOrdinal kp).mem hm).transitive.memberSubset nm)
  have us := (space u).mpr ⟨n,hn,fu⟩
  obtain_dep ⟨r,hr,rp,rq⟩ := gen.directed p q hp hq
  obtain_dep ⟨v,hv,y,ny⟩ := packet_pos_levels Z hw free pos (gen.proper r hr).1 n hn
  have vp := ((pos.2.2.2.1 r p).mp rp).2.2 v hv
  have vq := ((pos.2.2.2.1 r q).mp rq).2.2 v hv
  obtain_dep ⟨l,hl,fv⟩ := (space v).mp (qtree.1 v vq)
  have nl := fv.input_mem_of_pairMember ny
  have uv := packet_prefix_subset Z hw hm hl nm nl fs fv rest (or_comm.mp (comp v vq))
  have up := (packet_pos_tree Z pos (gen.proper p hp).1).2 v vp u us uv
  refine ⟨e u,(full p _).mpr ⟨u,up,rfl⟩,?_⟩
  exact packet_image_restriction Z nz hw e inj full fn law hq hm nm fs rest
    (fun i a ia => packet_node_fixes Z space qtree hs comp ia)

end Formalizations.MeetingMADNegativeInner