import Formalizations.MeetingMADNegativeInner.NativeActorUniform
import Formalizations.MeetingMADNegativeInner.NativePacketGridOrdered
import Formalizations.MeetingMADNegativeInner.DyadicRowSplit
import Formalizations.MeetingMADNegativeInner.DyadicKatetovSentence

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

variable {w A U K D S T t a : M.Domain}

/-- For a checked condition and a genuinely new branch, an actual
successor step at each internal index is represented by a ground
node and its ground finite extension. -/
theorem packet_checked_append {N : Structure.{u}} (nz : N.Models ZFC)
    (hw : M.IsOmega w) (space : Fseq_space_d pairs w D S)
    (tree : Tree_d (M := M) S T)
    (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {g : N.Domain} (branch : PacketBranch_d (pairing nz) (e w) (e D) (e T) g)
    {n x p : M.Domain} (hn : M.mem n w) (fx : M.IsSetFunctionFromTo pairs x n D)
    (rest : N.IsRestrictionOf (pairing nz) (e x) g (e n))
    (np : Entry_d N (e n) (e p) g) (pd : M.mem p D) :
    ∃ y, M.mem y T ∧ Fseq_end_d pairs w y x p := by
  obtain_dep ⟨j,v,hj,fv,ext⟩ := ZF.fseq_end_exists_l pairs zf hw hn fx pd
  obtain_dep ⟨y,hy,fy,resty⟩ := packet_checked_prefix Z nz hw space tree e inj full branch hj
  have edge := image_entry_iff_l e inj full (KP.exists_pair kp) nz.1
  have mem {x y} : N.mem (e x) (e y) ↔ M.mem x y := image_member_l e inj full
  have vy : M.MemberSubset v y := by
    intro q hq
    obtain_dep ⟨i,b,code⟩ := fv.1.1 q hq
    have ib : Entry_d M i b v := ⟨q,code,hq⟩
    have ig : Entry_d N (e i) (e b) g := by
      rcases (Fseq_end_d.entries_l pairs Z.1 ext fx.2.1 i b).mp ib with old | ⟨rfl,rfl⟩
      · exact ((rest.2 (e i) (e b)).mp ((edge i b x).mp old)).2
      · exact np
    have iy : Entry_d M i b y := (edge i b y).mpr ((resty.2 (e i) (e b)).mpr
      ⟨mem.mpr (fv.input_mem_of_pairMember ib),ig⟩)
    obtain_dep ⟨q',code',hq'⟩ := iy
    exact ((pairs).unique code code').symm ▸ hq'
  have eq := Z.1.eq_of_same_members v y (fun q => ⟨vy q,packet_same_domain_sub Z fv fy vy q⟩)
  exact ⟨y,hy,eq ▸ ext⟩

/-- The overlap bound of this specific checked condition is read in
the new model. Cardinal certificates are transported by their
actual checked injections. -/
theorem packet_checked_actor_overlap {N : Structure.{u}} (nz : N.Models ZFC)
    (hw : M.IsOmega w) (space : Fseq_space_d pairs w D S)
    (tree : BudgetTree_d pairs w A U K D S T t)
    (bound : ActorTreeBound_d pairs w A U K D T t a)
    {L l : M.Domain} (table : PacketRankTable_d pairs w A U K D T t L)
    (hl : M.mem l w) (ft : M.IsSetFunctionFromTo pairs t l D)
    (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {g f : N.Domain} (branch : PacketBranch_d (pairing nz) (e w) (e D) (e T) g)
    (map : PacketBranchRankMap_d (pairing nz) (e w) (e T) (e L) g f)
    {n p r : N.Domain} (hn : N.mem n (e w)) (late : ¬N.mem n (e l))
    (np : Entry_d N n p g) (nr : Entry_d N n r f) :
    ActorOverlapBound_d (pairing nz) p (e a) r := by
  obtain ⟨n₀,hn₀,rfl⟩ := (full w n).mp hn
  obtain ⟨p₀,hp₀,rfl⟩ := (full D p).mp (branch.1.output_mem_of_pairMember np)
  obtain ⟨r₀,hr₀,rfl⟩ := (full w r).mp (map.1.output_mem_of_pairMember nr)
  have edge := image_entry_iff_l e inj full (KP.exists_pair kp) nz.1
  have mem {x y} : N.mem (e x) (e y) ↔ M.mem x y := image_member_l e inj full
  have nl : ¬M.mem n₀ l := fun h => late (mem.mpr h)
  have ln : M.MemberSubset l n₀ := by
    rcases (hw.isOrdinal kp).compare_eq_l Z.1 hl hn₀ with eq | lt | gt
    · exact eq ▸ (fun _ h => h)
    · exact ((hw.isOrdinal kp).mem hn₀).transitive.memberSubset lt
    · exact (nl gt).elim
  obtain_dep ⟨x,hx,fx,rest⟩ := packet_checked_prefix Z nz hw space tree.1 e inj full branch hn₀
  have tx : M.MemberSubset t x := by
    rcases (tree.2.2.1 x hx).2 with xt | tx
    · have nl' := packet_domain_subset Z fx ft xt
      have eq := Z.1.eq_of_same_members n₀ l (fun i => ⟨nl' i,ln i⟩)
      subst n₀
      exact packet_same_domain_sub Z fx ft xt
    · exact tx
  have xr := (edge x r₀ L).mpr (map.2 (e n₀) hn (e x) (mem.mpr hx) rest (e r₀) nr)
  have rank : PacketRank_d pairs w A U K D T x r₀ :=
    (table.2 x r₀ xr).elim And.right (fun h => (h.1 tx).elim)
  obtain_dep ⟨y,hy,ext⟩ := packet_checked_append Z nz hw space tree.1 e inj full branch hn₀ fx rest np hp₀
  obtain_dep ⟨X,xLaw,cap⟩ := bound x hx tx r₀ rank y hy p₀ ext
  refine ⟨e X,?_ ,?_⟩
  · intro z
    constructor
    · intro hz
      obtain ⟨v,hv,rfl⟩ := (full X z).mp hz
      exact ⟨mem.mpr ((xLaw v).mp hv).1,mem.mpr ((xLaw v).mp hv).2⟩
    · rintro ⟨zp,za⟩
      obtain ⟨v,hv,rfl⟩ := (full p₀ z).mp zp
      exact mem.mpr ((xLaw v).mpr ⟨hv,mem.mp za⟩)
  obtain_dep ⟨h,hh⟩ := cap
  exact ⟨e h,image_injection_l e inj full hh⟩

/-- The ordered grid enumeration receives the ordinary bound on the
physical packet intersection, and transfers it to the index section
of the actual preimage. -/
theoremₛ actor_grid_section_bound {W F Y i k r p h : M.Domain}
    (_grid : DyadicGrid_d pairs w K W)
    (_ik : Entry_d M i k K) (fit : M.IsSetBijectionFromTo pairs h k p)
    (read : ∀ b x q, KPair_d M q i b → (Entry_d M b x h ↔ Entry_d M q x F))
    (pre : DyadicPreimage_d M W F a Y) (hit : ActorOverlapBound_d pairs p a r) :
    ∃ R, DyadicSection_d M Y k i R ∧ M.CardinalLessOrEqual pairs R r := by
  obtain_dep ⟨X,xLaw,cap⟩ := hit
  obtainₛ R,rLaw := ⟪b ∈ k | ∃ q ∈ Y, kpair_sat_l(q,i,b)⟫
  obtainₛ J,jf,law := ⟪b ∈ R ↦ x ∈ X | entry_sat_l(b,x,h)⟫
  case total =>
    intro b hb
    obtain_dep ⟨_,q,qy,pair⟩ := (rLaw b).mp hb
    obtain_dep ⟨_,x,xa,qx⟩ := (pre q).mp qy
    exact ⟨x,(read b x q pair).mpr qx⟩
  case unique =>
    intro b hb x y hx hy
    exact fit.1.1.1.2 b x y hx hy
  case bound =>
    intro b x hb bx
    obtain_dep ⟨_,q,qy,pair⟩ := (rLaw b).mp hb
    obtain_dep ⟨_,y,ya,qy'⟩ := (pre q).mp qy
    have eq := fit.1.1.1.2 b x y bx ((read b y q pair).mpr qy')
    exact (xLaw x).mpr ⟨fit.1.1.output_mem_of_pairMember bx,eq.symm ▸ ya⟩
  have injJ : M.IsSetInjective pairs J := by
    intro b c x bx cx
    exact fit.1.2 b c x ((law b x).mp bx).2 ((law c x).mp cx).2
  exact ⟨R,rLaw,CantorMass.trans Z ⟨J,jf,injJ⟩ cap⟩

#print axioms packet_checked_append
#print axioms packet_checked_actor_overlap
#print axioms actor_grid_section_bound
end Formalizations.MeetingMADNegativeInner
