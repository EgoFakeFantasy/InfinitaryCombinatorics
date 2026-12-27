import Formalizations.MeetingMADNegativeInner.RichColor

namespace Formalizations.MeetingMADNegativeInner

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport

universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

/-- Glue the two actual graphs on disjoint internal domains and ranges.
This cardinal calculation is valid even at a nonstandard finite arity. -/
theoremₛ equinumerous_disjoint_union {D E X Y P Q : M.Domain}
    (hX : M.Equinumerous pairs D P) (hY : M.Equinumerous pairs E Q)
    (src : ∀ x, M.mem x X ↔ M.mem x D ∨ M.mem x E)
    (tgt : ∀ x, M.mem x Y ↔ M.mem x P ∨ M.mem x Q)
    (dsrc : ∀ x, M.mem x D → ¬ M.mem x E)
    (dtgt : ∀ x, M.mem x P → ¬ M.mem x Q) :
    M.Equinumerous pairs X Y := by
  obtain_dep ⟨F,hF⟩ := hX
  obtain_dep ⟨G,hG⟩ := hY
  obtain_dep ⟨H,law⟩ := KP.exists_unionOfTwo kp F G
  have pairH x y : M.PairMember pairs x y H ↔
      M.PairMember pairs x y F ∨ M.PairMember pairs x y G := by
    constructor
    · rintro ⟨p,code,hp⟩
      exact ((law p).mp hp).elim (fun h => .inl ⟨p,code,h⟩) (fun h => .inr ⟨p,code,h⟩)
    · rintro (⟨p,code,hp⟩ | ⟨p,code,hp⟩)
      · exact ⟨p,code,(law p).mpr (.inl hp)⟩
      · exact ⟨p,code,(law p).mpr (.inr hp)⟩
  have relH : M.IsSetRelation pairs H := by
    intro p hp
    exact ((law p).mp hp).elim (hF.1.1.1.1 p) (hG.1.1.1.1 p)
  have singleH : ∀ x y z, M.PairMember pairs x y H → M.PairMember pairs x z H → y = z := by
    intro x y z hy hz
    rcases (pairH x y).mp hy with hf | hg <;> rcases (pairH x z).mp hz with hf' | hg'
    · exact hF.1.1.1.2 x y z hf hf'
    · exact (dsrc x (hF.1.1.input_mem_of_pairMember hf) (hG.1.1.input_mem_of_pairMember hg')).elim
    · exact (dsrc x (hF.1.1.input_mem_of_pairMember hf') (hG.1.1.input_mem_of_pairMember hg)).elim
    · exact hG.1.1.1.2 x y z hg hg'
  have domH : M.IsDomainOf pairs X H := by
    intro x
    constructor
    · intro hx
      rcases (src x).mp hx with hd | he
      · obtain_dep ⟨y,_,hy⟩ := hF.1.1.2.2 x hd
        exact ⟨y,(pairH x y).mpr (.inl hy)⟩
      · obtain_dep ⟨y,_,hy⟩ := hG.1.1.2.2 x he
        exact ⟨y,(pairH x y).mpr (.inr hy)⟩
    · rintro ⟨y,hy⟩
      exact (src x).mpr (((pairH x y).mp hy).elim
        (fun h => .inl (hF.1.1.input_mem_of_pairMember h))
        (fun h => .inr (hG.1.1.input_mem_of_pairMember h)))
  have totalH : ∀ x, M.mem x X → ∃ y, M.mem y Y ∧ M.PairMember pairs x y H := by
    intro x hx
    rcases (src x).mp hx with hd | he
    · obtain_dep ⟨y,hy,edge⟩ := hF.1.1.2.2 x hd
      exact ⟨y,(tgt y).mpr (.inl hy),(pairH x y).mpr (.inl edge)⟩
    · obtain_dep ⟨y,hy,edge⟩ := hG.1.1.2.2 x he
      exact ⟨y,(tgt y).mpr (.inr hy),(pairH x y).mpr (.inr edge)⟩
  have injH : M.IsSetInjective pairs H := by
    intro x y z hx hy
    rcases (pairH x z).mp hx with hf | hg <;> rcases (pairH y z).mp hy with hf' | hg'
    · exact hF.1.2 x y z hf hf'
    · exact (dtgt z (hF.1.1.output_mem_of_pairMember hf) (hG.1.1.output_mem_of_pairMember hg')).elim
    · exact (dtgt z (hF.1.1.output_mem_of_pairMember hf') (hG.1.1.output_mem_of_pairMember hg)).elim
    · exact hG.1.2 x y z hg hg'
  have surH : M.IsSetSurjectiveOnto pairs H X Y := by
    intro y hy
    rcases (tgt y).mp hy with hp | hq
    · obtain_dep ⟨x,hx,hxy⟩ := hF.2 y hp
      exact ⟨x,(src x).mpr (.inl hx),(pairH x y).mpr (.inl hxy)⟩
    · obtain_dep ⟨x,hx,hxy⟩ := hG.2 y hq
      exact ⟨x,(src x).mpr (.inr hx),(pairH x y).mpr (.inr hxy)⟩
  exact ⟨H,⟨⟨⟨⟨relH,singleH⟩,domH,totalH⟩,injH⟩,surH⟩⟩

/-- Explicit witness interface used by the tree/poison construction. -/
structure RichData (I : kpair_convention_l.Interpretation M)
    (w A U k r S T Y F : M.Domain) : Prop where
  hk : M.mem k w
  hr : M.mem r k
  tail : ∀ z, M.mem z T ↔ M.mem z k ∧ ¬ M.mem z r
  large : M.mem Y U
  ynat : M.MemberSubset Y w
  old : M.MemberSubset F A
  finite : Finite_d I w F
  disjoint : ∀ x, M.mem x Y → ∀ a, M.mem a F → ¬ M.mem x a
  lift : ∀ p, M.MemberSubset p Y → M.Equinumerous I T p →
    ∃ Q, M.mem Q S ∧ M.MemberSubset Q w ∧ M.Equinumerous I k Q ∧
      M.MemberSubset p Q ∧ ∀ x, M.mem x Q → M.mem x p ∨ ∃ a, M.mem a F ∧ M.mem x a

theorem richAt_data {w A U k r S : M.Domain} :
    RichAt_d pairs w A U k r S ↔ ∃ T Y F, RichData pairs w A U k r S T Y F := by
  constructor
  · rintro ⟨hk,hr,T,hT,Y,hYU,hY,F,hFA,hfin,hdis,hpack⟩
    exact ⟨T,Y,F,⟨hk,hr,hT,hYU,hY,hFA,hfin,hdis,hpack⟩⟩
  · rintro ⟨T,Y,F,d⟩
    exact ⟨d.hk,d.hr,T,d.tail,Y,d.large,d.ynat,F,d.old,d.finite,d.disjoint,d.lift⟩

/-- Native anchor insertion, with exact finite arity accounting by
the literal ordinal decomposition (k\r)=(s\r) disjoint-union (k\s).
The new row is a literal subrow of the old one; every new packet
contains all specified anchors C, covered by the chosen old actor a. -/
theoremₛ rich_insert_anchors {w A U k r S T Y F s a C E V : M.Domain}
    (hw : M.IsOmega w) (d : RichData pairs w A U k r S T Y F)
    (hs : M.mem s k) (hrs : M.MemberSubset r s) (ha : M.mem a A)
    (hE : ∀ x, M.mem x E ↔ M.mem x s ∧ ¬ M.mem x r)
    (hC : M.Equinumerous pairs E C)
    (hCY : M.MemberSubset C Y) (hCa : M.MemberSubset C a)
    (hVU : M.mem V U) (hVY : M.MemberSubset V Y)
    (hVa : ∀ x, M.mem x V → ¬ M.mem x a) :
    ∃ S', (∀ Q, M.mem Q S' ↔ M.mem Q S ∧ M.MemberSubset C Q) ∧
      RichAt_d pairs w A U k s S' := by
  obtainₛ T',tail' := ⟪x ∈ k | x ∉ s⟫
  obtainₛ F',ins := ⟪F ∪ {a}⟫
  obtainₛ S',rows := ⟪Q ∈ S | C ⊆ Q⟫
  have hFs : M.MemberSubset F' A := fun x hx =>
    ((ins x).mp hx).elim (d.old x) (fun e => e ▸ ha)
  have hFfin := ZF.finite_insert_l pairs zf hw (a := a) d.finite ins
  have hVdis : ∀ x, M.mem x V → ∀ b, M.mem b F' → ¬ M.mem x b := by
    intro x hx b hb
    rcases (ins b).mp hb with old | be
    · exact d.disjoint x (hVY x hx) b old
    · exact fun h => hVa x hx (be ▸ h)
  have hsk : M.MemberSubset s k := ((hw.isOrdinal kp).mem d.hk).transitive s hs
  have splitT : ∀ x, M.mem x T ↔ M.mem x E ∨ M.mem x T' := by
    intro x
    constructor
    · intro hx
      obtain ⟨hk,hr⟩ := (d.tail x).mp hx
      by_cases hxs : M.mem x s
      · exact Or.inl ((hE x).mpr ⟨hxs,hr⟩)
      · exact Or.inr ((tail' x).mpr ⟨hk,hxs⟩)
    · rintro (he | ht)
      · obtain ⟨hxs,hxr⟩ := (hE x).mp he
        exact (d.tail x).mpr ⟨hsk x hxs,hxr⟩
      · obtain ⟨hxk,hxs⟩ := (tail' x).mp ht
        exact (d.tail x).mpr ⟨hxk,fun hr => hxs (hrs x hr)⟩
  have disT : ∀ x, M.mem x E → ¬ M.mem x T' := fun x hx ht =>
    ((tail' x).mp ht).2 ((hE x).mp hx).1
  refine ⟨S',rows,d.hk,hs,T',tail',V,hVU,fun x hx => d.ynat x (hVY x hx),
    F',hFs,hFfin,hVdis,?_⟩
  intro p hp hsize
  obtain_dep ⟨L,union⟩ := KP.exists_unionOfTwo kp C p
  have hCp : ∀ x, M.mem x C → ¬ M.mem x p := fun x hx hx' =>
    hVa x (hp x hx') (hCa x hx)
  have hsizeL : M.Equinumerous pairs T L :=
    equinumerous_disjoint_union Z hC hsize splitT union disT hCp
  have hLY : M.MemberSubset L Y := fun x hx =>
    ((union x).mp hx).elim (hCY x) (fun h => hVY x (hp x h))
  obtain_dep ⟨Q,hQ,hQw,hQsize,hLQ,hbound⟩ := d.lift L hLY hsizeL
  have hCQ : M.MemberSubset C Q := fun x hx => hLQ x ((union x).mpr (.inl hx))
  have hpQ : M.MemberSubset p Q := fun x hx => hLQ x ((union x).mpr (.inr hx))
  refine ⟨Q,(rows Q).mpr ⟨hQ,hCQ⟩,hQw,hQsize,hpQ,?_⟩
  intro x hx
  rcases hbound x hx with hL | ⟨b,hb,hxb⟩
  · rcases (union x).mp hL with hCx | hpx
    · exact Or.inr ⟨a,(ins a).mpr (.inr rfl),hCa x hCx⟩
    · exact Or.inl hpx
  · exact Or.inr ⟨b,(ins b).mpr (.inl hb),hxb⟩

end Formalizations.MeetingMADNegativeInner

