import Formalizations.MeetingMADNegativeInner.NativeGridPrefixes
import YesMetaZFC.SetTheory.Ord.OrderType

/-! Flatten the actual dyadic grid into the physical natural numbers by
its literal row-first lexicographic order. No host-level arithmetic on
model naturals is used. -/
namespace Formalizations.MeetingMADNegativeInner
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal InfinitaryCombinatorics.CountableSupport
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => pairing Z
local_alias "kp" => ZF.modelsKP zf
variable {w K W : M.Domain}

variable (M : Structure.{u}) in
set_predicate GridLex_d / gridLex_m (p q) in M :=
  ⟪∃ i a j b, kpair_sat_l(p,i,a) ∧ kpair_sat_l(q,j,b) ∧
    (i ∈ j ∨ (i = j ∧ a ∈ b))⟫

include Z in
theorem grid_lex_read {p q i a j b : M.Domain} (pa : KPair_d M p i a)
    (qb : KPair_d M q j b) : GridLex_d M p q ↔ M.mem i j ∨ (i = j ∧ M.mem a b) := by
  constructor
  · rintro ⟨i',a',j',b',pa',qb',h⟩
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pa pa'
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M qb qb'
    exact h.elim Or.inl (fun h => Or.inr ⟨Z.1.eq_of_same_members i j h.1,h.2⟩)
  · intro h
    exact ⟨i,a,j,b,pa,qb,h.elim Or.inl (fun h => .inr ⟨h.1 ▸ fun _ => Iff.rfl,h.2⟩)⟩

/-- Actual rows are ordered by their first coordinate and then by the
finite ordinal position. The relation is a set-coded wellorder. -/
theorem grid_lex_wellorder (hw : M.IsOmega w) (grid : DyadicGrid_d pairs w K W) :
    ∃ R, M.IsSetCodedWellOrder pairs R W ∧
      ∀ p q, M.PairMember pairs p q R ↔ M.mem p W ∧ M.mem q W ∧ GridLex_d M p q := by
  letₛ R := ⟪p, q ∈ W | gridLex_sat_l(p,q)⟫ using pairs with rel, edge
  have coords p hp := dyadic_grid_point_bound Z w hw grid.1 grid.2.2 p hp
  let ow := hw.isOrdinal kp
  have mk {p q i a j b} (pw : M.mem p W) (qw : M.mem q W)
      (pa : KPair_d M p i a) (qb : KPair_d M q j b)
      (h : M.mem i j ∨ (i = j ∧ M.mem a b)) : M.PairMember pairs p q R :=
    (edge p q).mpr ⟨pw,qw,(grid_lex_read Z pa qb).mpr h⟩
  refine ⟨R,⟨⟨rel.1,⟨fun p hp pp => ?_,fun p hp q hq r hr pq qr => ?_⟩,
    fun p hp q hq => ?_⟩,fun X sub ne => ?_⟩,edge⟩
  · obtain ⟨i,a,hi,ha,pa⟩ := coords p hp
    rcases (grid_lex_read Z pa pa).mp ((edge p p).mp pp).2.2 with ii | aa
    · exact KP.mem_irrefl_d kp i ii
    · exact KP.mem_irrefl_d kp a aa.2
  · obtain ⟨i,a,hi,ha,pa⟩ := coords p hp
    obtain ⟨j,b,hj,hb,qb⟩ := coords q hq
    obtain ⟨k,c,hk,hc,rc⟩ := coords r hr
    have h := (grid_lex_read Z pa qb).mp ((edge p q).mp pq).2.2
    have h' := (grid_lex_read Z qb rc).mp ((edge q r).mp qr).2.2
    apply mk hp hr pa rc
    rcases h with ij | ⟨rfl,ab⟩ <;> rcases h' with jk | ⟨rfl,bc⟩
    · exact .inl ((ow.mem hk).transitive j jk i ij)
    · exact .inl ij
    · exact .inl jk
    · exact .inr ⟨rfl,(ow.mem hc).transitive b bc a ab⟩
  · obtain ⟨i,a,hi,ha,pa⟩ := coords p hp
    obtain ⟨j,b,hj,hb,qb⟩ := coords q hq
    rcases ow.compare_eq_l Z.1 hi hj with rfl | ij | ji
    · rcases ow.compare_eq_l Z.1 ha hb with rfl | ab | ba
      · exact .inl ((kpair_unique_l M Z.1 pa qb) ▸ fun _ => Iff.rfl)
      · exact .inr (.inl (mk hp hq pa qb (.inr ⟨rfl,ab⟩)))
      · exact .inr (.inr (mk hq hp qb pa (.inr ⟨rfl,ba⟩)))
    · exact .inr (.inl (mk hp hq pa qb (.inl ij)))
    · exact .inr (.inr (mk hq hp qb pa (.inl ji)))
  · obtain ⟨p,hp⟩ := ne
    obtain ⟨i,a,hi,ha,pa⟩ := coords p (sub p hp)
    obtainₛ S,hS := ⟪j ∈ w | ∃ q ∈ X, ∃ b, kpair_sat_l(q,j,b)⟫
    obtain ⟨j,jS,least⟩ := ow.wellOrder.least S (fun x hx => ((hS x).mp hx).1)
      ⟨i,(hS i).mpr ⟨hi,p,hp,a,pa⟩⟩
    obtain ⟨hj,q,hq,b,qb⟩ := (hS j).mp jS
    obtain ⟨j',b',hj',hb',qb'⟩ := coords q (sub q hq)
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M qb qb'
    obtainₛ T,hT := ⟪c ∈ w | ∃ r ∈ X, kpair_sat_l(r,j,c)⟫
    obtain ⟨c,cT,least'⟩ := ow.wellOrder.least T (fun x hx => ((hT x).mp hx).1)
      ⟨b,(hT b).mpr ⟨hb',q,hq,qb⟩⟩
    obtain ⟨hc,r,hr,rc⟩ := (hT c).mp cT
    refine ⟨r,hr,fun v hv => ?_⟩
    obtain ⟨l,d,hl,hd,vd⟩ := coords v (sub v hv)
    rcases least l ((hS l).mpr ⟨hl,v,hv,d,vd⟩) with eq | lt
    · have eq' := Z.1.eq_of_same_members j l eq
      subst l
      rcases least' d ((hT d).mpr ⟨hd,v,hv,vd⟩) with eq | lt
      · have eq' := Z.1.eq_of_same_members c d eq
        subst d
        exact .inl ((kpair_unique_l M Z.1 rc vd) ▸ fun _ => Iff.rfl)
      · exact .inr (mk (sub r hr) (sub v hv) rc vd (.inr ⟨rfl,lt⟩))
    · exact .inr (mk (sub r hr) (sub v hv) rc vd (.inl lt))

/-- The actual lex order collapses to omega, not just an ordinal of
countable cardinality: every strict initial segment is finite. -/
theorem grid_flatten (hw : M.IsOmega w) (grid : DyadicGrid_d pairs w K W) :
    ∃ F, M.IsSetBijectionFromTo pairs F W w ∧
      ∀ p q i a j b x y, KPair_d M p i a → KPair_d M q j b →
        Entry_d M p x F → Entry_d M q y F →
          (M.mem x y ↔ M.mem i j ∨ (i = j ∧ M.mem a b)) := by
  obtain ⟨R,well,edge⟩ := grid_lex_wellorder Z hw grid
  obtain ⟨γ,type,_⟩ := ZF.wellOrderType_existsUnique zf pairs well
  have og := type.isOrdinal zf pairs well
  have eqn := type.equinumerous zf pairs well
  obtain ⟨F,collapse,range⟩ := type
  have bij : M.IsSetBijectionFromTo pairs F W γ := by
    refine ⟨⟨⟨collapse.1,collapse.2.1,fun p hp => ?_⟩,
      collapse.isSetInjective zf pairs well⟩,fun a ha => ?_⟩
    obtain ⟨a,pa⟩ := (collapse.2.1 p).mp hp
    exact ⟨a,(range a).mpr ⟨p,pa⟩,pa⟩
    obtain ⟨p,pa⟩ := (range a).mp ha
    exact ⟨p,(collapse.2.1 p).mpr ⟨a,pa⟩,pa⟩
  have law {p q x y} (px : Entry_d M p x F) (qy : Entry_d M q y F) :
      M.mem x y ↔ GridLex_d M p q :=
    (collapse.relation_iff_mem zf pairs well px qy).symm.trans
      ⟨fun h => ((edge p q).mp h).2.2,fun h => (edge p q).mpr
        ⟨bij.1.1.input_mem_of_pairMember px,bij.1.1.input_mem_of_pairMember qy,h⟩⟩
  have small (a : M.Domain) (ha : M.mem a γ) : M.mem a w := by
    obtain ⟨p,pW,pa⟩ := bij.2 a ha
    obtain ⟨i,b,hi,hb,pb⟩ := dyadic_grid_point_bound Z w hw grid.1 grid.2.2 p pW
    obtain ⟨j,js,hj⟩ := hw.1.2 i hi
    obtain ⟨P,pre⟩ := grid_prefix_exists Z W j
    obtainₛ B,hB := ⟪q ∈ W | ∃ y ∈ a, entry_sat_l(q,y,F)⟫
    have BP : M.MemberSubset B P := by
      intro q hq
      obtain ⟨qw,y,ya,qy⟩ := (hB q).mp hq
      obtain ⟨l,c,hl,hc,qc⟩ := dyadic_grid_point_bound Z w hw grid.1 grid.2.2 q qw
      rcases (grid_lex_read Z qc pb).mp ((law qy pa).mp ya) with li | ⟨eq,cb⟩
      · exact (pre q).mpr ⟨qw,l,(js l).mpr (.inl li),c,qc⟩
      · exact (pre q).mpr ⟨qw,l,(js l).mpr (.inr (eq ▸ fun _ => Iff.rfl)),c,qc⟩
    obtainₛ H,hH,hLaw := ⟪y ∈ a ↦ q ∈ B | entry_sat_l(q,y,F)⟫ using pairs
    case total => intro y hy; exact bij.2 y (og.transitive a ha y hy) |>.imp (fun _ h => h.2)
    case unique => intro y _ q r hq hr; exact bij.1.2 q r y hq hr
    case bound => intro y q hy qy; exact (hB q).mpr ⟨bij.1.1.input_mem_of_pairMember qy,y,hy,qy⟩
    have aB : M.CardinalLessOrEqual pairs a B := ⟨H,hH,fun y z q yq zq =>
      bij.1.1.1.2 q y z ((hLaw y q).mp yq).2 ((hLaw z q).mp zq).2⟩
    obtain ⟨k,hk,hP⟩ := grid_prefix_finite Z hw hj grid pre
    have aK := CantorMass.trans Z aB (CantorMass.trans Z (CantorMass.inc Z BP) hP)
    rcases KP.ordinal_trichotomy_l kp (og.mem ha) (hw.isOrdinal kp) with eq | lt | gt
    · exact (ZF.omega_not_le_finite_l pairs zf hw k hk (eq ▸ aK)).elim
    · exact lt
    · exact (ZF.omega_not_le_finite_l pairs zf hw k hk
        (CantorMass.trans Z (CantorMass.inc Z ((og.mem ha).transitive.memberSubset gt)) aK)).elim
  have eg : γ = w := by
    rcases KP.ordinal_trichotomy_l kp og (hw.isOrdinal kp) with eq | lt | gt
    · exact eq
    · have wγ := (dyadic_grid_countably_infinite Z hw grid).trans zf pairs ⟨F,bij⟩
      obtain ⟨G,hG⟩ := wγ
      exact (ZF.omega_not_le_finite_l pairs zf hw γ lt ⟨G,hG.1⟩).elim
    · exact (KP.mem_irrefl_d kp w (small w gt)).elim
  subst γ
  exact ⟨F,bij,fun p q i a j b x y pa qb px qy => (law px qy).trans (grid_lex_read Z pa qb)⟩

#print axioms grid_lex_wellorder
#print axioms grid_flatten
end Formalizations.MeetingMADNegativeInner
