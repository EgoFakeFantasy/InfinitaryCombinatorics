import Formalizations.MeetingMADNegativeInner.NativeGridOrder

namespace Formalizations.MeetingMADNegativeInner
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal InfinitaryCombinatorics.CountableSupport
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => pairing Z
local_alias "kp" => ZF.modelsKP zf
variable {w K W F : M.Domain}

/-- Exact row-first order law of a physical flattening. -/
def GridOrderLaw (F : M.Domain) : Prop :=
  ∀ p q i a j b x y, KPair_d M p i a → KPair_d M q j b →
    Entry_d M p x F → Entry_d M q y F →
      (M.mem x y ↔ M.mem i j ∨ (i = j ∧ M.mem a b))

variable (M : Structure.{u}) in
set_predicate GridImage_d / gridImage_m (F X Y) in M :=
  ⟪∀ y, y ∈ Y ↔ ∃ p ∈ X, entry_sat_l(p,y,F)⟫

theorem grid_image_exists {X : M.Domain} (map : M.IsSetFunctionFromTo pairs F W w) :
    ∃ Y, GridImage_d M F X Y := by
  obtainₛ Y,law := ⟪y ∈ w | ∃ p ∈ X, entry_sat_l(p,y,F)⟫
  exact ⟨Y,fun y => ⟨fun hy => ((law y).mp hy).2,fun ⟨p,hp,py⟩ =>
    (law y).mpr ⟨map.output_mem_of_pairMember py,p,hp,py⟩⟩⟩

theorem grid_image_equinumerous {X Y : M.Domain}
    (bij : M.IsSetBijectionFromTo pairs F W w) (sub : M.MemberSubset X W)
    (im : GridImage_d M F X Y) : M.Equinumerous pairs X Y := by
  obtainₛ G,fn,law := ⟪p ∈ X ↦ y ∈ Y | entry_sat_l(p,y,F)⟫ using pairs
  case total => intro p hp; exact (bij.1.1.2.2 p (sub p hp)).imp (fun _ h => h.2)
  case unique => intro p _ x y px py; exact bij.1.1.1.2 p x y px py
  case bound => intro p y hp py; exact (im y).mpr ⟨p,hp,py⟩
  exact ⟨G,⟨fn,fun p q y py qy => bij.1.2 p q y ((law p y).mp py).2 ((law q y).mp qy).2⟩,
    fun y hy => by obtain ⟨p,hp,py⟩ := (im y).mp hy; exact ⟨p,hp,(law p y).mpr ⟨hp,py⟩⟩⟩

include Z in
theorem grid_image_preimage_exists {Y : M.Domain} (bij : M.IsSetBijectionFromTo pairs F W w)
    (sub : M.MemberSubset Y w) : ∃ X, M.MemberSubset X W ∧ GridImage_d M F X Y := by
  obtainₛ X,law := ⟪p ∈ W | ∃ y ∈ Y, entry_sat_l(p,y,F)⟫
  refine ⟨X,fun p hp => ((law p).mp hp).1,fun y => ⟨?_,?_⟩⟩
  · intro hy
    obtain ⟨p,hp,py⟩ := bij.2 y (sub y hy)
    exact ⟨p,(law p).mpr ⟨hp,y,hy,py⟩,py⟩
  · rintro ⟨p,hp,py⟩
    obtain ⟨_,x,hx,px⟩ := (law p).mp hp
    exact bij.1.1.1.2 p x y px py ▸ hx

/-- Every previous complete row injects into the actual physical cutoff.
Here `p` is the unique point whose flattened index is the cutoff itself. -/
theorem grid_flat_previous_row_bound {n a p k t P : M.Domain}
    (hw : M.IsOmega w) (grid : DyadicGrid_d pairs w K W)
    (bij : M.IsSetBijectionFromTo pairs F W w) (order : GridOrderLaw F)
    (pa : KPair_d M p n a) (pk : Entry_d M p k F)
    (tn : M.mem t n) (pow : M.IsPowerSetOf P t) : M.CardinalLessOrEqual pairs P k := by
  obtain ⟨n',a',hn,ha,pa'⟩ := dyadic_grid_point_bound Z w hw grid.1 grid.2.2 p
    (bij.1.1.input_mem_of_pairMember pk)
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M pa pa'
  have tw := (hw.isOrdinal kp).transitive n hn t tn
  obtain ⟨l,_,tl⟩ := grid.1.2.2 t tw
  obtain ⟨Q,powQ,card⟩ := grid.2.1 t l tl
  have PQ := Z.1.eq_of_same_members P Q (fun x => (pow x).trans (powQ x).symm)
  subst Q
  obtainₛ G,fn,law := ⟪b ∈ l ↦ x ∈ k | ∃ q, kpair_sat_l(q,t,b) ∧ entry_sat_l(q,x,F)⟫ using pairs
  case total =>
    intro b hb
    obtain ⟨q,qb⟩ := pairs.total t b
    have qw := (grid.2.2 q).mpr ⟨t,tw,l,b,tl,hb,qb⟩
    obtain ⟨x,_,qx⟩ := bij.1.1.2.2 q qw
    exact ⟨x,q,qb,qx⟩
  case unique =>
    rintro b hb x y ⟨q,qb,qx⟩ ⟨r,rb,ry⟩
    have eq := kpair_unique_l M Z.1 qb rb
    subst r
    exact bij.1.1.1.2 q x y qx ry
  case bound =>
    rintro b x hb ⟨q,qb,qx⟩
    exact (order q p t b n a x k qb pa qx pk).mpr (.inl tn)
  have lk : M.CardinalLessOrEqual pairs l k := by
    refine ⟨G,fn,fun b c x bx cx => ?_⟩
    obtain ⟨q,qb,qx⟩ := ((law b x).mp bx).2
    obtain ⟨r,rc,rx⟩ := ((law c x).mp cx).2
    have eq := bij.1.2 q r x qx rx
    subst r
    exact (kpair_injective_l M qb rc).2
  obtain ⟨H,hH⟩ := card.2.symm zf pairs
  exact CantorMass.trans Z ⟨H,hH.1⟩ lk

/-- A literal physical threshold after which the row index lies strictly
after a chosen natural a. This avoids any nonstandard arithmetic
assumption about a global explicit interval formula. -/
theorem grid_flat_row_threshold {a : M.Domain} (hw : M.IsOmega w) (aw : M.mem a w)
    (grid : DyadicGrid_d pairs w K W) (bij : M.IsSetBijectionFromTo pairs F W w)
    (order : GridOrderLaw F) :
    ∃ b, M.mem b w ∧ ∀ k p n c, M.mem b k → KPair_d M p n c → Entry_d M p k F → M.mem a n := by
  obtain ⟨s,ss,sw⟩ := hw.1.2 a aw
  obtain ⟨l,_,sl⟩ := grid.1.2.2 s sw
  obtain ⟨l',_,arity,z,zl⟩ := dyadic_arity_exists Z hw sw
  have eq := dyadic_arity_unique Z (grid.2.1 s l sl) arity
  subst l'
  obtain ⟨q,qz⟩ := pairs.total s z
  have qw := (grid.2.2 q).mpr ⟨s,sw,l,z,sl,zl,qz⟩
  obtain ⟨b,bw,qb⟩ := bij.1.1.2.2 q qw
  refine ⟨b,bw,fun k p n c bk pc pk => ?_⟩
  rcases (order q p s z n c b k qz pc qb pk).mp bk with sn | ⟨eq,_⟩
  · have kw := bij.1.1.output_mem_of_pairMember pk
    obtain ⟨i,d,iw,dw,pd⟩ := dyadic_grid_point_bound Z w hw grid.1 grid.2.2 p
      (bij.1.1.input_mem_of_pairMember pk)
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pc pd
    exact ((hw.isOrdinal kp).mem iw).transitive s sn a ss.predecessor_mem
  · exact eq ▸ ss.predecessor_mem

/-- The physical successor of a grid point's index is bounded by the
powerset of the successor of its row: all points up to and including
this one lie in that finite complete grid prefix. -/
theorem grid_flat_through_row_upper {n a p x k l P : M.Domain}
    (hw : M.IsOmega w) (grid : DyadicGrid_d pairs w K W)
    (bij : M.IsSetBijectionFromTo pairs F W w) (order : GridOrderLaw F)
    (pa : KPair_d M p n a) (px : Entry_d M p x F)
    (ks : M.SuccessorOf k x) (ls : M.SuccessorOf l n)
    (pow : M.IsPowerSetOf P l) : M.CardinalLessOrEqual pairs k P := by
  obtain ⟨n',a',nw,aw,pa'⟩ := dyadic_grid_point_bound Z w hw grid.1 grid.2.2 p
    (bij.1.1.input_mem_of_pairMember px)
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M pa pa'
  have xw := bij.1.1.output_mem_of_pairMember px
  obtain ⟨k',ks',k'w⟩ := hw.1.2 x xw
  have kw := Structure.SuccessorOf.eq Z.1 ks' ks ▸ k'w
  obtain ⟨l',ls',l'w⟩ := hw.1.2 n nw
  have lw := Structure.SuccessorOf.eq Z.1 ls' ls ▸ l'w
  obtain ⟨B,bW,im⟩ := grid_image_preimage_exists Z bij ((hw.isOrdinal kp).transitive.memberSubset kw)
  obtain ⟨T,hT⟩ := grid_prefix_exists Z W l
  have sub : M.MemberSubset B T := by
    intro q hq
    obtain ⟨y,_,qy⟩ := bij.1.1.2.2 q (bW q hq)
    have yk := (im y).mpr ⟨q,hq,qy⟩
    obtain ⟨i,b,iw,bw,qb⟩ := dyadic_grid_point_bound Z w hw grid.1 grid.2.2 q (bW q hq)
    rcases (ks y).mp yk with yx | eq
    · rcases (order q p i b n a y x qb pa qy px).mp yx with lt | ⟨eq,_⟩
      · exact (hT q).mpr ⟨bW q hq,i,(ls i).mpr (.inl lt),b,qb⟩
      · exact (hT q).mpr ⟨bW q hq,i,(ls i).mpr (.inr (eq ▸ fun _ => Iff.rfl)),b,qb⟩
    · have e := Z.1.eq_of_same_members y x eq
      subst y
      have qp := bij.1.2 q p x qy px
      subst q
      exact (hT p).mpr ⟨bW p hq,n,ls.predecessor_mem,a,pa⟩
  obtain ⟨G,hG⟩ := (grid_image_equinumerous Z bij bW im).symm zf pairs
  exact CantorMass.trans Z ⟨G,hG.1⟩
    (CantorMass.trans Z (CantorMass.inc Z sub) (grid_prefix_le_power Z hw lw grid hT pow))

#print axioms grid_image_equinumerous
#print axioms grid_flat_previous_row_bound
#print axioms grid_flat_row_threshold
#print axioms grid_flat_through_row_upper
end Formalizations.MeetingMADNegativeInner
