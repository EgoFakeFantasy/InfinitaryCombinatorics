import InfinitaryCombinatorics.PCF.Stationary
import InfinitaryCombinatorics.Principles.MorassTwo.Projection

/-! # Reflection of proper row widths

Let `S` be a simplified gap-two morass on `M`. For any simplified gap-one
diagram `V` on the same stage order, a club of limit stages have
strictly larger row order type in `V` than at the corresponding rank in
`M`. In particular no diagram that copies all the proper widths of such
a `V` can serve as the lower diagram of `S`.

The two demands at a stage are to
see its rank below the level of rank κ in the projection and to see its
whole point image below one fixed label in the terminal row of `V`.
The argument uses no relation between the two label orders.
-/

noncomputable section
namespace InfinitaryCombinatorics.MorassTwo

open Set Cardinal Ordinal
universe u
variable {A X Y W : Type u} [LinearOrder A] [LinearOrder X] [LinearOrder Y] [LinearOrder W]

namespace Reflection

/-! ## A simultaneous closure point -/

private theorem bound_small {I B : Type u} [LinearOrder I]
    (small : #B < Order.cof I) (f : B → I) : ∃ i, ∀ b, f b < i := by
  have hn : ¬ IsCofinal (range f) := fun h =>
    small.not_ge ((Order.cof_le h).trans mk_range_le)
  obtain ⟨i,hi⟩ := not_isCofinal_iff.mp hn
  exact ⟨i,fun b => hi _ (mem_range_self b)⟩

/-- Close simultaneously under the two requests. Two strict
extensions at each source ensure that the closure points are limits. -/
private theorem close_pair {I : Type u} [LinearOrder I] [WellFoundedLT I]
    (unc : ℵ₀ < Order.cof I) (small : ∀ i : I, #(Iio i) < Order.cof I)
    (a : I) (f g : I → I) :
    ∃ C : Set I, IsClub C ∧ ∀ i ∈ C, a < i ∧ (∀ t < i, ∃ b, t < b ∧ b < i) ∧
      ∀ t < i, f t < i ∧ g t < i := by
  let : Nonempty I := ⟨a⟩
  let : NoMaxOrder I :=
    (noTopOrder_iff_noMaxOrder I).mp (Order.one_lt_cof_iff.mp (one_lt_aleph0.trans unc))
  choose b hb using fun t => exists_gt (max t (max (f t) (g t)))
  choose c hc using fun t => exists_gt (b t)
  have hs : PcfProject.SmallInitialSegments (alpha := I) := by
    intro t
    have lt := (le_max_left _ _).trans_lt (hb t)
    simpa using (mk_le_mk_of_subset (Iic_subset_Iio.mpr lt)).trans_lt (small (b t))
  have club := PcfProject.diagonalClubHypothesis_of_small_initial_segments unc.ne'
    hs (fun t => Ici (c t)) (fun _ => PcfProject.isClub_Ici _)
  refine ⟨_,club.inter_Ioi a,?_⟩
  rintro i ⟨hit,ai⟩
  have lt (t) (ti : t < i) : b t < i := (hc t).trans_le (hit t ti)
  exact ⟨ai,fun t ti => ⟨b t,(le_max_left _ _).trans_lt (hb t),lt t ti⟩,
    fun t ti => max_lt_iff.mp ((le_max_right _ _).trans_lt ((hb t).trans (lt t ti)))⟩

/-! ## Reading a row through one terminal coordinate -/

private theorem compare_types [WellFoundedLT X] [WellFoundedLT Y]
    (f : X → Y) (h : StrictMono f) : typeLT X ≤ typeLT Y :=
  (RelEmbedding.ofMonotone (r := (· < ·)) (s := (· < ·)) f (fun _ _ l => h l)).ordinal_type_le

private theorem rank_val [WellFoundedLT X] {s : Set X} (hs : IsLowerSet s)
    (x : s) : typein LT.lt x.val = typein LT.lt x := by
  let e : s ≤i X :=
    ⟨⟨⟨Subtype.val,Subtype.val_injective⟩,Iff.rfl⟩,fun a b h =>
      ⟨⟨b,hs (show b < a.val from h).le a.property⟩,rfl⟩⟩
  exact typein_apply e x

section Visible

variable [OrderTop A] {D : MorassDiagram A W} {y : W}

/-- Both labels must occur in the image of one map. -/
private def visible (D : MorassDiagram A W) (y : W) (i : A) : Set W :=
  {x | ∃ f ∈ D.F i ⊤, y ∈ f '' D.L i ∧ x ∈ f '' D.L i}

private theorem visible_mono {i j : A} (ij : i < j) (jt : j < ⊤) :
    visible D y i ⊆ visible D y j := by
  rintro x ⟨f,hf,⟨s,hs,ey⟩,t,ht,ex⟩
  obtain ⟨p,hp,g,hg,e⟩ := D.factor ij jt hf
  exact ⟨g,hg,⟨p s,D.maps hp hs,(e hs).symm.trans ey⟩,
    p t,D.maps hp ht,(e ht).symm.trans ex⟩

variable [WellFoundedLT A]

private theorem visible_some (a : Iio (⊤ : A)) (lim : ¬ ∃ k, LastBefore k (⊤ : A))
    (hy : y ∈ D.L ⊤) {x : W} (hx : x ∈ D.L ⊤) :
    ∃ j : Iio (⊤ : A), x ∈ visible D y j.val := by
  have sub : insert y {x} ⊆ D.L ⊤ := insert_subset hy (singleton_subset_iff.mpr hx)
  obtain ⟨j,_,jt,f,hf,h⟩ :=
    D.finite_cover (i := a.val) a.property lim ⟨y,hy⟩ ((finite_singleton x).insert y) sub
  exact ⟨⟨j,jt⟩,f,hf,h (mem_insert _ _),h (mem_insert_of_mem _ (mem_singleton x))⟩

/-- Agreement below a common value pulls the entire increasing family
back below the chosen preimage of that value. -/
private theorem visible_bound [WellFoundedLT W] {B : Type u}
    [LinearOrder B] [WellFoundedLT B] (init : D.Initial) {i : A} (it : i < ⊤)
    {g : W → W} (hg : g ∈ D.F i ⊤) {s : W} (hs : s ∈ D.L i) (gs : g s = y)
    (u : B → W) (inc : StrictMono u) (lt : ∀ b, u b < y)
    (vis : ∀ b, u b ∈ visible D y i) : typeLT B ≤ typein LT.lt s := by
  have get (b : B) : ∃ p : Iio s, g p.val = u b := by
    obtain ⟨f,hf,⟨r,hr,er⟩,x,hx,ex⟩ := vis b
    have e := D.unique it hf hg hr hs (er.trans gs.symm)
    subst r
    have xs : x < s := lt_of_not_ge fun le =>
      (lt b).not_ge (er.symm.trans_le (((D.strict hf).monotoneOn hs hx le).trans_eq ex))
    exact ⟨⟨x,xs⟩,(D.agree init it hg hf hs (gs.trans er.symm) xs.le).trans ex⟩
  choose p hp using get
  have strict : StrictMono p := by
    intro b c bc
    exact lt_of_not_ge fun le => (inc bc).not_ge ((hp c).symm.trans_le
      (((D.strict hg).monotoneOn (init _ (p c).property.le hs)
        (init _ (p b).property.le hs) le).trans_eq (hp b)))
  exact compare_types p strict

end Visible

/-! ## The points landing on a fixed lower level -/

variable {M : MorassDiagram X Y} {a b r z : X}

private def rowMap (f : Embedding M a b) (hr : r < a) (hit : f.level r = z)
    (x : M.L r) : M.L z := by
  let q : Point M := ⟨r,x.val,x.property⟩
  have eq : (f.point q).level = z := (f.point_level q hr.le).trans hit
  exact ⟨(f.point q).val,eq ▸ (f.point q).mem⟩

private theorem rowMap_strict (f : Embedding M a b) (hr : r < a) (hit : f.level r = z) :
    StrictMono (rowMap f hr hit) :=
  fun x y xy => f.point_strict ⟨r,x.val,x.property⟩ ⟨r,y.val,y.property⟩ hr.le rfl xy

variable [OrderTop A] {S : Stages M A}

/-- Only proper source levels contribute, even though the embeddings
also act at their last level. -/
private def footprint (S : Stages M A) (z : X) (i : A) : Set (M.L z) :=
  {x | ∃ f ∈ S.F i ⊤, ∃ q : Point M,
    q.level < S.θ i ∧ f.point q = ⟨z,x.val,x.property⟩}

private theorem rowMap_mem {i : A} {f : Embedding M (S.θ i) (S.θ ⊤)}
    (hf : f ∈ S.F i ⊤) (hr : r < S.θ i) (hit : f.level r = z) (x : M.L r) :
    rowMap f hr hit x ∈ footprint S z i :=
  ⟨f,hf,⟨r,x.val,x.property⟩,hr,
    Point.ext ((f.point_level ⟨r,x.val,x.property⟩ hr.le).trans hit) rfl⟩

/-- At an outer limit every such point was already contributed by an
earlier stage. A last-level point cannot map to a proper level. -/
private theorem footprint_earlier {a i : A} (ai : a < i) (it : i < ⊤)
    (lim : ¬ ∃ k, LastBefore k i) {x : M.L z} (hx : x ∈ footprint S z i) :
    ∃ j, j < i ∧ x ∈ footprint S z j := by
  obtain ⟨f,hf,q,hq,e⟩ := hx
  obtain ⟨j,ji,g,hg,p,hp,pq⟩ := S.point_cover ai lim q hq.le
  have lt : p.level < S.θ j := by
    refine lt_of_le_of_ne hp (fun u => hq.ne ?_)
    exact (congrArg Point.level pq.symm).trans
      ((g.point_level p hp).trans ((congrArg g.level u).trans g.top))
  exact ⟨j,ji,_,S.compose ji it hg hf,p,lt,
    (g.then_point f hp).trans ((congrArg f.point pq).trans e)⟩

variable [WellFoundedLT X] [WellFoundedLT Y] [WellFoundedLT A]
  [OrderBot X] [OrderTop X] {κ : Cardinal.{u}}

/-- Even when there are many maps to the top, their points over the
given level all lie in the image of a single small row. -/
private theorem footprint_small (h : S.Simplified κ) (hz : z < ⊤) {i : A} (it : i < ⊤) :
    #(footprint S z i) < κ := by
  obtain ⟨f,hf,r,hr,hit⟩ := h.ancestor it (hz.trans_eq h.top.symm)
  have sub : footprint S z i ⊆ range (rowMap f hr hit) := by
    rintro x ⟨g,hg,q,hq,e⟩
    have gq : g.level q.level = z :=
      (g.point_level q hq.le).symm.trans (congrArg Point.level e)
    obtain ⟨eq,ag⟩ := S.agree it hg hf hq hr (gq.trans hit.symm)
    subst r
    refine ⟨⟨q.val,q.mem⟩,Subtype.ext ?_⟩
    exact congrArg Point.val ((ag.point q le_rfl).symm.trans e)
  exact (mk_le_mk_of_subset sub).trans_lt (mk_range_le.trans_lt (h.small_row it hr.le))

private theorem width_mono (h : S.Simplified κ) {x r : X} (l : x ≤ r) :
    typeLT (M.L x) ≤ typeLT (M.L r) := by
  rcases l.eq_or_lt with rfl | lt
  · exact le_rfl
  obtain ⟨y,hy⟩ := h.rows r
  obtain ⟨_,_,_,f,hf,_⟩ := M.ancestor lt hy
  exact compare_types (fun t : M.L x => (⟨f t.val,M.maps hf t.property⟩ : M.L r))
    (fun s t st => M.strict hf s.property t.property st)

/-! ## Meet the two demands at one proper limit -/

variable [OrderBot A] [WellFoundedLT W] {V : MorassDiagram A W}

/-- The two principal segments fix the upper level and the terminal
label of the independent diagram for the whole argument. -/
private theorem compare_at_limit (h : S.Simplified κ) (v : V.Simplified κ)
    (a : Iio (⊤ : A)) (d : Iio (⊤ : A) <i Iio (⊤ : X))
    (p : (M.L d.top.val) <i (V.L ⊤)) :
    ∃ C : Set (Iio (⊤ : A)), IsClub C ∧ ∀ i ∈ C, a < i ∧ (¬ ∃ k, LastBefore k i.val) ∧
      typeLT (M.L (d i).val) < typeLT (V.L i.val) := by
  let J := ↥(Iio (⊤ : A))
  let z : X := d.top.val
  let D := S.projection (fun _ => h.rows _)
  have hz : z < S.θ ⊤ := (show z < ⊤ from d.top.property).trans_eq h.top.symm
  have cf : Order.cof J = κ :=
    (cof_type J).symm.trans ((congrArg Ordinal.cof h.height).trans h.regular.cof_ord)
  have small (i : J) : #(Iio i) < Order.cof J :=
    (lt_ord.mp ((typein_lt_type LT.lt i).trans_eq h.height)).trans_eq cf.symm
  have levels (t : J) : ∃ j : J, (d t).val ∈ visible D z j.val :=
    visible_some (D := D) (y := z) (x := (d t).val) a v.limit hz
      ((show (d t).val < ⊤ from (d t).property).trans_eq h.top.symm)
  have points (t : J) :
      ∃ j : J, ∀ x ∈ footprint S z t.val, (p x).val ∈ visible V p.top.val j.val := by
    have get (x : footprint S z t.val) :
        ∃ j : J, (p x.val).val ∈ visible V p.top.val j.val :=
      visible_some (D := V) a v.limit p.top.property (p x.val).property
    choose q hq using get
    obtain ⟨j,hj⟩ := bound_small
      ((footprint_small h d.top.property t.property).trans_eq cf.symm) q
    refine ⟨j,fun x hx => ?_⟩
    exact visible_mono (i := (q ⟨x,hx⟩).val) (j := j.val)
      (hj ⟨x,hx⟩) j.property (hq ⟨x,hx⟩)
  choose m hm using levels
  choose n hn using points
  obtain ⟨C,club,hc⟩ := close_pair (h.uncountable.trans_eq cf.symm) small a m n
  refine ⟨C,club,?_⟩
  intro i hi
  obtain ⟨ai,mid,closed⟩ := hc i hi
  have lim : ¬ ∃ k, LastBefore k i.val := by
    rintro ⟨k,hk⟩
    obtain ⟨j,kj,ji⟩ := mid ⟨k,hk.1.trans i.property⟩ hk.1
    exact (hk.2 j.val ji).not_gt kj
  refine ⟨ai,lim,?_⟩
  obtain ⟨f,hf,r,hr,hit⟩ := h.ancestor i.property hz
  -- Every rank below i occurs below z on this one map.
  have er : typein LT.lt i ≤ typein LT.lt r := by
    have mem : f.level ∈ D.F i.val ⊤ := ⟨i.property,f,hf,rfl⟩
    refine visible_bound (D := D) (B := Iio i) (s := r) (fun j => IsLowerSet.Iio (S.θ j))
      i.property mem hr hit (fun t : Iio i => (d t.val).val)
      (fun _ _ l => d.toRelEmbedding.map_rel_iff.mpr l) (fun t => d.lt_top t.val) ?_
    intro t
    exact visible_mono (i := (m t.val).val) (j := i.val)
      (closed t.val t.property).1 i.property (hm t.val)
  have di : typein LT.lt (d i).val = typein LT.lt i :=
    (rank_val (IsLowerSet.Iio (⊤ : X)) (d i)).trans
      (typein_apply (d : J ≤i Iio (⊤ : X)) i)
  have index : (d i).val ≤ r := le_of_not_gt fun l =>
    ((typein_lt_typein LT.lt).mpr l).not_ge (di.trans_le er)
  -- Every point of the source row was seen below p.top before i.
  obtain ⟨s,_,hs,w,hw,ws⟩ := V.ancestor i.property p.top.property
  have es : typeLT (M.L r) ≤ typein LT.lt s := by
    refine visible_bound (B := M.L r) v.initial i.property hw hs ws
      (fun x : M.L r => (p (rowMap f hr hit x)).val)
      (fun _ _ l => p.toRelEmbedding.map_rel_iff.mpr (rowMap_strict f hr hit l))
      (fun x => p.lt_top (rowMap f hr hit x)) ?_
    intro x
    obtain ⟨k,ki,hk⟩ := footprint_earlier (a := a.val) (i := i.val)
      ai i.property lim (rowMap_mem hf hr hit x)
    let t : J := ⟨k,ki.trans i.property⟩
    exact visible_mono (i := (n t).val) (j := i.val)
      (closed t ki).2 i.property (hn t _ hk)
  have lt : typein LT.lt s < typeLT (V.L i.val) :=
    (rank_val (v.initial i.val) ⟨s,hs⟩).trans_lt (typein_lt_type LT.lt _)
  exact (width_mono h index).trans_lt (es.trans_lt lt)

end Reflection

open Reflection

variable [WellFoundedLT X] [WellFoundedLT Y] [WellFoundedLT A] [WellFoundedLT W]
  [OrderBot X] [OrderTop X] [OrderBot A] [OrderTop A]
  {M : MorassDiagram X Y} {S : Stages M A} {V : MorassDiagram A W} {κ : Cardinal.{u}}

/-- A full terminal gap-one row forces strict excess in the proper
row widths on a club of limit stages. Ranks specify which rows
are compared, allowing different types of levels and labels. -/
theorem Stages.Simplified.width_gap_club (h : S.Simplified κ) (v : V.Simplified κ)
    {a : A} (atop : a < ⊤) :
    ∃ C : Set (Iio (⊤ : A)), IsClub C ∧ ∀ i ∈ C, a < i.val ∧
      (¬ ∃ k, LastBefore k i.val) ∧ ∃ x : X, x < ⊤ ∧
      typein LT.lt i.val = typein LT.lt x ∧ typeLT (M.L x) < typeLT (V.L i.val) := by
  have height : typeLT (Iio (⊤ : A)) < typeLT (Iio (⊤ : X)) :=
    h.height.trans_lt ((Cardinal.ord_lt_ord.mpr (Order.lt_succ κ)).trans_eq h.lower.height.symm)
  obtain ⟨d⟩ := type_lt_iff.mp height
  have width : typeLT (M.L d.top.val) < typeLT (V.L ⊤) :=
    (lt_ord.mpr (h.lower.narrow _ d.top.property).2).trans_eq v.terminal.symm
  obtain ⟨p⟩ := type_lt_iff.mp width
  obtain ⟨C,club,r⟩ := compare_at_limit h v ⟨a,atop⟩ d p
  refine ⟨C,club,?_⟩
  intro i hi
  obtain ⟨ai,lim,lt⟩ := r i hi
  refine ⟨ai,lim,(d i).val,(d i).property,?_,lt⟩
  exact (rank_val (IsLowerSet.Iio (⊤ : A)) i).trans
    ((typein_apply (d : Iio (⊤ : A) ≤i Iio (⊤ : X)) i).symm.trans
      (rank_val (IsLowerSet.Iio (⊤ : X)) (d i)).symm)

theorem Stages.Simplified.reflect_width (h : S.Simplified κ) (v : V.Simplified κ)
    {a : A} (atop : a < ⊤) :
    ∃ i, a < i ∧ i < ⊤ ∧ (¬ ∃ k, LastBefore k i) ∧ ∃ x : X, x < ⊤ ∧
      typein LT.lt i = typein LT.lt x ∧ typeLT (M.L x) < typeLT (V.L i) := by
  obtain ⟨C,hC,hits⟩ := h.width_gap_club v atop
  obtain ⟨i,hi,_⟩ := hC.isCofinal ⟨a,atop⟩
  exact ⟨i.val,(hits i hi).1,i.property,(hits i hi).2⟩

/-- A simplified gap-two lower diagram cannot copy the proper rows
of an independent simplified gap-one diagram of terminal width κ⁺.
The inequality hypothesis already suffices in place of equality. -/
theorem Stages.Simplified.no_companion (h : S.Simplified κ) (v : V.Simplified κ)
    (same : ∀ i : A, i < ⊤ → ∀ x : X, x < ⊤ → typein LT.lt i = typein LT.lt x →
      typeLT (V.L i) ≤ typeLT (M.L x)) : False := by
  have size : #(Iio (⊤ : A)) = κ :=
    (congrArg Ordinal.card h.height).trans (card_ord _)
  obtain ⟨a⟩ := mk_ne_zero_iff.mp (ne_of_gt ((bot_lt_of_lt h.uncountable).trans_eq size.symm))
  obtain ⟨i,_,it,_,x,xt,rank,lt⟩ := h.reflect_width v a.property
  exact lt.not_ge (same i it x xt rank)

end InfinitaryCombinatorics.MorassTwo
