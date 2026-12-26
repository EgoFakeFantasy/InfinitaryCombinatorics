import InfinitaryCombinatorics.Constructible.MorassTwoLower
import InfinitaryCombinatorics.Principles.MorassTwo.Assembly
import MorassTwoAtlas

/-! # Reading the bounded pieces in a fixed lower table

The table of proper stages is indexed by the initial ordinal itself,
without a terminal stage. The code for a piece can be read on any
shorter truncation without changing its three underlying relations.
-/

noncomputable section
namespace InfinitaryCombinatorics.Constructible
open Set Cardinal Ordinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Jensen.Morass
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.MorassTwo
open InfinitaryCombinatorics.MorassTwo

universe u v
variable {M : Structure.{v}} {D : M.Domain}
variable {E : Coordinates M} {H θ : E.Axis.{u}}

variable {J : E.Axis.{u}} {U V : M.Domain}
namespace Drawing
variable {C : Drawing E D H θ}
variable {a b c d x y z : H.ToType} {p q r w m : M.Domain}

namespace Reads
variable {f : Embedding (C.native) a b} {g : Embedding (C.native) c d}
variable {t : Embedding (C.native) x y}

theorem cut (R : C.Reads m f) (l : x ≤ a) (e : f.level x = z) :
    C.Reads m (f.cut l e) := by
  have h' := R.level x l
  rw [e] at h'
  refine ⟨(R.embedding.cut (E.ordinal _ |>.mem (E.point_mem a)) (E.le_d.mpr l) h').fn,?_,?_,?_⟩
  · intro i k
    rw [Embedding.cut_level _ _ _ k]
    exact R.level i (k.trans l)
  · intro i k
    rw [Embedding.cut_point _ _ _ k]
    exact R.point i (k.trans l)
  intro i k
  rw [Embedding.cut_arrow _ _ _ k]
  exact R.arrow i (k.trans l)

theorem fits (P : C.Reads p t) (R : C.Reads r g) (F : C.Reads m f)
    (l : x ≤ a) (u : Fits_d D (E.point x) (E.point c) p r m) : t.Fits g f l := by
  obtain ⟨⟨_,b',e⟩,v⟩ := u
  obtain rfl := F.level_eq l e
  have m' := E.le_d.mp b'
  have eq : g.level (f.level x) = y := by
    have w := v.1 _ _ _ (.inl rfl) e (R.level _ m')
    exact E.point_inj ((P.level_eq le_rfl w).trans (congrArg E.point t.top))
  exact ⟨m',eq,((F.cut l rfl).vertical_iff (R.cut m' eq) P).mp v⟩

end Reads

namespace ReadsFamily
variable [OrderTop H.ToType]
variable {S : Stages (C.native) J.ToType}
variable {i j : J.ToType}
variable (B : C.ReadsFamily U S.θ S.F)

/-- A proper coordinate is represented by an actual entry of the
given relation V, not by an arbitrary ambient function. -/
def pieces (S : Stages (C.native) J.ToType) (V : M.Domain)
    (i : J.ToType) (x y : H.ToType) :
    Set (Embedding (C.native) x y) :=
  {p | x < S.θ i ∧ y < ⊤ ∧ ∃ m, Rd_entry_d (E.point i) m V ∧ C.Reads m p}

include B

theorem piece {t : Embedding (C.native) x y} (v : t ∈ pieces S V i x y) :
    ∃ m, Piece_d D U V (E.point (⊤ : H.ToType)) (E.point i) (E.point x) (E.point y) m ∧ C.Reads m t := by
  obtain ⟨l,k,m,r,u⟩ := v
  obtain ⟨A,c⟩ := B.cell i
  have w := E.point_lt.mpr k
  exact ⟨m,⟨w,⟨_,A,c,E.point_lt.mpr l⟩,r,u.embedding⟩,u⟩

theorem read_piece (v : Piece_d D U V (E.point (⊤ : H.ToType)) (E.point i) p q m) :
    ∃ x y : H.ToType, p = E.point x ∧ q = E.point y ∧
      ∃ t ∈ pieces S V i x y, C.Reads m t := by
  obtain ⟨k,⟨a,A,c,l⟩,d,r⟩ := v
  obtain ⟨_,u⟩ := B.cell i
  obtain ⟨rfl,rfl⟩ := B.table.eq (E.point_mem i) c u
  obtain ⟨x,l,rfl⟩ := E.below l
  obtain ⟨y,k,rfl⟩ := E.below k
  obtain ⟨t,z⟩ := C.read_embedding r
  exact ⟨x,y,rfl,rfl,t,⟨E.point_lt.mp l,E.point_lt.mp k,m,d,z⟩,z⟩

def coordAtlas (s : Atlas_d D U V (E.val J) (E.point (⊤ : H.ToType))) : Atlas S where
  P := pieces S V
  low := fun hp => hp.1
  proper := fun hp => hp.2.1
  cut := by
    rintro i x y p ⟨l,m,n,d,k⟩ u v h e
    exact ⟨h.trans_lt l,e.symm.trans_le (p.le h) |>.trans_lt m,n,d,k.cut h e⟩
  joint := by
    intro i j x y z d p q hp hq o
    obtain ⟨_,pp,P⟩ := B.piece hp
    obtain ⟨_,qq,Q⟩ := B.piece hq
    obtain ⟨k,kJ,ik,jk,ok,a,b,r,f,g,w,u,v,t,l⟩ :=
      s.2.1 _ (E.point_mem i) _ (E.point_mem j) _ (E.point_mem o) _ _ _ _ _ _ pp qq
    obtain ⟨k,rfl⟩ := E.points kJ
    obtain ⟨a,b,rfl,rfl,T,hT,W⟩ := B.read_piece w
    obtain ⟨f,hf,F⟩ := B.get u
    obtain ⟨g,hg,G⟩ := B.get v
    exact ⟨k,E.point_lt.mp ik,E.point_lt.mp jk,E.point_lt.mp ok,a,b,T,hT,
      ⟨f,hf,P.fits W F hp.1.le t⟩,g,hg,Q.fits W G hq.1.le l⟩
  level := by
    intro y l
    have m := E.point_lt.mpr l
    obtain ⟨_,j,_,_,u⟩ := s.2.2.1 _ m
    obtain ⟨i,rfl⟩ := E.points j
    obtain ⟨x,y',_,eq,T,hT,_⟩ := B.read_piece u
    obtain rfl := E.point_inj eq
    exact ⟨i,x,T,hT⟩
  point := by
    intro p l
    have m := E.point_lt.mpr l
    obtain ⟨_,j,_,_,_,u,z,w⟩ := s.2.2.2.1 _ m _ (C.label_d.mpr p.mem)
    obtain ⟨i,rfl⟩ := E.points j
    obtain ⟨x,y,rfl,eq,T,hT,W⟩ := B.read_piece u
    obtain rfl := (E.point_inj eq).symm
    obtain ⟨q,mem,rfl⟩ := C.label_of_code z
    let v : Point (C.native) := ⟨x,q,mem⟩
    exact ⟨i,x,T,hT,v,rfl,Point.ext ((T.point_level _ le_rfl).trans T.top)
      (E.point_inj (W.point_eq (p := v) le_rfl w)).symm⟩
  arrow := by
    intro t l
    have m := E.point_lt.mpr l
    obtain ⟨_,j,_,_,_,_,u,z,e,w⟩ := s.2.2.2.2 _ m _ _ (C.leg_code t)
    obtain ⟨i,rfl⟩ := E.points j
    obtain ⟨x,y,rfl,eq,T,hT,W⟩ := B.read_piece u
    obtain rfl := (E.point_inj eq).symm
    obtain ⟨q,qx,rfl⟩ := E.below z.1
    obtain ⟨d,rfl,rfl,rfl⟩ := C.decode_leg z
    have src := E.point_inj (W.level_eq qx.le e)
    exact ⟨i,_,T,hT,d,rfl,C.code_inj
      ((T.source _ le_rfl).trans src.symm) ((T.target _ le_rfl).trans T.top)
      (W.image_eq (e := d) le_rfl w).symm⟩

end ReadsFamily
end Drawing

section Genuine
variable {O : Ordinals.{u,v} M} {α β γ : Ordinal.{u}}
namespace Chart.ReadsFamily
variable {C : Chart O D (Order.succ β) γ} {h : C.Laws}
variable {S : Stages (C.native h) α.ToType}

def atlas (B : C.ReadsFamily h U S.θ S.F)
    (s : Atlas_d D U V (O.val α) (O.val β)) : Atlas S := by
  letI : OrderTop (O.axis (Order.succ β)).ToType :=
    inferInstanceAs (OrderTop (Order.succ β).ToType)
  apply Drawing.ReadsFamily.coordAtlas (C := C.picture h) (J := O.axis α) (S := S) B
  change Atlas_d D U V (O.val α) (O.point (⊤ : (Order.succ β).ToType))
  rw [O.top_point]
  exact s

end Chart.ReadsFamily
end Genuine
end InfinitaryCombinatorics.Constructible

noncomputable section
namespace InfinitaryCombinatorics.Constructible
open Set Cardinal Ordinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Jensen.Morass
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.MorassTwo
open InfinitaryCombinatorics.MorassTwo

universe u v
variable {M : Structure.{v}} {H θ : Ordinal.{u}} {D : M.Domain}
variable {E : Ordinals.{u,v} M}

variable {β γ : Ordinal.{u}} {U V : M.Domain}
variable {κ : Cardinal.{u}}
namespace Chart.ReadsFamily
variable {C : Chart E D (Order.succ β) γ} {h : C.Laws}
variable {S : Stages (C.native h) κ.ord.ToType}

theorem proper_small (B : C.ReadsFamily h U S.θ S.F)
    (light : ∀ j, M.mem j (E.val κ.ord) → Light_d (pairs E.zf) (E.val κ.ord) U j)
    {i j : κ.ord.ToType} (ij : i < j) : #(S.F i j) < κ := by
  obtain ⟨A,c⟩ := B.cell j
  obtain ⟨F,fib,size⟩ := light _ (E.point_mem j) _ _ c _ (E.point_lt.mpr ij)
  have get (p : S.F i j) : ∃ m, M.mem m F ∧ C.Reads h m p.val := by
    obtain ⟨m,⟨_,v,V,z,t⟩,r⟩ := B.put ij p.property
    obtain ⟨rfl,rfl⟩ := B.table.eq (E.point_mem j) z c
    exact ⟨m,(fib _).mpr t,r⟩
  choose g mem read using get
  apply Ordinals.small_of_codes (E := E) size g mem
  intro p q eq
  exact Subtype.ext ((read p).unique (eq.symm ▸ read q))

end Chart.ReadsFamily

namespace Universe

/-- Construct every component of the terminal family from *proper*
coded pieces. The resulting family is a native set. No claim that
the set of its codes is in the inner model is used here. -/
theorem assemble_of_proper (unc : ℵ₀ < κ) (reg : κ.IsRegular)
    {C : Chart E D (Order.succ (Order.succ κ).ord) (Order.succ (Order.succ κ)).ord}
    {h : C.Laws} (lower : (C.native h).Simplified (Order.succ κ))
    (low : C.LowRows κ.ord)
    (p : Proper_d (pairs E.zf) D U V (E.val κ.ord) (E.val (Order.succ κ).ord)) :
    ∃ T : Stages (C.native h) (WithTop κ.ord.ToType), T.Simplified κ := by
  have l := (ord_mono (Order.lt_succ κ).le).trans (Order.lt_succ _).le
  obtain ⟨S,B⟩ := (C.stages_iff (J := κ.ord) (U := U) h
    (fun _ m _ _ c => E.le.mpr l _ (p.2.1 _ m _ _ c))).mp p.1.1
  have n (i : κ.ord.ToType) : (Iio (S.θ i)).Nonempty ∧ #(Iio (S.θ i)) < κ := by
    obtain ⟨_,c⟩ := B.cell i
    exact ⟨B.positive i,lt_ord.mp (E.lt.mp (p.2.1 _ (E.point_mem i) _ _ c))⟩
  have z (i : (Order.succ (Order.succ κ).ord).ToType) (m : #(Iio i) < κ) :
      #((C.native h).L i) < κ := lt_ord.mp (low _ (E.into (lt_ord.mpr m)))
  let : NoMaxOrder κ.ord.ToType := Cardinal.noMaxOrder unc.le
  obtain ⟨T,s,_⟩ := (B.atlas p.1).complete reg unc (type_toType _) lower z n
    (fun _ _ e => B.proper_small p.2.2 e)
  exact ⟨T,s⟩

end Universe
end InfinitaryCombinatorics.Constructible
