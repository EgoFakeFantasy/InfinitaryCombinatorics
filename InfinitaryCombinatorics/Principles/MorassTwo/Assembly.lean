import InfinitaryCombinatorics.Principles.MorassTwo.Terminal

/-! # Attaching the last stage

A system on the proper stages together with bounded pieces on the
proper lower rows suffices. No point or arrow on the last lower row
appears in the definition of a piece.
-/

noncomputable section
namespace InfinitaryCombinatorics.MorassTwo
open Set Cardinal
universe u

variable {X Y A : Type u} [LinearOrder X] [LinearOrder Y] [LinearOrder A]
variable {M : MorassDiagram X Y} {a b c d x y z : X}

open Embedding
variable [OrderTop X] {S : Stages M A}

namespace Atlas
variable (R : Atlas S)

def height (S : Stages M A) : WithTop A → X :=
  WithTop.recTopCoe ⊤ S.θ

def maps : ∀ i j : WithTop A, Set (Embedding M (height S i) (height S j)) :=
  by
    intro i j
    cases i using WithTop.recTopCoe with
    | top => exact ∅
    | coe i =>
      cases j using WithTop.recTopCoe with
      | top => exact R.terminal i
      | coe j => exact S.F i j

theorem last_coe {i j : A} :
    LastBefore (i : WithTop A) j ↔ LastBefore i j := by
  constructor
  · intro l
    exact ⟨WithTop.coe_lt_coe.mp l.1,fun k h =>
      WithTop.coe_le_coe.mp (l.2 _ (WithTop.coe_lt_coe.mpr h))⟩
  intro l
  refine ⟨WithTop.coe_lt_coe.mpr l.1,?_⟩
  intro k h
  obtain ⟨k,rfl⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt h)
  exact WithTop.coe_le_coe.mpr (l.2 k (WithTop.coe_lt_coe.mp h))

theorem limit_coe {k : A} (h : ¬ ∃ j, LastBefore j (k : WithTop A)) :
    ¬ ∃ j, LastBefore j k := fun ⟨j,hj⟩ => h ⟨j,last_coe.mpr hj⟩

variable [NoMaxOrder A] [S.Lifting] [S.Separation] [Preimages M]

def assemble (room : R.Room) (rows : ∀ a, (M.L a).Nonempty) : Stages M (WithTop A) where
  θ := height S
  F := R.maps
  compose := by
    intro i j k f g ij jk hf hg
    obtain ⟨i,rfl⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt ij)
    obtain ⟨j,rfl⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt jk)
    cases k using WithTop.recTopCoe with
    | top => exact R.compose (WithTop.coe_lt_coe.mp ij) hf hg
    | coe k => exact S.compose (WithTop.coe_lt_coe.mp ij) (WithTop.coe_lt_coe.mp jk) hf hg
  factor := by
    intro i j k f ij jk hf
    obtain ⟨i,rfl⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt ij)
    obtain ⟨j,rfl⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt jk)
    cases k using WithTop.recTopCoe with
    | top => exact R.factor room hf (WithTop.coe_lt_coe.mp ij)
    | coe k => exact S.factor (WithTop.coe_lt_coe.mp ij) (WithTop.coe_lt_coe.mp jk) hf
  successor := by
    intro i j last
    obtain ⟨i,rfl⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt last.1)
    cases j using WithTop.recTopCoe with
    | top =>
      obtain ⟨z,l⟩ := exists_gt i
      exact (l.not_ge (WithTop.coe_le_coe.mp (last.2 _ (WithTop.coe_lt_top z)))).elim
    | coe j => exact S.successor (last_coe.mp last)
  directed := by
    intro i k f g ik lim hf hg
    obtain ⟨i,rfl⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt ik)
    cases k using WithTop.recTopCoe with
    | top =>
      obtain ⟨j,ij,_,_,w,hw,p,hp,q,hq,l,r⟩ := R.directed room hf hg i
      exact ⟨↑j,WithTop.coe_lt_coe.mpr ij,WithTop.coe_lt_top _,w,hw,p,hp,q,hq,l,r⟩
    | coe k =>
      obtain ⟨j,ij,jk,w,hw,p,hp,q,hq,l,r⟩ :=
        S.directed (WithTop.coe_lt_coe.mp ik) (limit_coe lim) hf hg
      exact ⟨↑j,WithTop.coe_lt_coe.mpr ij,WithTop.coe_lt_coe.mpr jk,w,hw,p,hp,q,hq,l,r⟩
  level_cover := by
    intro i k ik lim y hy
    obtain ⟨i,rfl⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt ik)
    cases k using WithTop.recTopCoe with
    | top =>
      obtain ⟨j,f,hf,c⟩ := R.cover_level room rows hy
      exact ⟨↑j,WithTop.coe_lt_top _,f,hf,c⟩
    | coe k =>
      obtain ⟨j,jk,f,hf,c⟩ := S.level_cover (WithTop.coe_lt_coe.mp ik) (limit_coe lim) y hy
      exact ⟨↑j,WithTop.coe_lt_coe.mpr jk,f,hf,c⟩
  point_cover := by
    intro i k ik lim y hy
    obtain ⟨i,rfl⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt ik)
    cases k using WithTop.recTopCoe with
    | top =>
      obtain ⟨j,f,hf,c⟩ := R.cover_point room rows y
      exact ⟨↑j,WithTop.coe_lt_top _,f,hf,c⟩
    | coe k =>
      obtain ⟨j,jk,f,hf,c⟩ := S.point_cover (WithTop.coe_lt_coe.mp ik) (limit_coe lim) y hy
      exact ⟨↑j,WithTop.coe_lt_coe.mpr jk,f,hf,c⟩
  arrow_cover := by
    intro i k ik lim y hy
    obtain ⟨i,rfl⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt ik)
    cases k using WithTop.recTopCoe with
    | top =>
      obtain ⟨j,f,hf,c⟩ := R.cover_arrow room rows y
      exact ⟨↑j,WithTop.coe_lt_top _,f,hf,c⟩
    | coe k =>
      obtain ⟨j,jk,f,hf,c⟩ := S.arrow_cover (WithTop.coe_lt_coe.mp ik) (limit_coe lim) y hy
      exact ⟨↑j,WithTop.coe_lt_coe.mpr jk,f,hf,c⟩

end Atlas

namespace Atlas
variable [NoMaxOrder A] [WellFoundedLT A] [WellFoundedLT X] [WellFoundedLT Y] [OrderBot X]
variable {κ : Cardinal.{u}}

omit [NoMaxOrder A] in
theorem type_proper :
    Ordinal.type (fun i j : Iio (⊤ : WithTop A) => i < j) = Ordinal.type (α := A) (· < ·) := by
  let f : A → Iio (⊤ : WithTop A) := fun i => ⟨i,WithTop.coe_lt_top i⟩
  have mono : StrictMono f := fun _ _ h => WithTop.coe_lt_coe.mpr h
  have onto : Function.Surjective f := by
    intro i
    obtain ⟨a,e⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt (show i.val < ⊤ from i.property))
    exact ⟨a,Subtype.ext e⟩
  exact (Ordinal.type_eq.mpr ⟨⟨Equiv.ofBijective f ⟨mono.injective,onto⟩,mono.lt_iff_lt⟩⟩).symm

theorem rows (lower : M.Simplified (Order.succ κ)) (i : X) : (M.L i).Nonempty := by
  rcases (le_top (a := i)).eq_or_lt with e|l
  · subst i
    have m : #(M.L ⊤) = Order.succ (Order.succ κ) :=
      (congrArg Ordinal.card lower.terminal).trans (card_ord _)
    exact nonempty_coe_sort.mp (mk_ne_zero_iff.mp
      (ne_of_gt ((bot_lt_of_lt (Order.lt_succ (Order.succ κ))).trans_eq m.symm)))
  exact (lower.narrow i l).1

/-- Complete the proper stages. All cardinals and both terminal
heights refer to the same diagram. -/
theorem complete (R : Atlas S) (reg : κ.IsRegular) (unc : ℵ₀ < κ)
    (height : Ordinal.type (α := A) (· < ·) = κ.ord) (lower : M.Simplified (Order.succ κ))
    (low : ∀ i : X, #(Iio i) < κ → #(M.L i) < κ)
    (narrow : ∀ i, (Iio (S.θ i)).Nonempty ∧ #(Iio (S.θ i)) < κ)
    (small : ∀ i j, i < j → #(S.F i j) < κ) :
    ∃ T : Stages M (WithTop A), T.Simplified κ ∧
      (∀ i : A, T.θ i = S.θ i) ∧
      (∀ i : A, HEq (T.F i ⊤) (R.terminal i)) ∧
      ∀ i j : A, HEq (T.F i j) (S.F i j) := by
  have size : #A = κ := (congrArg Ordinal.card height).trans (card_ord _)
  have room := R.room unc.le lower.height size.le (fun i => (narrow i).2)
  refine ⟨R.assemble room (rows lower),⟨reg,unc,type_proper.trans height,lower,low,rfl,?_,?_⟩,
    fun _ => rfl,fun _ => HEq.rfl,fun _ _ => HEq.rfl⟩
  · intro i it
    obtain ⟨i,rfl⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt it)
    exact narrow i
  intro i j ij jt
  obtain ⟨i,rfl⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt ij)
  obtain ⟨j,rfl⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt jt)
  exact small _ _ (WithTop.coe_lt_coe.mp ij)

end Atlas

/-! ## The converse by restrictions to proper rows -/

namespace Stages

theorem coe_limit {k : A} (l : ¬ ∃ i, LastBefore i k) :
    ¬ ∃ i, LastBefore i (k : WithTop A) := by
  rintro ⟨i,h⟩
  obtain ⟨i,rfl⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt h.1)
  exact l ⟨i,Atlas.last_coe.mp h⟩

variable (T : Stages M (WithTop A))

def proper : Stages M A where
  θ i := T.θ i
  F i j := T.F i j
  compose := fun ij jk f g => T.compose (WithTop.coe_lt_coe.mpr ij) (WithTop.coe_lt_coe.mpr jk) f g
  factor := fun ij jk h => T.factor (WithTop.coe_lt_coe.mpr ij) (WithTop.coe_lt_coe.mpr jk) h
  successor := fun l => T.successor (Atlas.last_coe.mpr l)
  directed := by
    intro i k f g ik lim hf hg
    obtain ⟨j,ij,jk,w⟩ := T.directed (WithTop.coe_lt_coe.mpr ik) (coe_limit lim) hf hg
    obtain ⟨j,rfl⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt jk)
    exact ⟨j,WithTop.coe_lt_coe.mp ij,WithTop.coe_lt_coe.mp jk,w⟩
  level_cover := by
    intro i k ik lim x h
    obtain ⟨j,jk,w⟩ := T.level_cover (WithTop.coe_lt_coe.mpr ik) (coe_limit lim) x h
    obtain ⟨j,rfl⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt jk)
    exact ⟨j,WithTop.coe_lt_coe.mp jk,w⟩
  point_cover := by
    intro i k ik lim x h
    obtain ⟨j,jk,w⟩ := T.point_cover (WithTop.coe_lt_coe.mpr ik) (coe_limit lim) x h
    obtain ⟨j,rfl⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt jk)
    exact ⟨j,WithTop.coe_lt_coe.mp jk,w⟩
  arrow_cover := by
    intro i k ik lim x h
    obtain ⟨j,jk,w⟩ := T.arrow_cover (WithTop.coe_lt_coe.mpr ik) (coe_limit lim) x h
    obtain ⟨j,rfl⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt jk)
    exact ⟨j,WithTop.coe_lt_coe.mp jk,w⟩

variable [NoMaxOrder A] [Nonempty A]

omit [Nonempty A] in
theorem upper_limit : ¬ ∃ i, LastBefore i (⊤ : WithTop A) := by
  rintro ⟨i,h⟩
  obtain ⟨i,rfl⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt h.1)
  obtain ⟨j,l⟩ := exists_gt i
  exact l.not_ge (WithTop.coe_le_coe.mp (h.2 _ (WithTop.coe_lt_top j)))

omit [Nonempty A] [OrderTop X] in
theorem widen {i j : A} {f g} (hf : f ∈ T.F i ⊤) (hg : g ∈ T.F j ⊤) (o : A) :
    ∃ k : A, i < k ∧ j < k ∧ o < k ∧ ∃ u ∈ T.F k ⊤,
      ∃ p ∈ T.F i k, ∃ q ∈ T.F j k, f = p ≫ₘ u ∧ g = q ≫ₘ u := by
  obtain ⟨l,il,jl,lt,w,hw,p,hp,q,hq,rfl,rfl⟩ :=
    T.mixed (WithTop.coe_lt_top i) (WithTop.coe_lt_top j) upper_limit hf hg
  obtain ⟨l,rfl⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt lt)
  obtain ⟨k,h⟩ := exists_gt (max l o)
  have lk := WithTop.coe_lt_coe.mpr ((le_max_left _ _).trans_lt h)
  obtain ⟨v,hv,u,hu,rfl⟩ := T.factor lk (WithTop.coe_lt_top k) hw
  exact ⟨k,WithTop.coe_lt_coe.mp (il.trans lk),WithTop.coe_lt_coe.mp (jl.trans lk),
    (le_max_right _ _).trans_lt h,u,hu,_,T.compose il lk hp hv,_,T.compose jl lk hq hv,
    (assoc _ _ _).symm,(assoc _ _ _).symm⟩

def pieces (top : T.θ ⊤ = ⊤) : Atlas T.proper where
  P i x y := {p | ∃ l : x < T.θ i, ∃ f ∈ T.F i ⊤, ∃ e : f.level x = y, p = f.cut l.le e}
  low := fun h => h.choose
  proper := by
    rintro i x y p ⟨l,f,_,e,_⟩
    exact (e.symm.trans_lt (f.lt l)).trans_eq top
  cut := by
    rintro i x y p ⟨l,f,hf,e,rfl⟩ a b m r
    exact ⟨m.trans_lt l,f,hf,_,cut_cut _ _ _ _ _⟩
  joint := by
    rintro i j x y z d p q ⟨l,f,hf,e,rfl⟩ ⟨m,g,hg,t,rfl⟩ o
    obtain ⟨k,ik,jk,ok,u,hu,s,hs,v,hv,rfl,rfl⟩ := T.widen hf hg o
    have h := max_lt (s.lt l) (v.lt m)
    have a := le_max_left (s.level x) (v.level z)
    have b := le_max_right (s.level x) (v.level z)
    refine ⟨k,ik,jk,ok,_,_,u.cut h.le rfl,⟨h,u,hu,rfl,rfl⟩,⟨s,hs,a,?_,?_⟩,v,hv,b,?_,?_⟩
    · rw [cut_level _ _ _ a]
      exact (then_level _ _ l.le).symm.trans e
    · rw [cut_cut]
      exact (s.cut_then u l.le rfl (s.lt l).le ((s.then_level u l.le).symm.trans e)).symm
    · rw [cut_level _ _ _ b]
      exact (then_level _ _ m.le).symm.trans t
    rw [cut_cut]
    exact (v.cut_then u m.le rfl (v.lt m).le ((v.then_level u m.le).symm.trans t)).symm
  level := by
    intro y l
    obtain ⟨i,it,f,hf,x,h,e⟩ := T.level_cover (WithTop.coe_lt_top (Classical.arbitrary A))
      upper_limit y (l.trans_eq top.symm)
    obtain ⟨i,rfl⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt it)
    exact ⟨i,x,_,h,f,hf,e,rfl⟩
  point := by
    intro p h
    obtain ⟨i,it,f,hf,q,l,rfl⟩ := T.point_cover (WithTop.coe_lt_top (Classical.arbitrary A))
      upper_limit p (h.le.trans_eq top.symm)
    obtain ⟨i,rfl⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt it)
    have t := f.point_level _ l
    have lt := l.lt_of_ne fun e => h.ne (t.trans ((congrArg f.level e).trans (f.top.trans top)))
    exact ⟨i,_,_,⟨lt,f,hf,t.symm,rfl⟩,q,rfl,cut_point _ _ _ le_rfl⟩
  arrow := by
    intro p h
    obtain ⟨i,it,f,hf,q,l,rfl⟩ := T.arrow_cover (WithTop.coe_lt_top (Classical.arbitrary A))
      upper_limit p (h.le.trans_eq top.symm)
    obtain ⟨i,rfl⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt it)
    have t := f.target _ l
    have lt := l.lt_of_ne fun e => h.ne (t.trans ((congrArg f.level e).trans (f.top.trans top)))
    exact ⟨i,_,_,⟨lt,f,hf,t.symm,rfl⟩,q,rfl,cut_arrow _ _ _ le_rfl⟩

end Stages

namespace Atlas
variable [NoMaxOrder A] [Nonempty A] [WellFoundedLT A]
variable [WellFoundedLT X] [WellFoundedLT Y] [OrderBot X]
variable {κ : Cardinal.{u}}

/-- A criterion for the full native predicate involving upper
embeddings only between proper stages and pieces into proper rows. -/
theorem criterion :
    (∃ T : Stages M (WithTop A), T.Simplified κ) ↔
      κ.IsRegular ∧ ℵ₀ < κ ∧ Ordinal.type (α := A) (· < ·) = κ.ord ∧
      M.Simplified (Order.succ κ) ∧ (∀ i : X, #(Iio i) < κ → #(M.L i) < κ) ∧
      ∃ S : Stages M A, (∀ i, (Iio (S.θ i)).Nonempty ∧ #(Iio (S.θ i)) < κ) ∧
        (∀ i j, i < j → #(S.F i j) < κ) ∧ Nonempty (Atlas S) := by
  constructor
  · rintro ⟨T,d⟩
    exact ⟨d.regular,d.uncountable,type_proper.symm.trans d.height,d.lower,d.low,T.proper,
      fun i => d.narrow _ (WithTop.coe_lt_top i),
      fun i j ij => d.small _ _ (WithTop.coe_lt_coe.mpr ij) (WithTop.coe_lt_top j),
      ⟨T.pieces d.top⟩⟩
  rintro ⟨reg,unc,h,lower,low,S,n,m,⟨R⟩⟩
  obtain ⟨T,d,_⟩ := R.complete reg unc h lower low n m
  exact ⟨T,d⟩

end Atlas
end InfinitaryCombinatorics.MorassTwo
