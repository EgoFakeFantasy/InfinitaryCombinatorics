import MorassTwoCopyFork
import MorassForkConstruction
import MorassCompletion

/-! # Reindexing the closed interval of copied rows

The shifted interval starts at a and ends at a new b below κ.
Restrict the existing gap reindexing of κ to the closed interval
through a, retaining both endpoints.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.MorassTwo
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Jensen.Fine (Same_d)
open InfinitaryCombinatorics.Jensen.Morass

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}


structure TailIndex (Z : M.Models ZF) (H K i a b τ : M.Domain) : Prop where
  left : M.SuccessorOf H a
  right : M.SuccessorOf K b
  big : M.IsOrdinal K
  ia : M.mem i a
  ab : M.mem a b
  map : Arrow_d H K τ
  fixed : Fixed_d i τ
  start : Rd_entry_d i a τ
  last : Rd_entry_d a b τ
  onto : ∀ {y}, Le_d a y → Le_d y b → ∃ j, Rd_entry_d j y τ

theoremₛ tail_index (base : Base Z ω κ) (ak : M.mem a κ) (ia : M.mem i a)
    (ha : M.SuccessorOf H a) : ∃ b K τ, M.mem b κ ∧ TailIndex Z H K i a b τ := by
  let I := pairs Z
  obtain ⟨l,_,next⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) base.ord
  obtain ⟨g,_,_,shift,_⟩ := ot_gap_reindex_l I Z base.reg ia ak next
  have fn := shift.map_l I
  obtain ⟨b,bk,ab⟩ := fn.2.2 _ ak
  obtain ⟨K,o,kb⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) (base.ord.mem bk)
  obtainₛ τ, sf, read := ⟪x ∈ H ↦ y ∈ K | rd_entry0_sat_l(x,y,g)⟫ using I
  case total =>
    intro x hx
    obtain ⟨_,_,e⟩ := fn.2.2 x (((Le_d.pred Z ha).mp hx).inside base.ord ak)
    exact ⟨_,e⟩
  case unique => exact fun _ _ _ _ p q => fn.1.2 _ _ _ p q
  case bound =>
    intro x y m e
    apply (Le_d.pred Z kb).mpr
    rcases pred_cases Z ha m with rfl|l
    · exact .inl (fn.1.2 _ _ _ e ab)
    exact .inr ((shift.order_l I e ab).mp l)
  have start := (read _ _).mpr ⟨(Le_d.pred Z ha).mpr (.inr ia),shift.move_l I⟩
  have last := (read _ _).mpr ⟨ha.predecessor_mem,ab⟩
  have lt := (shift.order_l I (shift.move_l I) ab).mp ia
  refine ⟨b,K,τ,bk,ha,kb,o,ia,lt,⟨fn0_of_function_l (ZF.modelsKP Z) sf,?_⟩,
    ?_,start,last,?_⟩
  · intro x y z t xz yt
    exact shift.order_l I ((read _ _).mp xz).2 ((read _ _).mp yt).2
  · intro x xi
    exact (read _ _).mpr ⟨(Le_d.pred Z ha).mpr
      (.inr ((base.ord.mem ak).transitive _ ia _ xi)),shift.fix_l I xi⟩
  rintro y (rfl|ay) yb
  · exact ⟨i,start⟩
  rcases yb with rfl|yb
  · exact ⟨a,last⟩
  obtain ⟨x,e⟩ := shift.onto_l I (base.ord.transitive _ bk _ yb) ay
  exact ⟨x,(read _ _).mpr ⟨(Le_d.pred Z ha).mpr (.inr ((shift.order_l I e ab).mpr yb)),e⟩⟩

namespace TailIndex
variable (idx : TailIndex Z H K i a b τ)
include idx

theoremₛ ob : M.IsOrdinal b := idx.big.mem idx.right.predecessor_mem
theoremₛ oa : M.IsOrdinal a := idx.ob.mem idx.ab

theoremₛ ja (p : Rd_entry_d j x τ) : Le_d j a :=
  (Le_d.pred Z idx.left).mp (idx.map.fn.bound_l p).1

theoremₛ xb (p : Rd_entry_d j x τ) : Le_d x b :=
  (Le_d.pred Z idx.right).mp (idx.map.fn.bound_l p).2

theoremₛ injective (p : Rd_entry_d j x τ) (q : Rd_entry_d k x τ) : j = k := by
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) ((idx.ja p).ord idx.oa)
      ((idx.ja q).ord idx.oa) with e|l|l
  · exact e
  · exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ ((idx.map.strict p q).mp l)).elim
  exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ ((idx.map.strict q p).mp l)).elim

theoremₛ get (ja : Le_d j a) : ∃ x, Rd_entry_d j x τ :=
  idx.map.get ((Le_d.pred Z idx.left).mpr ja)

theoremₛ ij (p : Rd_entry_d j x τ) (ax : Le_d a x) : Le_d i j := by
  rcases ax with rfl|l
  · exact .inl (idx.injective idx.start p)
  exact .inr ((idx.map.strict idx.start p).mpr l)

theoremₛ ax (p : Rd_entry_d j x τ) (ij : Le_d i j) : Le_d a x := by
  rcases ij with rfl|l
  · exact .inl (idx.map.eq idx.start p)
  exact .inr ((idx.map.strict idx.start p).mp l)

theoremₛ invert (p : Rd_entry_d k y τ) (xy : M.mem x y) (n : ¬ M.mem x a) :
    ∃ j, Le_d i j ∧ M.mem j k ∧ Rd_entry_d j x τ := by
  have xb := (idx.xb p).below idx.ob xy
  have ax : Le_d a x := by
    rcases idx.ob.compare_eq_l Z.1 idx.ab xb with e|l|l
    · exact .inl e
    · exact .inr l
    exact (n l).elim
  obtain ⟨j,q⟩ := idx.onto ax (.inr xb)
  exact ⟨j,idx.ij q ax,(idx.map.strict q p).mpr xy,q⟩

omit idx in
theoremₛ immediate (Z : M.Models ZF) (oy : M.IsOrdinal y) (xy : M.mem x y)
    (maximal : ∀ z, M.mem z y → ¬ M.mem x z) : M.SuccessorOf y x := by
  intro z
  constructor
  · intro zy
    rcases oy.compare_eq_l Z.1 zy xy with rfl|m|m
    · exact .inr fun _ => Iff.rfl
    · exact .inl m
    exact (maximal z zy m).elim
  rintro (m|same)
  · exact oy.transitive _ xy _ m
  exact (Z.1.eq_of_same_members _ _ same).symm ▸ xy

theoremₛ succ (p : Rd_entry_d j x τ) (q : Rd_entry_d k y τ)
    (ij : Le_d i j) (s : M.SuccessorOf k j) : M.SuccessorOf y x := by
  have oy := (idx.xb q).ord idx.ob
  refine immediate Z oy ((idx.map.strict p q).mp s.predecessor_mem) ?_
  intro r ry xr
  have ar := (idx.ax p ij).inside (oy.mem ry) xr
  obtain ⟨l,_,lk,h⟩ := idx.invert q ry (fun m =>
    KP.mem_irrefl_d (ZF.modelsKP Z) _ (idx.oa.transitive _ m _ ar))
  exact ((Le_d.pred Z s).mp lk).not_lt Z ((idx.ja p).ord idx.oa) ((idx.map.strict p h).mpr xr)

theoremₛ pred (p : Rd_entry_d j x τ) (q : Rd_entry_d k y τ)
    (s : M.SuccessorOf y x) : M.SuccessorOf k j := by
  have ok := (idx.ja q).ord idx.oa
  refine immediate Z ok ((idx.map.strict p q).mpr s.predecessor_mem) ?_
  intro r rk jr
  obtain ⟨_,h⟩ := idx.get (.inr ((idx.ja q).below idx.oa rk))
  exact ((Le_d.pred Z s).mp ((idx.map.strict h q).mp rk)).not_lt Z ((idx.xb p).ord idx.ob)
    ((idx.map.strict p h).mp jr)

theoremₛ limit (q : Rd_entry_d k y τ) (ik : M.mem i k) (lim : M.IsLimitOrdinal y) :
    M.IsLimitOrdinal k := by
  have ok := (idx.ja q).ord idx.oa
  rcases limit_or_next Z ok ik with l|⟨j,s⟩
  · exact l
  obtain ⟨x,p⟩ := idx.get (.inr ((idx.ja q).below idx.oa s.predecessor_mem))
  have t := idx.succ p q ((Le_d.pred Z s).mp ik) s
  obtain ⟨z,zy,xz⟩ := lim.2.2 _ t.predecessor_mem
  exact (((Le_d.pred Z t).mp zy).not_lt Z ((idx.xb p).ord idx.ob) xz).elim

end TailIndex

end InfinitaryCombinatorics.Jensen.MorassTwo
