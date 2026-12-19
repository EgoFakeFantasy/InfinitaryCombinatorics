import ScheduleDecode

/-! # Absolute coding on a partial collapse

A collapse need not see the whole of an arbitrary member of X.
Once the first phase is complete it does see all members of a
pair, and a spurious pair in the target would have a visible
counterexample in the source. -/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Fine
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
open InfinitaryCombinatorics.Jensen.Square
variable {ω U V B D W R s t r v X Y T j m n p q a b x y z w i k e f β d c u l α A C L N E F P Q o G H J K O S γ δ η ξ i' x' y' k' a' b' c' d' p' q' r' s' t' z' w' m' v' G' : M.Domain}
open YesMetaZFC.SetTheory.Internal

variable {Z : M.Models ZF} {D₀ : Nat}

structure Chart (Z : M.Models ZF) (ω U L X V N j : M.Domain) : Prop where
  hw : M.IsOmega ω
  nat : M.MemberSubset ω X
  sub : M.MemberSubset X U
  tr : M.TransitiveSet U
  vt : M.TransitiveSet V
  well : Order L U
  dst : Order N V
  iso : Mc_iso_d X V j
  rel : Respects_d j L N
  pull : ∀ x y, Rd_entry_d x y j → M.IsOrdinal y → M.IsOrdinal x

namespace Chart
variable (h : Chart Z ω U L X V N j)
include h

theoremₛ src (e : Rd_entry_d x x' j) : M.mem x X := (h.iso.function.bound_l e).1

theoremₛ tar (e : Rd_entry_d x x' j) : M.mem x' V := (h.iso.function.bound_l e).2

theoremₛ map (xt : M.mem x X) : ∃ x', Rd_entry_d x x' j := by
  obtain ⟨x',_,e⟩ := h.iso.function.2.1 x xt
  exact ⟨x',e⟩

theoremₛ back (xv : M.mem x' V) : ∃ x, Rd_entry_d x x' j := h.iso.onto x' xv

theoremₛ pre (e : Rd_entry_d x x' j) (m : M.mem y' x') :
    ∃ y, M.mem y x ∧ Rd_entry_d y y' j := Transitions.pull h.iso h.vt e m

theoremₛ val (e : Rd_entry_d x x' j) (f : Rd_entry_d x y' j) : x' = y' :=
  Transitions.value_unique h.iso.function e f

theoremₛ eq (e : Rd_entry_d x x' j) (f : Rd_entry_d y y' j) : x = y ↔ x' = y' :=
  ⟨by rintro rfl; exact h.val e f,by rintro rfl; exact h.iso.injective _ _ _ e f⟩

theoremₛ mem (e : Rd_entry_d x x' j) (f : Rd_entry_d y y' j) :
    M.mem x y ↔ M.mem x' y' := h.iso.member _ _ _ _ e f

theoremₛ ord (e : Rd_entry_d x x' j) : M.IsOrdinal x ↔ M.IsOrdinal x' :=
  ⟨Transitions.ordinal_image (ZF.modelsKP Z) h.iso h.vt e,h.pull _ _ e⟩

theoremₛ num (e : Rd_entry_d x x' j) (d : Nat) : Num_d d x ↔ Num_d d x' := by
  have fixed := fixes_transitive Z h.iso h.vt (h.hw.transitive (ZF.modelsKP Z)) h.nat
  constructor
  · intro t
    exact h.val (fixed _ (num_mem_l Z.1 h.hw t)) e ▸ t
  intro t
  exact ((h.eq e (fixed _ (num_mem_l Z.1 h.hw t))).mpr rfl).symm ▸ t

theoremₛ pair (u : Access Z U L X D₀) (lt : 0 < D₀)
    (e : Rd_entry_d w w' j) (f : Rd_entry_d x x' j) (g : Rd_entry_d y y' j) :
    Pair_d M w x y ↔ Pair_d M w' x' y' := by
  constructor
  · intro p z'
    constructor
    · intro zw
      obtain ⟨z,t,r⟩ := h.pre e zw
      exact ((p z).mp t).imp (h.eq r f).mp (h.eq r g).mp
    rintro (rfl|rfl)
    · exact (h.mem f e).mp ((p x).mpr (.inl rfl))
    exact (h.mem g e).mp ((p y).mpr (.inr rfl))
  intro p z
  constructor
  · intro zw
    apply Classical.byContradiction
    intro n
    obtain ⟨v,vx,vw,a,b⟩ := u.outside lt (h.src e) (h.src f) (h.src g) zw
      (fun d => n (.inl d)) (fun d => n (.inr d))
    obtain ⟨v',r⟩ := h.map vx
    exact ((p v').mp ((h.mem r e).mp vw)).elim (fun d => a ((h.eq r f).mpr d))
      fun d => b ((h.eq r g).mpr d)
  rintro (rfl|rfl)
  · exact (h.mem f e).mpr ((p _).mpr (.inl rfl))
  exact (h.mem g e).mpr ((p _).mpr (.inr rfl))

theoremₛ kpair (u : Access Z U L X D₀) (lt : 0 < D₀)
    (e : Rd_entry_d w w' j) (f : Rd_entry_d x x' j) (g : Rd_entry_d y y' j) :
    KPair_d M w x y ↔ KPair_d M w' x' y' := by
  constructor
  · intro k
    obtain ⟨s,t,sx,tx,p,q,r⟩ := u.unpack lt (h.src e) k
    obtain ⟨s',a⟩ := h.map sx
    obtain ⟨t',b⟩ := h.map tx
    have key := (h.pair u lt a f f).mp p
    exact ⟨s',t',fun z => (key z).trans ⟨fun m => m.elim id id,Or.inl⟩,
      (h.pair u lt b f g).mp q,(h.pair u lt e a b).mp r⟩
  rintro ⟨s',t',p,q,r⟩
  obtain ⟨s,_,a⟩ := h.pre e ((r s').mpr (.inl rfl))
  obtain ⟨t,_,b⟩ := h.pre e ((r t').mpr (.inr rfl))
  have key := (h.pair u lt a f f).mpr (fun z => (p z).trans ⟨Or.inl,fun m => m.elim id id⟩)
  exact ⟨s,t,fun z => (key z).trans ⟨fun m => m.elim id id,Or.inl⟩,
    (h.pair u lt b f g).mpr q,(h.pair u lt e a b).mpr r⟩

theoremₛ triple (u : Access Z U L X D₀) (lt : 0 < D₀)
    (e : Rd_entry_d w w' j) (f : Rd_entry_d x x' j) (g : Rd_entry_d y y' j)
    (a : Rd_entry_d z z' j) :
    Rd_triple_d w x y z ↔ Rd_triple_d w' x' y' z' := by
  constructor
  · rintro ⟨p,t,r⟩
    obtain ⟨p',d⟩ := h.map (u.kpair lt (h.src e) r).2
    exact ⟨p',(h.kpair u lt d g a).mp t,(h.kpair u lt e f d).mp r⟩
  rintro ⟨p',t,r⟩
  obtain ⟨p,d⟩ := h.back (r.mem_l M h.vt (h.tar e)).2
  exact ⟨p,(h.kpair u lt d g a).mpr t,(h.kpair u lt e f d).mpr r⟩

theoremₛ entry (u : Access Z U L X D₀) (lt : 2 < D₀)
    (e : Rd_entry_d w w' j) (f : Rd_entry_d x x' j) (g : Rd_entry_d y y' j) :
    Rd_entry_d x y w ↔ Rd_entry_d x' y' w' := by
  constructor
  · intro t
    obtain ⟨p,px,pw,b⟩ := u.entry lt (h.src e) (h.src f) (h.src g) t
    obtain ⟨p',d⟩ := h.map px
    exact ⟨p',(h.kpair u (by omega) d f g).mp b,(h.mem d e).mp pw⟩
  rintro ⟨p',b,m⟩
  obtain ⟨p,pw,d⟩ := h.pre e m
  exact ⟨p,(h.kpair u (by omega) d f g).mpr b,pw⟩

end Chart


end InfinitaryCombinatorics.Jensen.Fine
